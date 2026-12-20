"""在已配置 Lean 和 Mathlib 的环境中，从源码重编本题并核验最终命题。

在仓库根目录运行 lake env python3 -B src/rebuild.py。首次使用全新输出目录；
仅在同一环境中断后用 --resume 接续。--plan 只检查源码、导入顺序和覆盖范围。
"""
import argparse
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build" / "rebuild"
TOP = "Triangles16"
REVIEW = Path("src/Verify16.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|ofReduceBool)\b")


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def sources():
    paths = [Path(TOP + ".lean"), *sorted(Path(TOP).glob("*.lean"))]
    items = {p.with_suffix("").as_posix().replace("/", "."): p for p in paths}
    graph = {}
    for name, path in items.items():
        text = path.read_text(encoding="utf-8")
        need(not FORBIDDEN.search(text), f"请人工检查声明或占位符 {path}")
        graph[name] = re.findall(r"(?m)^import (Triangles16\.\w+)\s*$", text)
    seen = set()

    def visit(name):
        if name not in seen:
            seen.add(name)
            for child in graph[name]:
                visit(child)

    visit(TOP)
    need(seen == items.keys(), f"未从根入口导入 {items.keys() - seen}")
    return items, graph


def run_lean(args, env, data=None):
    result = subprocess.run(["lean", *args], input=data, encoding="utf-8", env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or re.search(r"\bsorry\b|sorryAx|ofReduceBool|native_decide|error:", result.stdout):
        raise RuntimeError(f"lean {args} 退出码 {result.returncode}\n{result.stdout}")
    return result.stdout


def audit(env):
    review = REVIEW.read_text(encoding="utf-8")
    need(not FORBIDDEN.search(review), f"请检查 {REVIEW}")
    commands = review + """
example : Triangles16.Conjecture ∧ Triangles16.ExtremalUnique :=
  Triangles16.maximum_sixteen_unique
#check Triangles16.maximum_sixteen_unique
#print axioms Triangles16.maximum_sixteen_unique
#print axioms Triangles16.upper_sixteen
#print axioms Triangles16.classify_sixteen
#print axioms Triangles16.similar_extremizers
"""
    report = run_lean(["--stdin"], env, commands)
    print(report, flush=True)
    names = re.findall(r"(?m)^#print axioms (\S+)", commands)
    answers = re.findall(r"(?m)^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]\s*$", report)
    need("Verify16.result" in names and [a for a, _ in answers] == names, "公理清单不完整")
    for name, axioms in answers:
        need({a.strip() for a in axioms.split(",")} <= ALLOWED, f"出现额外公理 {name}")


def compile_all(items, graph, env, jobs, resume):
    # 所有输入一次性保存实际字节。中断后不能混用改过的源码和先前产物。
    inputs = [*items.values(), REVIEW, Path("lean-toolchain"), Path("lakefile.toml"),
              Path(__file__).resolve().relative_to(ROOT)]
    if Path("lake-manifest.json").is_file():
        inputs.append(Path("lake-manifest.json"))
    snapshot = OUT / "input"
    if resume:
        for p in inputs:
            need((snapshot / p).read_bytes() == p.read_bytes(), f"输入变化 {p}")
    else:
        OUT.mkdir(parents=True, exist_ok=False)
        for p in inputs:
            (snapshot / p).parent.mkdir(parents=True, exist_ok=True)
            (snapshot / p).write_bytes(p.read_bytes())
    done = OUT / "done"
    done.mkdir(exist_ok=True)
    (OUT / TOP).mkdir(exist_ok=True)

    def build(name):
        src = items[name]
        dest = OUT / src.with_suffix(".olean")
        flag = done / name
        if resume and flag.is_file():
            need(dest.is_file(), f"缺少上次的产物 {dest}")
            return f"接续 {name}"
        print(f"正在编译 {name}", flush=True)
        before = (snapshot / src).read_bytes()
        need(before == src.read_bytes(), f"编译前输入变化 {src}")
        start = monotonic()
        run_lean(["-o", str(dest), str(src)], env)
        need(dest.is_file(), f"未生成 {dest}")
        need(before == src.read_bytes(), f"编译期间输入变化 {src}")
        flag.touch()
        return f"通过 {name}  {monotonic()-start:.1f} s"

    order = TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready = order.get_ready()
            # 终层归约的峰值内存较高，即使允许两个进程也单独编译。
            heavy = "Triangles16.LastCheck"
            if heavy in ready:
                print(build(heavy), flush=True)
            for line in pool.map(build, [n for n in ready if n != heavy]):
                print(line, flush=True)
            order.done(*ready)
    for p in inputs:
        need((snapshot / p).read_bytes() == p.read_bytes(), f"编译期间输入变化 {p}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--jobs", choices=(1, 2), default=1, type=int)
    opts = parser.parse_args()
    os.chdir(ROOT)
    items, graph = sources()
    order = list(TopologicalSorter(graph).static_order())
    need(order[-1] == TOP and len(order) == len(items), "编译顺序不完整")
    print(f"根入口及依赖共 {len(items)} 个模块。并发上限 {opts.jobs}。", flush=True)
    if opts.plan:
        print("只核对编译计划，未执行 Lean。")
        return
    start = monotonic()
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(OUT), env.get("LEAN_PATH")]))
    version = run_lean(["--version"], env)
    toolchain = Path("lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    need(f"version {toolchain}," in version or f"version {toolchain} " in version, "Lean 版本不匹配")
    print(f"Lean {toolchain}", flush=True)
    compile_all(items, graph, env, opts.jobs, opts.resume)
    audit(env)
    print(f"源码重编、题意与公理核验通过，本次用时 {monotonic()-start:.1f} 秒。")


if __name__ == "__main__":
    main()
