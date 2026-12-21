"""Rebuild only the Parity16 proof, with Python 3.10+ and a populated Mathlib cache.

Use --plan to check the import graph. Pass --packages PATH to reuse an
existing package directory. The 68 project modules are compiled from
source before the independent statement check and the axiom audit.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
SHARED = ("Statement", "Rotation", "Similarity", "Inverse")
HAND = "Hand16"
REVISION = "Parity16"


def review_path(target):
    return Path("src", f"Verify{target}.lean")


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|"
                       r"ofReduceBool|sorryAx|run_cmd|extern|elab|meta)\b")


def require(value, info):
    if not value:
        raise ValueError(info)


def sources():
    target = REVISION
    review = review_path(target)
    paths = [Path(target + ".lean"), *sorted(Path(target).glob("*.lean")),
             *(Path("Triangles16", m + ".lean") for m in SHARED)]
    paths.extend(sorted(Path(HAND).glob("*.lean")))
    items = {p.with_suffix("").as_posix().replace("/", "."): p for p in paths}
    inputs = {p: p.read_bytes() for p in [*paths, review, Path("lean-toolchain")]}
    graph = {}
    for m, path in [*items.items(), (review.stem, review)]:
        text = inputs[path].decode("utf8")
        require(not FORBIDDEN.search(text), f"Check {path} for prohibited declarations")
        graph[m] = []
        for name in re.findall(r"(?m)^\s*import[ \t]+([^\r\n]+)", text):
            name = name.strip()
            if not name.startswith("Mathlib."):
                require(name in items, f"{path} imports unexpected module {name}")
                graph[m].append(name)
    require(graph.pop(review.stem) == [target], "Unexpected review imports")
    seen = set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for child in graph[m]:
            visit(child)

    visit(target)
    require(seen == items.keys(), f"Unreferenced files {items.keys()-seen}")
    list(TopologicalSorter(graph).static_order())
    return items, inputs, graph


def lean(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, encoding="utf8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    report = result.stdout
    if result.returncode or re.search(r"\bsorry\b|sorryAx|ofReduceBool|native_decide|error:", report):
        raise RuntimeError(f"Lean failed for {args[-1]}\n{report}")
    return report


def verify_audit(source, report):
    namespace = "Triangles16.Parity"
    target = REVISION
    names = re.findall(r"(?m)^#print axioms (\S+)", source)
    answers = re.findall(r"(?m)^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                         r"does not depend on any axioms)\s*$", report)
    require([m for m, _ in answers] == names and
            {f"Verify{target}.result", f"{namespace}.maximum_sixteen_unique",
             f"{namespace}.classify"} <= set(names), "Incomplete axiom report")
    for name, entries in answers:
        require({a.strip() for a in entries.split(",") if a.strip()} <= ALLOWED,
                f"Unexpected axiom in {name}")
    print(f"Checked {len(names)} axiom reports.", flush=True)


def build(items, inputs, graph, packages, jobs):
    target = REVISION
    review = review_path(target)
    toolchain = inputs[Path("lean-toolchain")].decode().strip()
    require((packages / "mathlib/lean-toolchain").read_text().strip() == toolchain,
            "Mathlib toolchain differs from lean-toolchain")
    deps = sorted(p.resolve() for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir())
    require(any((p / "Mathlib/Data/Real/Basic.olean").exists() for p in deps),
            "Missing Mathlib cache")
    for p in deps:
        require(not any((p / m).exists() for m in
                        ("Hand16.olean", "Hand16", "Parity16.olean", "Parity16",
                         "Triangles16.olean", "Triangles16")),
                f"Unexpected project files in {p}")
    exe = shutil.which("lean")
    require(exe, "No lean found in PATH")
    if shutil.which("elan"):
        exe = subprocess.check_output(["elan", "which", "lean"], encoding="utf8").strip()
    Path("build").mkdir(exist_ok=True)
    prefix = "parity-clean-"
    base = Path(tempfile.mkdtemp(prefix=prefix, dir="build")).resolve()
    src, out = base / "source", base / "oleans"
    for p, data in inputs.items():
        (src / p.parent).mkdir(parents=True, exist_ok=True)
        (src / p).write_bytes(data)
        require((src / p).read_bytes() == data, f"Copy differs for {p}")
    for sub in sorted({path.parts[0] for path in items.values() if len(path.parts) > 1}):
        (out / sub).mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="2",
               LEAN_PATH=os.pathsep.join(str(p) for p in [out, *deps]))
    version = lean([exe, "--version"], src, env)
    require("version " + toolchain.split(":v")[-1] in version, "Wrong Lean version")
    print("Lean", toolchain.split(":v")[-1], "under", base.relative_to(ROOT), flush=True)
    started = monotonic()

    def compile_one(m):
        start = monotonic()
        obj = out / items[m].with_suffix(".olean")
        require(not obj.exists(), f"Unexpected previous output {m}")
        log = lean([exe, "-o", str(obj), items[m].as_posix()], src, env)
        (base / (m + ".log")).write_text(log, encoding="utf8")
        require(obj.is_file(), f"No output for {m}")
        return f"{m}  {monotonic()-start:.1f}s" + ("  warnings" if "warning:" in log else "")

    order = TopologicalSorter(graph)
    order.prepare()
    ready, active = [], {}
    done = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while len(active) < jobs and ready:
                m = ready.pop(0)
                active[pool.submit(compile_one, m)] = m
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in completed:
                line = task.result()
                done += 1
                print(f"{done}/{len(items)} {line}", flush=True)
                order.done(active.pop(task))

    audit = lean([exe, review.as_posix()], src, env)
    (base / "audit.log").write_text(audit, encoding="utf8")
    print(audit, flush=True)
    verify_audit(inputs[review].decode("utf8"), audit)
    for p, data in inputs.items():
        require((src / p).read_bytes() == data == p.read_bytes(), f"Input changed for {p}")
    require(sources()[0] == items, "Module list changed")
    print(f"Clean rebuild and audit passed in {monotonic()-started:.1f}s.", flush=True)


def main():
    os.chdir(ROOT)
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--plan", action="store_true")
    arg.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    arg.add_argument("--packages", type=Path, default=Path(".lake/packages"))
    options = arg.parse_args()
    target = REVISION
    items, inputs, graph = sources()
    print(f"{target} includes {len(items)} modules. "
          f"Hand16: {sum(m.startswith('Hand16.') for m in items)}, "
          f"Triangles16: {', '.join(SHARED)}.", flush=True)
    if options.plan:
        print("Plan only. Lean was not run.")
        return
    build(items, inputs, graph, options.packages, options.jobs)


if __name__ == "__main__":
    main()
