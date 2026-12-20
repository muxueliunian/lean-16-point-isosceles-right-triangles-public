"""只用 Python 标准库复核三至十六点的有限证书链，直接读取 Lean 源码里的数据。

--staged 读取 build/short7 和 build 的三至十点候选，十一点起读 Triangles16。
默认模式要求整条链均已收录。此程序不检查 Lean 证明，也不使用 build/target。
"""
import argparse
import json
import re

from check_fast import ROOT, GATES, LIMITS, SIZES, audit, final_rows
from check_paths import check
from check_roots import CUTS, audit as audit_roots, points
from last_cert import extensions, places, validate, witness
from oracle.triangles import verify
from small_cert import maps_to, twice

SOURCE = ROOT / "Triangles16"


def source(name):
    return (SOURCE / (name + ".lean")).read_text(encoding="utf-8")


def check_limits():
    # 普通路径的八点门槛来自 DenseRoots，九点起由 threshold 接手。
    coverage = source("Coverage")
    for name, first, values in (("threshold", 9, GATES[1:]), ("layerLimit", 8, LIMITS)):
        body = coverage.split(f"def {name} : ℕ → ℕ\n", 1)[1].split("  | _ =>", 1)[0]
        pairs = [(int(i), int(s)) for i, s in re.findall(r"^  \| (\d+) => (\d+)$", body, re.M)]
        check([(i, s) for i, s in pairs if i >= first] == list(enumerate(values, first)),
              ("门槛或上界与检查器不一致", name))
    check(CUTS[4:] == GATES[:5], "普通路径与主表门槛不符")


def sample_and_maps():
    text = source("LastTest")
    win = text.split("def winner : List ZPoint :=", 1)[1].split("]", 1)[0]
    sample = points("".join(win.split("[", 1)[1].split()))
    raw = source("Witness").split("def sample : Finset ZPoint :=", 1)[1]
    formal = points("".join(raw.split("{", 1)[1].split("}", 1)[0].split()))
    data = json.loads((ROOT / "data/kurz16.json").read_text(encoding="utf-8"))
    check(sample == formal == tuple(map(tuple, data["points"])), "终层、见证或数据的坐标不符")
    verify(sample, expected_points=16, expected_count=97)
    body = text.split("def winningMaps : List Transform :=", 1)[1].split("]", 1)[0]
    transforms = []
    for a, b, c, d, mirror, den in re.findall(
            r"⟨(-?\d+), (-?\d+), (-?\d+), (-?\d+), (true|false), (\d+)⟩", body):
        transforms.append((int(a), int(b), int(c), int(d), mirror == "true", int(den)))
    check(len(transforms) == 4, "终层变换清单变化")
    return sample, transforms


def terminal():
    rows = final_rows(SOURCE)
    validate(rows)
    sample, transforms = sample_and_maps()
    total = 0
    hits = []
    for i, (p, score) in enumerate(rows):
        _, fresh = extensions(p, score, places(p))
        total += len(fresh)
        for z, value in fresh:
            if value != 97:
                continue
            full = (z,) + twice(p)
            witness(full, sample)
            choices = [j for j, tr in enumerate(transforms) if maps_to(full, sample, tr)]
            check(choices, ("终层未给出可用的相似映射", i, z))
            hits.append((i, z, choices))
    check(total == 13592 and len(hits) == 8, ("终层位置统计变化", total, len(hits)))
    # 逐个移除终层变换，再检查所有等号扩张。只在内存中变更。
    lost = []
    for j in range(len(transforms)):
        fewer = transforms[:j] + transforms[j+1:]
        absent = sum(not any(maps_to((z,) + twice(rows[i][0]), sample, tr) for tr in fewer)
                     for i, z, _ in hits)
        lost.append(absent)
    check(lost == [5, 1, 1, 1], ("四项终层变换删除实验变化", lost))
    print("十五点互异补点按父行合计", total, "达到 97 的位置和可用变换下标", hits)
    print("按现有顺序分别删除四个变换，失去映射的位置数", lost)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="使用三至十点候选模块")
    staged = parser.parse_args().staged
    print("有限数据复算，使用三至十点候选" if staged else "有限数据复算，使用已收录模块", flush=True)
    check_limits()
    audit_roots(staged)
    total = 0
    for n in range(8, 15):
        directory = ROOT / "build" if staged and n <= 10 else SOURCE
        total += audit(n, SIZES[n], directory, SOURCE if n == 10 else directory)
    check(total == 290532, ("八至十四点转移数变化", total))
    terminal()
    print("三至十六点有限数据核对通过。实平面归约和证明项须另由 Lean 验证。")


if __name__ == "__main__":
    main()
