"""从单个三角形到十一点的 43 分等号层。复核早期生成顺序及每个补点。"""
import argparse

from check_paths import check, rows
from grid_proof import ROOT, edges, grid, point
from small_cert import find_map


CUTS = (0, 0, 0, 10, 16, 23, 32, 43)
SIZES = (1, 4, 24, 385, 121, 130, 64, 17, 1)
COUNTS = (10, 68, 719, 669, 625, 379, 110, 4)


def transform(tr):
    a, b, c, d, mirror, den = tr
    return f"⟨{a},{b},{c},{d},{str(mirror).lower()},{den}⟩"


def render():
    layers = [sorted((p, s) for s, p in rows(n, gate))
              for n, gate in enumerate((1,) + CUTS, 3)]
    check(tuple(map(len, layers)) == SIZES, "十一点短路线的层数变化")
    first = ((0, 0), (1, -1), (2, 0))
    check(layers[0] == [(first, 1)], "起始三角形错误")
    out = ["import Triangles16.ElevenTarget", "", "-- 由 src/eleven_cert.py 生成。",
           "namespace Triangles16.Cert.Eleven", "open Finset Witness",
           "set_option maxRecDepth 12000", "set_option maxHeartbeats 6000000", ""]
    for i in reversed(range(len(CUTS))):
        n = i + 3
        seen = [False] * SIZES[i+1]
        total = 0
        for j, (shape, score) in enumerate(layers[i]):
            p = grid(shape)
            pts = "[" + ",".join(map(point, p)) + "]"
            links = []
            for z, target, tr in edges(p, score, layers[i+1], CUTS[i]):
                seen[target] = True
                dest = "target" if n == 10 else f"r{n+1}_{target}"
                links.append(f"⟨{point(z)}, {dest}, {transform(tr)}⟩")
            total += len(links)
            if n == 3:
                broken = ",".join(links[1:])
                out += [f"example : Trail.test (goal := Classified) (cuts := {list(CUTS[1:])})",
                        f"    0 {pts} [{broken}] = false := by decide +kernel", ""]
            out += [f"def r{n}_{j} : Trail.Row Classified {list(CUTS[i:])} :=",
                    f"  Trail.accept {CUTS[i]} {pts}",
                    "    [" + ",\n     ".join(links) + "] (by decide +kernel)", ""]
        check(total == COUNTS[i] and all(seen), ("十一点补点验证失败", n, total))
    tr = transform(find_map(first, grid(first)))
    out += ["theorem initial {P : Finset Point} (tri : IsRightIsosceles P) :",
            f"    Trail.Valid Classified {list(CUTS)} P :=",
            f"  Trail.start r3_0 {tr} (by decide +kernel) tri", "",
            "#print axioms initial", "end Triangles16.Cert.Eleven", ""]
    return "\n".join(out).encode("utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    raw = render()
    path = ROOT / ("Triangles16" if args.compare else "build") / "ElevenData.lean"
    if not args.compare and not path.exists():
        path.write_bytes(raw)
    check(path.read_bytes() == raw, ("生成内容不一致", path))
    print(path, sum(SIZES), "行", sum(COUNTS), "条达标补点")
