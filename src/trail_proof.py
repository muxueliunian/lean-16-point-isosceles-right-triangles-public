"""重建 Roots.normal 的三至七点分块，附上五核多出的九行。

默认主表输出在 build/roots。--dense 将普通七点门槛提高到 7，输出在 build/short7。
独立小表输出在 build/trail7。--compare 与 Triangles16 内的源文件逐字节比较。
先编译 Layer8 和 TrailBridge，再按输出顺序编译。--pilot 生成独立小表，检验
九行五核分支的终止性，仅需已有的 Trail，不依赖 Layer8。
"""
import argparse
from itertools import combinations, groupby

from check_paths import check, rows
from check_sources import difference, frames, grow
from classify9 import COEFFS, twice_third
from eleven_cert import transform
from grid_proof import ROOT, edges, grid, point, short_seeds
from oracle.triangles import verify
from small_cert import find_map, maps_to, twice

FIRST = ((0, 0), (1, -1), (2, 0))
CUTS = (0, 0, 0, 0, 12, 17, 23, 30, 40)
DENSE_CUTS = (0, 0, 0, 7, 12, 17, 23, 30, 40)
PILOT_CUTS = (12, 17, 23)
PILOT_GOAL = "(fun _ => False)"


def ordinary(n, dense=False):
    cuts = DENSE_CUTS if dense else CUTS
    gate = 0 if n == 3 else cuts[n-4]
    return sorted((p, s) for s, p in rows(n, gate))


def scored(shapes):
    return [(p, len(verify(p))) for p in shapes]


def extra_seven(dense=False):
    normal = [p for p, _ in ordinary(7, dense)]
    extra = difference(frames(5, 5), normal)
    check((len(normal), len(extra)) == (1826 if dense else 9606, 9), "七点分支数量变化")
    return scored(extra)


def seven(dense=False):
    """与五核覆盖证书共用，行号为七点坐标合并排序后从零开始的下标。"""
    # 七分限制只用于普通路径。双锚候选一律保留，不对它们直接套用门槛。
    return sorted(ordinary(7, dense) + extra_seven(dense))


def checked_edges(p, score, layer, gate):
    # edges 对每个补点单独删除并验证掩码拒绝。再用另一组公式核对坐标和分数。
    links = edges(p, score, layer, gate)
    old = twice(p)
    places = sorted(twice_third(a, b, c) for a, b in combinations(p, 2) for c in COEFFS)
    expected = []
    for z, copies in groupby(places):
        total = score + len(list(copies))
        if z not in old and total >= gate:
            expected.append((z, total))
    check([(z, layer[j][1]) for z, j, _ in links] == expected, ("补点或得分不一致", p))
    for z, j, tr in links:
        check(maps_to((z,) + old, grid(layer[j][0]), tr), ("变换不符", p, z, j))
    return links


def header(imports, ns):
    return [*(f"import Triangles16.{name}" for name in imports),
            "", "-- 由 src/trail_proof.py 生成，行号从零开始。",
            f"namespace {ns}", "open Finset Witness",
            "set_option maxRecDepth 12000", "set_option maxHeartbeats 6000000", ""]


def add_row(out, n, j, p, links, fault, cuts, pilot=False):
    goal = PILOT_GOAL if pilot else "Finish"
    pts = "[" + ",".join(map(point, p)) + "]"
    children = []
    for z, target, tr in links:
        dest = f"r{n+1}_{target}"
        if n == 7 and not pilot:
            dest = f"fromEight Layer8.{dest}"
        children.append(f"⟨{point(z)}, {dest}, {transform(tr)}⟩")
    if fault:
        check(children, "漏点样例需要一个达标补点")
        out += [f"example : test (goal := {goal}) (cuts := {list(cuts[1:])})",
                f"    {cuts[0]} {pts} [{','.join(children[1:])}] = false := by decide +kernel", ""]
    out += [f"def r{n}_{j} : Row {goal} {list(cuts)} :=",
            f"  accept {cuts[0]} {pts}",
            "    [" + ",\n     ".join(children) + "] (by decide +kernel)", ""]


def pilot():
    """只在九个额外代表上排除三次正增量且依次满足 12、17、23 的路径。"""
    layers = [extra_seven()]
    for gate, count, size in ((12, 22, 16), (17, 30, 14), (23, 0, 0)):
        hits, children = grow([p for p, _ in layers[-1]], gate)
        check((hits, len(children)) == (count, size), ("额外路径变化", gate, hits, len(children)))
        layers.append(scored(children))
    ns = "Triangles16.Cert.Trail.Extra"
    out = header(["Trail"], ns)
    for n in (9, 8, 7):
        parents, children = layers[n-7:n-5]
        total = 0
        fault = False
        for j, (shape, s) in enumerate(parents):
            p = grid(shape)
            links = checked_edges(p, s, children, PILOT_CUTS[n-7])
            inject = len(links) >= 2 and not fault
            add_row(out, n, j, p, links, inject, PILOT_CUTS[n-7:], pilot=True)
            fault |= inject
            total += len(links)
        check(total == (22, 30, 0)[n-7], ("额外补点数量异常", n, total))
        print("独立小表", n, "行数", len(parents), "补点", total)
    names = ",".join(f"r7_{j}" for j in range(len(layers[0])))
    out += [f"def extra : List (Row {PILOT_GOAL} [12,17,23]) := [{names}]", "",
            "theorem size : extra.length = 9 := by decide +kernel", "",
            "theorem blocked {L : List ZPoint} (m : L ∈ extra.map Row.pts)",
            "    (P : Finset Point) (e : SimMap) (eq : P.map e.emb = plane L) :",
            f"    Valid {PILOT_GOAL} [12,17,23] P := by",
            "  obtain ⟨r,_,rfl⟩ := List.mem_map.mp m",
            "  exact r.proof P e eq", "",
            "#print axioms size", "#print axioms blocked", f"end {ns}", ""]
    yield "Trail7Extra", out


def render(dense=False):
    """按编译顺序输出。每一条边都将目标代表作为一条带证明的 Row。"""
    ns = "Triangles16.Cert.Trail"
    cuts = DENSE_CUTS if dense else CUTS
    totals = (10, 68, 719, 5554, 11460) if dense else (10, 68, 719, 18160, 14313)
    layers = [ordinary(n, dense) for n in range(3, 7)] + [seven(dense), short_seeds()]
    check(layers[0] == [(FIRST, 1)], "起始三角形变化")
    check(tuple(map(len, layers)) == (1, 4, 24, 385, 1835 if dense else 9615, 2734),
          "主路线表行数变化")
    for layer in layers:
        check(all(a[0] < b[0] for a, b in zip(layer, layer[1:])), "代表表有重复或未排序")

    # 五核的额外七点行不应在六点后继中。它们的八点后继也单独检查。
    extra = difference(layers[4], ordinary(7, dense))
    extra_count, extra_children = grow([p for p, _ in extra], 12)
    check((len(extra), extra_count, len(extra_children)) == (9, 22, 16), "五核额外分支变化")
    expected_extra = scored(extra_children)
    normal_children = ordinary(8, dense)
    check(not difference(expected_extra, layers[5]), "额外八点代表不在主表")
    check(difference(expected_extra, normal_children) == expected_extra, "额外八点与普通分支重复")

    imports = ["Layer8", "TrailBridge"]
    normal = []
    for n in (7, 6, 5, 4, 3):
        parents, children = layers[n-3:n-1]
        # 七点行数多，六点每行补点多。三至五点放在同一文件。
        size = 512 if n == 7 else 96 if n == 6 else len(parents)
        seen = [False] * len(children)
        via_extra = [False] * len(children)
        total = special = 0
        blocks = []
        if n == 5:
            normal = header(imports, ns)
        for start in range(0, len(parents), size):
            count = min(size, len(parents)-start)
            out = header(imports, ns) if n >= 6 else normal
            fault = False
            for j in range(start, start + count):
                shape, score = parents[j]
                p = grid(shape)
                links = checked_edges(p, score, children, cuts[n-3])
                special_parent = n == 7 and parents[j] in extra
                for _, target, _ in links:
                    if special_parent:
                        via_extra[target] = True
                    else:
                        seen[target] = True
                total += len(links)
                if special_parent:
                    special += len(links)
                inject = len(links) >= 2 and not fault
                add_row(out, n, j, p, links, inject, cuts[n-3:])
                fault |= inject
            if n >= 6:
                mod = f"Trail{n}_{start}_{count}"
                blocks.append(mod)
                yield mod, out + [f"end {ns}", ""]

        expected = normal_children if n == 7 else ordinary(n + 1, dense)
        reached = [p for p, hit in zip(children, seen, strict=True) if hit]
        check(reached == expected, ("普通分支后继未逐行匹配", n))
        reached_extra = [p for p, hit in zip(children, via_extra, strict=True) if hit]
        check(reached_extra == (expected_extra if n == 7 else []), ("额外后继未逐行匹配", n))
        check(special == (extra_count if n == 7 else 0), ("额外分支补点总数变化", n))
        check(total - special == totals[n-3], ("普通补点总数变化", n))
        print(n, "行数", len(parents), "普通补点", total - special, "额外补点", special,
              "后继类数", len(reached), "+", len(reached_extra), flush=True)
        if n == 7:
            yield "Trail7", [*(f"import Triangles16.{mod}" for mod in blocks), ""]
            imports = ["Trail7"]
        elif n == 6:
            imports = blocks

    tr = transform(find_map(FIRST, grid(FIRST)))
    prefix = ",".join(map(str, cuts[:5]))
    normal += ["theorem normal (P : Finset Point) (tri : IsRightIsosceles P) :",
               f"    Valid Finish ([{prefix}] ++ gates) P :=",
               f"  start r3_0 {tr} (by decide +kernel) tri", "",
               "#print axioms normal", f"end {ns}", ""]
    yield "TrailNormal", normal


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--pilot", action="store_true", help="只验五核新增的九个七点代表")
    modes.add_argument("--dense", action="store_true", help="普通路径只保留七分以上的七点代表")
    parser.add_argument("--compare", action="store_true", help="与收录的 Lean 源码逐字节比较")
    args = parser.parse_args()
    # 全部对拍成功后再写入，避免在校验失败时留下已生成的部分分块。
    modules = list(pilot() if args.pilot else render(args.dense))
    subdir = "short7" if args.dense else "trail7" if args.pilot else "roots"
    folder = ROOT / "Triangles16" if args.compare else ROOT / "build" / subdir
    if not args.compare:
        folder.mkdir(parents=True, exist_ok=True)
    for name, lines in modules:
        data = "\n".join(lines).encode("utf-8")
        path = folder / (name + ".lean")
        if not args.compare and not path.exists():
            with path.open("xb") as stream:
                stream.write(data)
        check(path.read_bytes() == data, ("生成内容不一致", path))
        print(name, len(data), "字节", flush=True)


if __name__ == "__main__":
    main()
