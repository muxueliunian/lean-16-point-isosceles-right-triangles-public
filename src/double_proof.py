"""按 DoubleFrame.frames 的原始顺序为五核、六核产生覆盖证书。

默认写入 build/trail7/DoubleProof.lean，--dense 使用七分版行号，写入 build/short7。
--compare 与 Triangles16 下的证书逐字节比较。
每行恰好提供一项。只有重复坐标的框架才标为 none，是否可略过由 Lean 复核。
"""
import argparse
from bisect import bisect_left
from itertools import combinations, pairwise, permutations

from check_frames import diff, distinct, mul, unique
from check_paths import check
from check_sources import frames
from classify9 import normalized
from eleven_cert import transform
from grid_proof import ROOT, grid, short_seeds
from oracle.triangles import verify
from small_cert import SMALL, check_rows, find_map, maps_to, read_rows, six
from trail_proof import seven


def candidates(core):
    """小表核的点互异，有序锚点对和无序系数对均依原列表遍历。"""
    check(distinct(core), "核有重复坐标")
    for a, b in permutations(core, 2):
        for m, k in combinations(six((0, 0), (1, 0)), 2):
            outer = tuple(mul(diff(z, m), diff(b, a)) for z in ((0, 0), (2, 0)))
            inside = tuple(mul(diff(z, a), diff(k, m)) for z in core)
            yield outer + inside


def link(q, layer):
    shape = normalized(q)
    j = bisect_left(layer, (shape,))
    check(j < len(layer) and layer[j][0] == shape, ("框架没有目标代表", q))
    target = grid(shape)
    verify(q, expected_count=layer[j][1])
    verify(target, expected_count=layer[j][1])
    tr = find_map(q, target)
    check(maps_to(q, target, tr), ("框架映射失败", j, q))
    a, b, c, d, mirror, den = tr
    bad = (a, b, c + 1, d, mirror, den)
    check(not maps_to(q, target, bad), ("未拒绝错误平移", j, q))
    return j, tr, bad


def entry(n, j, tr):
    name = f"r7_{j}" if n == 7 else f"fromEight Layer8.r8_{j}"
    return f"some ⟨{name}, {transform(tr)}⟩"


def section(small, layer, n, gate, indices, sizes, name, cuts, expected_size):
    check(len(layer) == expected_size, ("目标行数错误", n))
    check(all(a[0] < b[0] for a, b in pairwise(layer)), ("目标坐标未严格升序", n))
    selected = [i for i, (p, s) in enumerate(small) if len(p) == n-2 and s >= gate]
    check(selected == indices, ("小表核下标变化", selected))
    out = []
    reached = []
    for i, count in zip(indices, sizes, strict=True):
        entries = []
        total = 0
        for q in candidates(small[i][0]):
            if not distinct(q):
                entries.append("none")
                continue
            j, tr, bad = link(q, layer)
            if not entries:
                damaged = entry(n, j, bad)
            entries.append(entry(n, j, tr))
            reached.append(layer[j][0])
            total += 1
        check((len(entries), total) == (15 * (n-2) * (n-3), count), ("框架数变化", i))
        print(f"small{i} 共 {len(entries)} 行，互异 {total} 行，错误平移均被拒绝")
        proofs = f"doubleProofs{i}"
        source = f"(DoubleFrame.frames small{i}.pts)"
        out += [f"private def {proofs} : List (Option (Row Finish {cuts} × Transform)) :=",
                "  [" + ",\n   ".join(entries) + "]", ""]
        # 两个层次都测试在完整序列中略过首个有效框架、篡改首项变换。
        if i in (6, 15):
            check(entries[0] != "none", ("负测需要第一行互异", i))
            for first in ("none", damaged):
                out += [f"example : checkFrames {n} {source}",
                        f"    ({first} :: {proofs}.tail) = false := by decide +kernel", ""]
        out += [f"private theorem doubleCovered{i} : Covered {n} {cuts} {source} :=",
                f"  covered_of_check (proofs := {proofs}) (by decide +kernel)", ""]
    expected = frames(n-2, gate)
    check(unique(reached) == expected, ("所有框架的坐标未对上", n))
    print(f"{n} 点目标代表 {len(layer)} 行，覆盖 {len(reached)} 种互异框架、{len(expected)} 类")
    cores = f"cores {n-2} {gate}"
    labels = ",".join(f"small{i}.pts" for i in indices)
    out += [f"theorem {name} : ∀ L ∈ {cores}, Covered {n} {cuts} (DoubleFrame.frames L) := by",
            f"  rw [show {cores} = [{labels}] by decide +kernel]",
            "  intro L m",
            "  simp only [List.mem_cons,List.not_mem_nil,or_false] at m",
            "  rcases m with " + " | ".join("rfl" for _ in indices),
            *(f"  · exact doubleCovered{i}" for i in indices), "",
            f"#print axioms {name}", ""]
    return out


def render(dense=False):
    small = read_rows(SMALL)
    check_rows(SMALL, small)
    out = ["import Triangles16.DoubleCheck", "import Triangles16.Trail7", "",
           "-- 由 src/double_proof.py 生成，按双锚框架顺序逐项验证。",
           "namespace Triangles16.Cert.Trail",
           "set_option maxRecDepth 12000", "set_option maxHeartbeats 30000000", ""]
    out += section(small, seven(dense), 7, 5, [6, 7, 8, 9], [244, 228, 216, 224],
                   "five", "(12 :: gates)", 1835 if dense else 9615)
    out += section(small, short_seeds(), 8, 10, [14, 15, 18, 20], [330, 330, 328, 326],
                   "sixFrames", "gates", 2734)
    return "\n".join(out + ["end Triangles16.Cert.Trail", ""]).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dense", action="store_true", help="使用 trail_proof.py --dense 的七点行号")
    parser.add_argument("--compare", action="store_true", help="与收录的 Lean 源码逐字节比较")
    args = parser.parse_args()
    data = render(args.dense)
    folder = ROOT / "Triangles16" if args.compare else ROOT / "build" / ("short7" if args.dense else "trail7")
    path = folder / "DoubleProof.lean"
    if not args.compare and not path.exists():
        folder.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as f:
            f.write(data)
    check(path.read_bytes() == data, ("证书字节不一致", path))
    print(path, len(data), "字节")


if __name__ == "__main__":
    main()
