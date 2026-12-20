"""直接比对短路线各层和全面枚举，检查九点例外能否补到 23 分及高分层删除路径。"""

from itertools import combinations
from pathlib import Path

from classify9 import COEFFS, normalized, twice_third
from oracle.triangles import verify

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "build" / "target"


def check(condition, details):
    if not condition:
        raise ValueError(details)


def rows(n, threshold):
    with (TARGET / f"{n}.txt").open(encoding="ascii") as stream:
        for line in stream:
            if int(line.split(" ", 1)[0]) < threshold:
                continue
            count, *values = map(int, line.split())
            check(len(values) == 2 * n, (n, line))
            yield count, tuple(zip(values[::2], values[1::2]))


def extensions(points):
    old = tuple((2 * x, 2 * y) for x, y in points)
    # 重复生成同一个新点时，只对实际坐标重算一次。
    candidates = sorted(twice_third(a, b, m) for a, b in combinations(points, 2)
                        for m in COEFFS)
    previous = None
    for z in candidates:
        if z == previous or z in old:
            continue
        previous = z
        child = old + (z,)
        yield len(verify(child)), child


def small():
    current = [normalized(((0, 0), (1, 0), (0, 1)))]
    for n, threshold, count in ((4, 2, 4), (5, 4, 8), (6, 8, 11), (7, 14, 8), (8, 21, 0)):
        found = []
        for parent in current:
            for score, child in extensions(parent):
                if score >= threshold:
                    shape = normalized(child)
                    if shape not in found:
                        found.append(shape)
        reference = sorted(points for _, points in rows(n, threshold))
        check(len(found) == count and sorted(found) == reference, (n, threshold, len(found)))
        print(f"短路线 {n} 点 ≥{threshold}，{len(found)} 类，与完整表逐项相同")
        current = found


def exceptions():
    source = ROOT / "data" / "exception9.txt"
    maxima = []
    for row in source.read_text(encoding="ascii").splitlines():
        values = list(map(int, row.split()))
        points = tuple(zip(values[::2], values[1::2]))
        verify(points, expected_points=9, expected_count=17)
        maxima.append(max(score for score, _ in extensions(points)))
    check(maxima == [22] * 14, maxima)
    print("14 个例外各自补一点后的最高分均为 22，均未进入 ≥23 的十点层")


def deletions():
    # 单独研究 11 点时必须有 31 分。12 点的紧分支可专门选出一个 30 分的中间集。
    for n, score, goal, expected in ((10, 23, 17, 11733), (11, 31, 23, 9813),
                                     (12, 40, 30, 8360), (13, 51, 40, 4075),
                                     (14, 64, 51, 1085), (15, 79, 64, 138),
                                     (16, 97, 79, 1)):
        tested = tight = 0
        for m, points in rows(n, score):
            ts = verify(points, expected_points=n, expected_count=m)
            deg = [sum(i in t for t in ts) for i in range(n)]
            low = min(deg)
            first = [i for i in range(n) if deg[i] == low]
            check(low > 0 and m - low >= goal, (n, points))
            if n == 12 and m - low == 30:
                tight += 1
                check(m == 40 and deg == [10] * 12, points)
                first = [i for i in first if any(sum(i in t and j in t for t in ts) >= 3
                                                 for j in range(n) if j != i)]
                check(first, ("无高共度点对", points))
            for i in first:
                remain = [t for t in ts if i not in t]
                after = [(sum(j in t for t in remain), j) for j in range(n) if j != i]
                dm = min(after)[0]
                check(dm > 0, ("出现孤点", points, i))
                if n == 12:
                    check(len(remain) - dm >= 23 and (len(remain) >= 31 or dm >= 3), points)
                    for d, j in after:
                        if d == dm:
                            check(all(any(k in t and j not in t for t in remain)
                                      for k in range(n) if k not in (i, j)), (points, i, j))
            tested += 1
        check(tested == expected, (n, tested))
        print(f"回查 {n} 点 ≥{score} 共 {tested} 类" + (f"，单删最高 30 分有 {tight} 类" if n == 12 else ""))


def export_catalogue():
    """导出 CatalogueChecks 的候选输入。文件不包含证明项。"""
    gates = (1, 2, 4, 8, 14, 21, 17, 23, 30, 40, 51, 64, 79, 97)
    limits = (1, 4, 8, 11, 15, 20, 28, 35, 43, 52, 64, 74, 85, 97)
    expected = (1, 4, 8, 11, 8, 0, 6473, 11733, 18542, 8360, 4075, 1085, 138, 1)
    lines = []
    for n, (gate, limit, size) in enumerate(zip(gates, limits, expected, strict=True), 3):
        layer = list(rows(n, gate))
        check(len(layer) == size, ("条数", n, len(layer)))
        for score, points in layer:
            check(score <= limit, ("得分超限", n, score, points))
            verify(points, expected_points=n, expected_count=score)
            lines.append(" ".join(map(str, [n, score, *(v for p in points for v in p)])))
    check(lines[0] == "3 1 0 0 1 -1 2 0", "起始三角形错误")
    output = ROOT / "build" / "catalogue.txt"
    output.write_text("\n".join(lines) + "\n", encoding="ascii", newline="\n")
    check(output.read_text(encoding="ascii").splitlines() == lines, "代表表写回不一致")
    print(f"build/catalogue.txt 共 {len(lines)} 行。起点、分层上限与每行实际三角形数通过检查。")


if __name__ == "__main__":
    small()
    exceptions()
    deletions()
    export_catalogue()
