"""从 6、7 点核重建 Kurz 命题 18 的 9 点例外类。
原文 https://arxiv.org/pdf/2112.12716v2#page=12 ，附录 A 第 46 页。
在项目根运行 python -B src/classify9.py。只读 build/target 和 data。

枚举依赖 6、7 点核心列表的完备性，以及原文对最大 1-扩张子集
大小及双补点的归约。相似去重直接比较全部规范坐标，包含镜像。
"""

from bisect import bisect_left
from itertools import combinations, permutations
from math import gcd
from pathlib import Path

from exceptions import by_lengths, by_rotation, closure, dist, similar, validate

ROOT = Path(__file__).resolve().parents[1]
# 复系数的两倍。补点 z = a + m * (b-a) / 2。
COEFFS = ((0, 2), (2, 2), (0, -2), (2, -2), (1, 1), (1, -1))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def normalized(points):
    """枚举直径的两个方向及镜像。点积与行列式清除分母，公因子约分。"""
    pairs = [(dist(p, q), p, q) for p, q in combinations(points, 2)]
    diameter = max(t[0] for t in pairs)
    best = None
    for dsq, (x, y), (u, v) in pairs:
        if dsq != diameter:
            continue
        dx, dy = u - x, v - y
        coords = [((p - x) * dx + (q - y) * dy,
                   (q - y) * dx - (p - x) * dy) for p, q in points]
        div = gcd(*(n for pair in coords for n in pair))
        coords = [(p // div, q // div) for p, q in coords]
        width = dsq // div
        for reverse in (False, True):
            for sign in (1, -1):
                form = tuple(sorted((width - p if reverse else p, sign * q)
                                    for p, q in coords))
                if best is None or form < best:
                    best = form
    return best


def insert_distinct(items, value):
    index = bisect_left(items, value)
    if index == len(items) or items[index] != value:
        items.insert(index, value)


def read_cores(s):
    threshold = 15 if s == 7 else 10
    path = ROOT / "build" / "target" / f"{s}.txt"
    cores = []
    for line, row in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        score, *values = map(int, row.split())
        check(len(values) == 2 * s, f"{path.name} 第 {line} 行字段数错误")
        points = tuple(zip(values[::2], values[1::2]))
        check(all(a != b for a, b in combinations(points, 2)), "核心有重合点")
        triples = by_lengths(points)
        check(len(triples) == score and triples == by_rotation(points),
              f"{path.name} 第 {line} 行计数不符")
        if score >= threshold:
            check(any(len(closure(t, triples)) == s for t in triples),
                  "核心不能由三角形逐点生成")
            check(not any(similar(points, other) for other in cores), "核心重复")
            cores.append(points)
    scores = sorted(len(by_lengths(c)) for c in cores)
    check(scores == ([15, 15] if s == 7 else [10, 10, 10, 11]), "高分核列表异常")
    return cores


def twice_third(a, b, coeff):
    x, y = a
    u, v = b
    r, t = coeff
    return (2 * x + r * (u - x) - t * (v - y),
            2 * y + t * (u - x) + r * (v - y))


def candidates(core):
    # 固定无序点对的一种次序。系数取有序对，覆盖两种指派。
    for (x, y), (u, v) in combinations(core, 2):
        for m, n in permutations(COEFFS, 2):
            dx, dy = n[0] - m[0], n[1] - m[1]
            scale = dx * dx + dy * dy
            # (b-a) * scale / 2 = ((u,v)-(x,y)) * conj(n-m)
            rx, ry = (u - x) * dx + (v - y) * dy, (v - y) * dx - (u - x) * dy
            a = (x * scale - m[0] * rx + m[1] * ry,
                 y * scale - m[0] * ry - m[1] * rx)
            b = (a[0] + 2 * rx, a[1] + 2 * ry)
            check(twice_third(a, b, m) == (2 * x * scale, 2 * y * scale)
                  and twice_third(a, b, n) == (2 * u * scale, 2 * v * scale),
                  "外点反解未能还原补点")
            inside = tuple((i * scale, j * scale) for i, j in core)
            if a == b or a in inside or b in inside:
                continue
            first = inside + (a, b)
            if len(core) == 7:
                yield first
                continue
            # 两条双补点边共享一个外点。第二条边只用一个补点生成，
            # 先不要求第二个补点存在，留给闭核和三角形筛选。
            doubled = tuple((2 * i, 2 * j) for i, j in first)
            for shared in (a, b):
                for anchor in inside:
                    for coeff in COEFFS:
                        c = twice_third(shared, anchor, coeff)
                        if c not in doubled:
                            yield doubled + (c,)


def classify(s):
    cores = read_cores(s)
    all_shapes, closed_shapes = [], []
    raw = 0
    for core in cores:
        for points in candidates(core):
            raw += 1
            shape = normalized(points)
            insert_distinct(all_shapes, shape)
            # 保留原来的核标记，避免同型点集第一次出现的核恰好不闭。
            if not any(i < s and j < s <= k for i, j, k in by_rotation(points)):
                insert_distinct(closed_shapes, shape)

    survivors = []
    exceptions = []
    for points in closed_shapes:
        triangles = by_lengths(points)
        check(triangles == by_rotation(points), "两种三角形判定不一致")
        if len(triangles) < 17:
            continue
        largest = max(len(closure(t, triangles)) for t in triangles)
        survivors.append((len(triangles), largest))
        if largest < 9:
            check(len(triangles) == 17, "出现高于 17 的例外")
            check(largest == s, "最大闭包大小和分支不同")
            exceptions.append(points)
    print(f"s={s} 核数 {len(cores)}，无重合生成次数 {raw}，相似类 {len(all_shapes)}，"
          f"有闭核 {len(closed_shapes)}，有闭核且至少 17 个三角形 {len(survivors)}，"
          f"不能逐点生成 {len(exceptions)}")
    check(len(all_shapes) == (209 if s == 7 else 13907), "与原文候选类数不同")
    return exceptions


def compare(groups, rows):
    validate(rows)
    appendix = []
    for row in rows:
        fields = list(map(int, row.split()))
        appendix.append(tuple(zip(fields[::2], fields[1::2])))
    claimed = []
    for s, points_list in groups:
        lines = []
        for points in points_list:
            # 另用穷举有序像的相似判定，逐行比较，而非仅比较个数。
            matches = [i for i, original in enumerate(appendix, 1)
                       if similar(points, original)]
            check(len(matches) == 1, f"s={s} 附录匹配异常 {matches}")
            line = matches[0]
            check(points == normalized(appendix[line - 1]), "规范坐标不同")
            lines.append(line)
        print(f"s={s} 按生成类的规范坐标排序，对应附录行号", *lines)
        claimed.extend(lines)
    check(sorted(claimed) == list(range(1, 15)), "附录漏项或重项")


if __name__ == "__main__":
    groups = [(s, classify(s)) for s in (7, 6)]
    rows = (ROOT / "data" / "exception9.txt").read_text(encoding="ascii").splitlines()
    compare(groups, rows)
    print("14 类与附录逐类相似，顺序无关，未发现重复或遗漏。")
