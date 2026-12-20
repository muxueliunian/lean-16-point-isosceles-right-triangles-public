"""校验 Kurz, arXiv:2112.12716v2，附录 A 第 46 页的 14 行坐标。
https://arxiv.org/pdf/2112.12716v2#page=46
仅检查给定构型，未重做命题 18 的完整分类。运行 python -B src/exceptions.py。
"""

from itertools import combinations, permutations
from pathlib import Path
import re


def dist(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def by_lengths(points):
    triangles = []
    for i, j, k in combinations(range(len(points)), 3):
        a, b, c = points[i], points[j], points[k]
        p, q, r = sorted((dist(a, b), dist(b, c), dist(c, a)))
        if p > 0 and p == q and p + q == r:
            triangles.append((i, j, k))
    return triangles


def by_rotation(points):
    # 两条直角边中恰有一种次序满足逆时针转 90 度。
    triangles = []
    for i, j in permutations(range(len(points)), 2):
        x, y = points[i]
        u, v = points[j]
        third = (x - (v - y), y + (u - x))
        if third in points:
            triangles.append(tuple(sorted((i, j, points.index(third)))))
    return sorted(triangles)


def closure(seed, triangles):
    grown = list(seed)
    while True:
        size = len(grown)
        for triple in triangles:
            missing = [i for i in triple if i not in grown]
            if len(missing) == 1:
                grown.extend(missing)
        if len(grown) == size:
            return sorted(grown)


def smallest_closed_sets(n, triangles):
    # 独立检查，逐个列出闭子集，按大小为每个起始三角形取首个闭超集。
    closed = []
    for size in range(3, n + 1):
        for subset in combinations(range(n), size):
            if all(sum(i in subset for i in t) != 2 for t in triangles):
                closed.append(subset)
    return [list(next(s for s in closed if all(i in s for i in t))) for t in triangles]


def similar(source, target):
    # 固定源点集前两点，遍历它们的有序像及两个方向，清除分母后直接比较坐标。
    (x, y), (u, v) = source[:2]
    dx, dy = u - x, v - y
    scale = dx * dx + dy * dy
    expected = sorted((scale * p, scale * q) for p, q in target)
    for (a, b), (c, d) in permutations(target, 2):
        for sign in (1, -1):
            image = []
            for p, q in source:
                along = (p - x) * dx + (q - y) * dy
                across = sign * ((q - y) * dx - (p - x) * dy)
                image.append((a * scale + along * (c - a) - across * (d - b),
                              b * scale + along * (d - b) + across * (c - a)))
            if sorted(image) == expected:
                return True
    return False


def validate(rows):
    if len(rows) != 14:
        raise ValueError("应有 14 行")
    previous = []
    maxima = []
    for line, row in enumerate(rows, 1):
        if not re.fullmatch(r"-?[0-9]+(?: -?[0-9]+){17}", row):
            raise ValueError(f"第 {line} 行需要 18 个空格分隔整数")
        values = list(map(int, row.split()))
        points = list(zip(values[::2], values[1::2]))
        if any(p == q for p, q in combinations(points, 2)):
            raise ValueError(f"第 {line} 行有重合点")
        triangles = by_lengths(points)
        rotated = by_rotation(points)
        if triangles != rotated:
            raise ValueError(f"第 {line} 行两种三角形判定不一致")
        if len(triangles) != 17:
            raise ValueError(f"第 {line} 行三角形数为 {len(triangles)}")
        if any(all(i not in t for t in triangles) for i in range(9)):
            raise ValueError(f"第 {line} 行有孤立点")
        grown = [closure(t, triangles) for t in triangles]
        if grown != smallest_closed_sets(9, rotated):
            raise ValueError(f"第 {line} 行两种闭包算法不一致")
        maxima.append(max(map(len, grown)))
        if maxima[-1] == 9:
            raise ValueError(f"第 {line} 行可以逐点补全")
        for earlier, other in enumerate(previous, 1):
            if similar(other, points):
                raise ValueError(f"第 {line} 行与第 {earlier} 行相似")
        previous.append(points)
    return maxima


def fault_tests(rows):
    # 不改文件。注入重复点、坐标损坏、字段缺失及经过反射和缩放的重复行。
    coords = list(map(int, rows[0].split()))
    reflected = [(3 * y + 4, 3 * x - 9) for x, y in zip(coords[::2], coords[1::2])]
    duplicate = " ".join(f"{x} {y}" for x, y in reversed(reflected))
    for damaged, reason in (
        (" ".join(map(str, coords[2:4] + coords[2:])), "重合点"),
        (" ".join(map(str, [1000000] + coords[1:])), "三角形数"),
        (rows[0].rsplit(" ", 1)[0], "18 个"),
        (duplicate, "相似"),
    ):
        try:
            validate([rows[0], damaged] + rows[2:])
        except ValueError as exc:
            if reason not in str(exc):
                raise
        else:
            raise RuntimeError(f"未拦截故障：{reason}")
    grid = [(i, j) for i in range(3) for j in range(3)]
    triples = by_lengths(grid)
    if triples != by_rotation(grid) or closure((0, 1, 3), triples) != list(range(9)):
        raise RuntimeError("能逐点补全的网格对照测试失败")


if __name__ == "__main__":
    source = Path(__file__).resolve().parents[1] / "data" / "exception9.txt"
    rows = source.read_text(encoding="ascii").splitlines()
    maxima = validate(rows)
    fault_tests(rows)
    print("14 行均为 9 个互异点，含 17 个等腰直角三角形，无孤立点。")
    print("238 个起始三角形均无法补全，按行的最大闭包大小为", *maxima)
    print("91 对均不相似（包括镜像），两种计数与闭包检查一致，故障与网格对照通过。")
