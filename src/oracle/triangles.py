"""用两种整数算法核对给定点集的全部等腰直角三角形。"""

import argparse
from bisect import bisect_left
from itertools import combinations, pairwise, zip_longest
import json
from pathlib import Path
from typing import Sequence

Point = tuple[int, int]
Triple = tuple[int, int, int]


def _points(rows: Sequence[Sequence[int]]) -> list[Point]:
    if not isinstance(rows, (list, tuple)):
        raise ValueError("请提供整数点列表")
    result = []
    for i, row in enumerate(rows):
        if not isinstance(row, (list, tuple)) or len(row) != 2:
            raise ValueError(f"点 {i} 必须包含两个坐标")
        x, y = row
        if type(x) is not int or type(y) is not int:
            raise ValueError(f"点 {i} 的坐标必须是整数")
        result.append((x, y))
    for a, b in pairwise(sorted(result)):
        if a == b:
            raise ValueError(f"重复点 {a}")
    return result


def _dist2(a: Point, b: Point) -> int:
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def by_distances(points: Sequence[Point]) -> list[Triple]:
    """逐个检查互异点的无序三元组，三边平方应为 d, d, 2d。"""
    result = []
    for i, j, k in combinations(range(len(points)), 3):
        a, b, c = points[i], points[j], points[k]
        u, v, w = sorted((_dist2(a, b), _dist2(a, c), _dist2(b, c)))
        if u > 0 and u == v and w == 2 * u:
            result.append((i, j, k))
    return result


def by_rotation(points: Sequence[Point]) -> list[Triple]:
    """逐个检查有向直角边，只逆时针转 90 度。直接二分查找第三点。"""
    ordered = sorted((p, i) for i, p in enumerate(points))
    result = []
    for i, (x, y) in enumerate(points):
        for j, (u, v) in enumerate(points):
            if i == j:
                continue
            target = (x - (v - y), y + (u - x))
            pos = bisect_left(ordered, (target, -1))
            if pos < len(ordered) and ordered[pos][0] == target:
                a, b, c = sorted((i, j, ordered[pos][1]))
                result.append((a, b, c))
    return sorted(result)


def verify(
    points: Sequence[Sequence[int]],
    *,
    expected_points: int | None = None,
    expected_count: int | None = None,
) -> list[Triple]:
    """校验互异整数点，返回按字典序排列的无序三元组，下标从 0 开始。"""
    pts = _points(points)
    if expected_points is not None and (
        type(expected_points) is not int or len(pts) != expected_points
    ):
        raise ValueError(f"预期点数 {expected_points!r}，实际 {len(pts)}")
    distances = by_distances(pts)
    rotations = by_rotation(pts)
    for i, (a, b) in enumerate(zip_longest(distances, rotations)):
        if a != b:
            raise ValueError(f"两种算法在索引 {i} 不一致，边长法 {a}，旋转法 {b}")
    if expected_count is not None and (
        type(expected_count) is not int or len(distances) != expected_count
    ):
        raise ValueError(f"预期三角形数 {expected_count!r}，实际 {len(distances)}")
    return distances


def load_sample(path: Path) -> tuple[int, list[Triple]]:
    """允许直接输入点列表，带元数据的见证必须声明点数和三角形数。"""
    data = json.loads(path.read_text(encoding="utf-8-sig"))
    if isinstance(data, list):
        return len(data), verify(data)
    if not isinstance(data, dict) or "points" not in data:
        raise ValueError("需要点列表或带 points 字段的见证")
    for field in ("expected_points", "expected_count"):
        if type(data.get(field)) is not int:
            raise ValueError(f"见证缺少整数字段 {field}")
    triples = verify(
        data["points"],
        expected_points=data["expected_points"],
        expected_count=data["expected_count"],
    )
    return len(data["points"]), triples


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, help="整数点列表或见证 JSON 文件")
    parser.add_argument("--triples", action="store_true", help="输出所有三元组，编号从 0 开始")
    args = parser.parse_args()
    try:
        n, triples = load_sample(args.path)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(f"{n} 个互异整数点，{len(triples)} 个等腰直角三角形，两种算法的三元组逐项一致。")
    if args.triples:
        print(json.dumps(triples))


if __name__ == "__main__":
    main()
