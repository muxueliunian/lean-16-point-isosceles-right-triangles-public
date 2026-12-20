"""默认重建三至七点的 Lean 数据，--ten 切换到十点门槛。--write 才写入文件。"""

import argparse
from itertools import combinations, groupby, islice, permutations
from math import gcd
from pathlib import Path

from typing import NamedTuple

from check_paths import extensions, rows as target_rows
from classify9 import normalized
from oracle.triangles import verify

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "build" / "catalogue.txt"
LIMITS = (1, 4, 8, 11, 15, 20, 28, 35)


class Profile(NamedTuple):
    name: str
    gates: tuple[int, ...]
    sizes: tuple[int, ...]
    transitions: tuple[int, ...]


SMALL = Profile("small", (1, 2, 4, 8, 14, 21), (1, 4, 8, 11, 8, 0),
                (10, 40, 46, 36, 0))
TEN = Profile("ten", (1, 2, 4, 7, 12, 18, 26, 36), (1, 4, 8, 27, 32, 24, 6, 0),
              (10, 40, 77, 138, 115, 27, 0))


def read_rows(profile):
    if profile == TEN:
        return [(points, score) for n, gate in enumerate(profile.gates, 3)
                for score, points in target_rows(n, gate)]
    rows = []
    with SOURCE.open(encoding="ascii") as stream:
        for line in islice(stream, sum(profile.sizes)):
            n, score, *coords = map(int, line.split())
            if len(coords) != n * 2:
                raise ValueError(f"第 {len(rows) + 1} 行字段数错误")
            rows.append((tuple(zip(coords[::2], coords[1::2])), score))
    return rows


def check_rows(profile, rows):
    expected = [n for n, count in enumerate(profile.sizes, 3) for _ in range(count)]
    if [len(points) for points, _ in rows] != expected:
        raise ValueError("代表表各层行数或顺序错误")
    for i, (points, score) in enumerate(rows):
        verify(points, expected_count=score)
        n = len(points)
        if not profile.gates[n - 3] <= score <= LIMITS[n - 3]:
            raise ValueError(f"行 {i} 分数越界")
        if normalized(points) != points or (points, score) in rows[:i]:
            raise ValueError(f"行 {i} 坐标未规范化或重复")
    if rows[0] != (((0, 0), (1, -1), (2, 0)), 1):
        raise ValueError("起始行错误")


def twice(points):
    return tuple((2 * x, 2 * y) for x, y in points)


def six(p, q):
    x, y = p
    u, v = q
    dx, dy = u - x, v - y
    return ((2*(x-dy), 2*(y+dx)), (2*(x+dy), 2*(y-dx)),
            (2*(u+dy), 2*(v-dx)), (2*(u-dy), 2*(v+dx)),
            (x+u-dy, y+v+dx), (x+u+dy, y+v-dx))


def maps_to(source, target, transform):
    a, b, c, d, mirror, den = transform
    if den <= 0 or a*a + b*b == 0:
        return False
    sign = -1 if mirror else 1
    image = sorted((a*x - b*sign*y + c, b*x + a*sign*y + d) for x, y in source)
    return image == sorted((den*x, den*y) for x, y in target)


def find_map(source, target):
    # 固定源列表前两点，穷举其有序像及镜像方向，所有等式均清除分母。
    (x, y), (u, v) = source[:2]
    for mirror in (False, True):
        sign = -1 if mirror else 1
        dx, dy = u - x, sign * (v - y)
        den = dx*dx + dy*dy
        for (X, Y), (U, V) in permutations(target, 2):
            a = dx*(U-X) + dy*(V-Y)
            b = dx*(V-Y) - dy*(U-X)
            c = X*den - a*x + b*sign*y
            d = Y*den - b*x - a*sign*y
            factor = gcd(a, b, c, d, den)
            tr = (a//factor, b//factor, c//factor, d//factor, mirror, den//factor)
            if maps_to(source, target, tr):
                return tr
    raise ValueError(f"无法匹配 {source} 与 {target}")


def make_links(profile, points, score, rows):
    old = twice(points)
    bag = sorted(z for p, q in combinations(points, 2) for z in six(p, q))
    links = []
    for z, hits in groupby(bag):
        total = score + sum(1 for _ in hits)
        if z in old or total < profile.gates[len(points) - 2]:
            continue
        child = (z,) + old
        target = normalized(child)
        idx = rows.index((target, total))
        links.append((z, idx, find_map(child, target)))
    return links


def check_links(profile, rows, links):
    # 与累积次数法独立，按 check_paths 的另一组补点公式逐一重算实际得分。
    counts = [0] * len(profile.transitions)
    reached = [False] * len(rows)
    reached[0] = True
    candidates = 0
    for i, ((points, _), outgoing) in enumerate(zip(rows, links, strict=True)):
        expected = []
        for score, child in extensions(points):
            candidates += 1
            if score >= profile.gates[len(points) - 2]:
                expected.append((child[-1], score))
        if [z for z, _, _ in outgoing] != [z for z, _ in expected]:
            raise ValueError(f"行 {i} 合格扩展缺失、重复或多余")
        for (z, idx, tr), (_, score) in zip(outgoing, expected, strict=True):
            if not 0 <= idx < len(rows) or rows[idx][1] != score:
                raise ValueError(f"行 {i} 的目标索引或分数错误")
            if not maps_to((z,) + twice(points), rows[idx][0], tr):
                raise ValueError(f"行 {i} 的变换坐标错误")
            reached[idx] = True
        counts[len(points) - 3] += len(outgoing)
    if not all(reached):
        raise ValueError(f"存在未被任何父行覆盖的代表，首个下标 {reached.index(False)}")
    if tuple(counts) != profile.transitions:
        raise ValueError(f"转移条数异常 {counts}")
    return counts, candidates


def fault_tests(profile, rows, links):
    def reject(test, *args):
        try:
            test(profile, *args)
        except ValueError:
            return
        raise RuntimeError("未检测到损坏的输入")

    points, score = rows[0]
    reject(check_rows, [(points, score + 1)] + rows[1:])
    reject(check_rows, [(((99, 0),) + points[1:], score)] + rows[1:])
    reject(check_links, rows, [links[0][1:]] + links[1:])
    z, idx, (a, b, c, d, m, den) = links[0][0]
    bad = (z, idx, (a, b, c + 1, d, m, den))
    reject(check_links, rows, [[bad] + links[0][1:]] + links[1:])


def render(profile, rows, links):
    def point(p):
        return f"({p[0]}, {p[1]})"

    def link(z, idx, tr):
        a, b, c, d, mirror, den = tr
        transform = f"⟨{a}, {b}, {c}, {d}, {str(mirror).lower()}, {den}⟩"
        return f"⟨{point(z)}, {idx}, {transform}⟩"

    lines = ["import Triangles16.Certificate", "", "namespace Triangles16.Cert", "open Witness", ""]
    names = []
    for i, ((points, score), outgoing) in enumerate(zip(rows, links, strict=True)):
        names.append(f"{profile.name}{i}")
        pts = ", ".join(map(point, points))
        edges = ",\n   ".join(link(*item) for item in outgoing)
        lines.extend([f"def {names[-1]} : Row :=", f"  ⟨[{pts}], {score},", f"  [{edges}]⟩", ""])
    lines.extend([f"def {profile.name} : List Row :=", "  [" + ", ".join(names) + "]",
                  "", "end Triangles16.Cert", ""])
    return "\n".join(lines).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ten", action="store_true", help="使用 build/target 中三至十点的数据")
    parser.add_argument("--write", action="store_true", help="更新所选模式的 Lean 数据文件")
    args = parser.parse_args()
    profile = TEN if args.ten else SMALL
    output = ROOT / "Triangles16" / f"{profile.name.capitalize()}Data.lean"
    rows = read_rows(profile)
    check_rows(profile, rows)
    links = [make_links(profile, points, score, rows) for points, score in rows]
    counts, candidates = check_links(profile, rows, links)
    fault_tests(profile, rows, links)
    content = render(profile, rows, links)
    if args.write:
        output.write_bytes(content)
    if not output.is_file() or output.read_bytes() != content:
        parser.error(f"{output.name} 缺失或与重建结果不同，在当前命令后加 --write 重新生成")
    if args.ten:
        print(f"三至十点各层 {list(profile.sizes)}，独立复核 {candidates} 个候选")
    print(f"{len(rows)} 行，{sum(counts)} 条转移 {counts}，4 项故障测试通过，逐字节一致")


if __name__ == "__main__":
    main()
