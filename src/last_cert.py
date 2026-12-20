"""核验 138 个十五点代表的全部单点扩展。仅 --write 更新 LastData.lean。"""

import argparse
from itertools import combinations, groupby
import json
from math import comb
from pathlib import Path

from classify9 import normalized
from exceptions import similar
from oracle.triangles import verify
from small_cert import six, twice

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "build" / "target" / "15.txt"
OUTPUT = ROOT / "Triangles16" / "LastData.lean"


def read_rows():
    rows = []
    with SOURCE.open(encoding="ascii") as stream:
        for line, raw in enumerate(stream, 1):
            score, *fields = map(int, raw.split())
            if len(fields) != 30:
                raise ValueError(f"第 {line} 行坐标数不对")
            rows.append((tuple(zip(fields[::2], fields[1::2])), score))
    return rows


def validate(rows):
    if len(rows) != 138:
        raise ValueError("应有 138 个十五点代表")
    for i, (points, score) in enumerate(rows):
        verify(points, expected_points=15, expected_count=score)
        if not 79 <= score <= 85:
            raise ValueError(f"last{i} 得分超出十五点层范围")
        if normalized(points) != points or (points, score) in rows[:i]:
            raise ValueError(f"last{i} 非规范代表或与已有行重复")


def places(points):
    # 每条记录保留产生该补点的原点对，便于与距离法逐对核对。
    return sorted((z, i, j) for i, j in combinations(range(len(points)), 2)
                  for z in six(points[i], points[j]))


def distance(p, q):
    return (p[0] - q[0])**2 + (p[1] - q[1])**2


def by_lengths(old, pairs, z):
    lengths = [distance(p, z) for p in old]
    hits = []
    for i, j, edge in pairs:
        a, b, c = sorted((lengths[i], lengths[j], edge))
        if a > 0 and a == b and c == a + b:
            hits.append((i, j))
    return hits


def extensions(points, score, bag):
    old = twice(points)
    pairs = [(i, j, distance(old[i], old[j])) for i, j in combinations(range(15), 2)]
    if len(bag) != 6 * len(pairs):
        raise ValueError("缺少补点记录或记录过多")
    # 每个点对须恰有六个不同候选。再按三边平方检查其对应关系。
    ordered = sorted((i, j, z) for z, i, j in bag)
    if [(i, j) for i, j, _ in ordered] != [(i, j) for i, j, _ in pairs for _ in range(6)]:
        raise ValueError("点对记录数不匹配")
    if any(p == q for p, q in zip(ordered, ordered[1:])):
        raise ValueError("同一点对出现重复补点")
    old_hits = 0
    fresh = []
    for z, records in groupby(sorted(bag), key=lambda r: r[0]):
        actual = [(i, j) for _, i, j in records]
        if actual != by_lengths(old, pairs, z):
            raise ValueError(f"补点 {z} 的关联点对与距离法不一致")
        if z in old:
            old_hits += len(actual)
        else:
            total = score + len(actual)
            if total > 97:
                raise ValueError(f"发现候选反例 {z} 得分 {total}，原点集 {points}")
            fresh.append((z, total))
    if old_hits != 3 * score:
        raise ValueError("旧点命中次数与三倍得分不符")
    return old_hits, fresh


def witness(points, sample):
    # 第一种方法比较所有规范坐标，第二种穷举有序像和镜像方向。
    if normalized(points) != normalized(sample) or not similar(points, sample):
        raise ValueError("发现与附录见证不相似的 97 分扩展")
    verify(points, expected_points=16, expected_count=97)


def histogram(values):
    return [(value, sum(1 for _ in group)) for value, group in groupby(sorted(values))]


def audit(rows, sample):
    winners, maxima = [], []
    old_hits = fresh_count = 0
    for index, (points, score) in enumerate(rows):
        hits, fresh = extensions(points, score, places(points))
        old_hits += hits
        fresh_count += len(fresh)
        maxima.append(max([score] + [s for _, s in fresh]))
        for z, total in fresh:
            if total == 97:
                witness((z,) + twice(points), sample)
                winners.append((index, score, z, 97 - score))
    if not winners:
        raise ValueError("未找到 97 分扩展")
    generated = len(rows) * comb(15, 2) * 6
    print("原得分及行数", histogram(s for _, s in rows))
    print("扩展最高分及行数", histogram(maxima))
    print(f"{len(rows)} 行，共 {generated} 次补点，旧点出现 {old_hits} 次，"
          f"新点出现 {generated - old_hits} 次，逐行去重后 {fresh_count} 个新点")
    print(f"达到 97 分的扩展共 {len(winners)} 个，均与附录构型相似")
    for idx, score, z, count in winners:
        print(f"last{idx} 原得分 {score}，双倍坐标下新增 {z}，增加 {count} 个三角形")


def fault_tests(rows, sample):
    def reject(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise RuntimeError("故障输入未被识别")

    points, score = rows[0]
    reject(validate, rows[:-1])
    reject(validate, [(points, score + 1)] + rows[1:])
    reject(validate, [(((10000, 0),) + points[1:], score)] + rows[1:])
    bag = places(points)
    reject(extensions, points, score, bag[:-1])
    _, i, j = bag[0]
    reject(extensions, points, score, [((10000, 0), i, j)] + bag[1:])
    reject(extensions, points, score - 1, bag)
    reject(witness, ((10000, 0),) + sample[1:], sample)


def render(rows):
    lines = ["import Triangles16.Certificate", "", "namespace Triangles16.Cert", "open Witness", ""]
    names = []
    for idx, (points, score) in enumerate(rows):
        names.append(f"last{idx}")
        coords = ", ".join(f"({x}, {y})" for x, y in points)
        lines.extend([f"def last{idx} : List ZPoint × ℕ :=", f"  ([{coords}], {score})", ""])
    lines.extend(["def lastRows : List (List ZPoint × ℕ) :=", "  [" + ", ".join(names) + "]",
                  "", "end Triangles16.Cert", ""])
    return "\n".join(lines).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="重建 Triangles16/LastData.lean")
    args = parser.parse_args()
    rows = read_rows()
    validate(rows)
    raw = json.loads((ROOT / "data" / "kurz16.json").read_text(encoding="utf-8"))
    sample = tuple(map(tuple, raw["points"]))
    verify(sample, expected_points=16, expected_count=97)
    fault_tests(rows, sample)
    audit(rows, sample)
    content = render(rows)
    if args.write:
        OUTPUT.write_bytes(content)
    if not OUTPUT.is_file() or OUTPUT.read_bytes() != content:
        parser.error("LastData.lean 缺失或与重建结果不同，使用 --write 更新")
    print("7 项故障测试通过，LastData.lean 逐字节一致")


if __name__ == "__main__":
    main()
