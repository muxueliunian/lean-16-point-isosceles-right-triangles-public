"""重放 Lean 整数定位公式，逐字段比对新起点的九点扩展和已有层表。"""
from itertools import combinations, groupby, permutations

from check_paths import check, rows
from classify9 import normalized
from filter_layers import GATES
from oracle.triangles import verify
from small_cert import six, twice


def unique(values):
    return [p for p, _ in groupby(sorted(values))]


def positions(p):
    return sorted(z for a, b in combinations(p, 2) for z in six(a, b))


def pool(p):
    return unique(list(twice(p)) + positions(p))


def diff(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[1] * b[0] + a[0] * b[1]


def distinct(p):
    return all(i != j for i, j in combinations(p, 2))


def double():
    for n, goal in ((5, 5), (6, 10)):
        for _, core in rows(n, goal):
            for a, b in permutations(core, 2):
                for m, k in combinations(six((0, 0), (1, 0)), 2):
                    base = tuple(mul(diff(z, a), diff(k, m)) for z in core)
                    u, v = (mul(diff(z, m), diff(b, a)) for z in ((0, 0), (2, 0)))
                    q = (u, v) + base
                    if not distinct(q):
                        continue
                    if n == 6:
                        yield q
                    else:
                        old = twice(q)
                        for z in positions(q):
                            if z not in old:
                                yield (z,) + old


def shared():
    zero = (0, 0)
    two = pool(pool([zero, (1, 0)]))
    three = pool(two)
    check((len(two), len(three)) == (51, 473), "单位点对坐标表异常")
    for _, core in rows(5, 8):
        for a in twice(core):
            for b in pool(core):
                if a == b:
                    continue
                u = mul((8, 0), diff(b, a))
                corners = [(v, w) for v, w in combinations(six(zero, u), 2)
                           if len(verify((v, w, twice([u])[0], zero))) == 4]
                check(len(corners) == 3, "正方形补点数异常")
                for m in three if b in twice(core) else twice(two):
                    if m == zero:
                        continue
                    inside = tuple(mul(diff(z, a), m) for z in twice(core))
                    for v, w in corners:
                        yield (v, w) + twice((u,) + inside)


def select(shapes):
    raw = 0
    kept = []
    for p in shapes:
        raw += 1
        if distinct(p) and len(verify(p)) >= 12:
            kept.append(normalized(p))
    selected = unique(kept)
    print(f"原始 {raw} 行，经门槛 {len(kept)} 行，去重 {len(selected)} 类", flush=True)
    return raw, selected


def grow(parents, goal):
    found = []
    for p in parents:
        score = len(verify(p))
        old = twice(p)
        for z, copies in groupby(positions(p)):
            if z in old:
                continue
            hits = sum(1 for _ in copies)
            if score + hits >= goal:
                child = old + (z,)
                verify(child, expected_count=score + hits)
                found.append(normalized(child))
    return unique(found)


def main():
    print("双锚", flush=True)
    count_a, a = select(double())
    check((count_a, len(a)) == (89478, 1662), "双锚分支生成数变化")
    print("共同锚点", flush=True)
    count, b = select(shared())
    check((count, len(b)) == (40320, 708), "共同锚点分支生成数变化")
    ordinary = [p for s, p in rows(8, GATES[0])]
    seeds = unique(ordinary + a + b)
    check(len(seeds) == 3416, "八点合并类数变化")
    print("八点合并", len(seeds), flush=True)
    for n in (9, 10):
        seeds = grow(seeds, GATES[n-8])
        expected = [p for s, p in rows(n, GATES[n-8])]
        print(n, len(seeds), "目标", len(expected), flush=True)
        check(seeds == expected, ("层表有不同坐标", n))


if __name__ == "__main__":
    main()
