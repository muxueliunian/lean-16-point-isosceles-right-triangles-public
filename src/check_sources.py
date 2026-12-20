"""只比较实际坐标。检验双锚先合并七点框架后再补点，能否复原主路线。"""
from bisect import bisect_left
from itertools import combinations, groupby, permutations

from check_frames import diff, distinct, mul, positions, shared, unique
from check_paths import check, rows
from classify9 import normalized
from grid_proof import grid, seeds
from oracle.triangles import verify
from small_cert import six, twice


def frames(n, cutoff):
    shapes = []
    raw = 0
    for _, p in rows(n, cutoff):
        for a, b in permutations(p, 2):
            for m, k in combinations(six((0, 0), (1, 0)), 2):
                raw += 1
                q = (mul(diff((0, 0), m), diff(b, a)), mul(diff((2, 0), m), diff(b, a)))
                q += tuple(mul(diff(z, a), diff(k, m)) for z in p)
                if distinct(q):
                    shapes.append(normalized(q))
    result = unique(shapes)
    print(n, "点核框架", raw, "互异点", len(shapes), "相似类", len(result))
    return result


def difference(xs, ys):
    def absent(p):
        i = bisect_left(ys, p)
        return i == len(ys) or p != ys[i]
    return [p for p in xs if absent(p)]


def grow(parents, gate):
    result = []
    for p in parents:
        q = grid(p)
        old = twice(q)
        score = len(verify(q))
        for z, group in groupby(positions(q)):
            s = score + len(list(group))
            if z not in old and s >= gate:
                child = (z,) + old
                verify(child, expected_count=s)
                result.append(normalized(child))
    return len(result), unique(result)


def main():
    ordinary = [normalized(((0, 0), (0, 1), (1, 0)))]
    for n, expected in enumerate((10, 68, 719, 18160, 14313), 4):
        if n == 8:
            seven = ordinary
        count, ordinary = grow(ordinary, 12 if n == 8 else 0)
        check(count == expected and ordinary == sorted(p for _, p in rows(n, 12 if n == 8 else 0)),
              ("普通分支变化", n, count))
        print(n, "普通分支", len(ordinary), "达标补点", count, flush=True)
    x = difference(frames(5, 5), seven)
    count, extra = grow(x, 12)
    y = difference(frames(6, 10), ordinary)
    check((len(x), count, len(y)) == (9, 22, 14), "双锚额外分支变化")
    common = unique(normalized(q) for q in shared() if distinct(q))
    new = unique(ordinary + extra + y + common)
    original = [p for p, _ in seeds()]
    check(new == original, "先合并双锚框架和原主路线的八点坐标不同")
    print("新增七点框架", len(x), "达标补点", count, "新增六核八点框架", len(y),
          "共同锚点", len(common), "八点合并", len(new))


if __name__ == "__main__":
    main()
