"""小模型反例扫描。所有几何运算用整数，在 4×4 网格及文献见证上检查候选步骤。"""
from itertools import combinations, product
from pathlib import Path
import json

from oracle.triangles import verify


def check(condition, context):
    if not condition:
        raise AssertionError(context)


def sub_bound(k):
    return 1 if k == 3 else k * (k - 1) // 3


def color(p):
    return (p[0] + p[1]) % 2


def scan(points):
    n = len(points)
    small = 0
    deletions = 0
    masks = []
    for triple in verify(points):
        vertices = [points[i] for i in triple]
        # Identify the unique apex by perpendicularity and equal lengths.
        apex = []
        for a in vertices:
            b, c = [v for v in vertices if v != a]
            dx, dy = b[0] - a[0], b[1] - a[1]
            ex, ey = c[0] - a[0], c[1] - a[1]
            if dx*ex + dy*ey == 0 and dx*dx + dy*dy == ex*ex + ey*ey:
                apex.append(a)
        check(len(apex) == 1, vertices)
        a = apex[0]
        b, c = [v for v in vertices if v != a]
        check(color(b) == color(c), vertices)
        check((color(b) != color(a)) == (b[0] % 2 != c[0] % 2), vertices)
        ab = (b[0] - a[0], b[1] - a[1])
        ac = (c[0] - a[0], c[1] - a[1])
        check(ac in [(-ab[1], ab[0]), (ab[1], -ab[0])], vertices)
        masks.append((sum(1 << i for i in triple), triple, points.index(a)))
    # Each subset is tested independently, including empty and non-reduced sets.
    for mask in range(1 << n):
        ids = [i for i in range(n) if mask >> i & 1]
        if len(ids) < 3:
            continue
        active = [(t, a) for bits, t, a in masks if bits & mask == bits]
        deg = [0]*n
        common = [[0]*n for _ in points]
        for t, a in active:
            for i in t:
                deg[i] += 1
            for i, j in combinations(t, 2):
                common[i][j] += 1
                common[j][i] += 1
        low = min(deg[i] for i in ids)
        for i in ids:
            if deg[i] != low:
                continue
            check((len(active)-low)*len(ids) >= len(active)*(len(ids)-3), mask)
            if any(deg[j] == common[i][j] for j in ids if j != i):
                check(low <= 2, (mask, i))
            deletions += 1
        if max(max(row) for row in common) > 2:
            continue
        small += 1
        check(len(active) <= sub_bound(len(ids)), mask)
        for c in [0, 1]:
            A = [i for i in ids if color(points[i]) == c]
            B = [i for i in ids if color(points[i]) != c]
            am = [i for i in A if points[i][0] % 2]
            an = [i for i in A if not points[i][0] % 2]
            internal = [t for t, _ in active if all(i in A for i in t)]
            mixed = [(t, a) for t, a in active if any(i in A for i in t) and any(i in B for i in t)]
            p = sum(any(i in am for i in t) and any(i in an for i in t) for t in internal)
            y = sum(a in B for t, a in mixed)
            x = len(mixed)-y
            check(sum(deg[i] for i in A) == 3*len(internal) + x + 2*y, mask)
            check(len(internal) <= p + sub_bound(len(am)) + sub_bound(len(an)), mask)
            check(y + 2*p <= 2*len(am)*len(an), mask)
            for i in A:
                check(3*sum(a == i for t, a in mixed) <= 2*len(B), (mask, i))
            if y != 2*len(am)*len(an):
                continue
            for U, V in [(am, an), (an, am)]:
                for i in U:
                    used = []
                    for j in V:
                        ends = [a for t, a in mixed if a in B and i in t and j in t]
                        check(len(ends) == 2, mask)
                        for k in [0, 1]:
                            check(sum(points[a][k] for a in ends) == points[i][k]+points[j][k], mask)
                        used.extend(ends)
                    check(all(a != b for a, b in combinations(used, 2)), mask)
                if V and 2*len(V) == len(B):
                    check(len(U) <= 1, mask)
    return small, deletions


def arithmetic():
    solutions = []
    for r in range(1, 7):
        s = 12-r
        for i, t, u in product(range(r//2+1), range(sub_bound(r)+1), range(sub_bound(s)+1)):
            if r == s and t > u:
                continue
            m = 40-t-u
            y = 10*r - 3*t - m
            x = m-y
            if not (0 <= x <= r*(2*s//3) and 0 <= y):
                continue
            for p in range(t+1):
                if (t <= p+sub_bound(i)+sub_bound(r-i) and y+2*p <= 2*i*(r-i)):
                    solutions.append((r, i, t, u, x, y, p))
    check(solutions == [(6, 2, 4, 4, 16, 16, 0), (6, 3, 2, 2, 18, 18, 0)], solutions)
    return solutions


if __name__ == "__main__":
    witness = Path(__file__).resolve().parents[1] / "data" / "kurz16.json"
    print("r i t u x y p:", arithmetic(), flush=True)
    for name, pts in [("grid", list(product(range(4), repeat=2))),
                      ("Kurz", list(map(tuple, json.loads(witness.read_text(encoding="utf-8"))["points"])))]:
        small, deletions = scan(pts)
        print(name, "subsets=65536, codegree<=2 (size>=3)=", small,
              "min-degree deletions=", deletions, flush=True)
