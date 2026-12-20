"""核对有条件的八点起步路线，不假定它已经包含所有实平面种子。"""

from bisect import bisect_left
from itertools import combinations, groupby

from check_paths import ROOT, check, extensions, rows
from classify9 import normalized
from oracle.triangles import verify
from small_cert import six, twice

GATES = (12, 17, 23, 30, 40, 51, 64, 79, 97)
LIMITS = (20, 28, 35, 43, 52, 64, 74, 85, 97)


def degrees(triples, n):
    degree = [0] * n
    for i, j, k in triples:
        degree[i] += 1
        degree[j] += 1
        degree[k] += 1
    return degree


def contains(layer, shape):
    j = bisect_left(layer, shape)
    return j < len(layer) and layer[j] == shape


def can_grow(total, deg, goal):
    a, b = sorted(deg)[:2]
    return total + a + b + 1 >= goal


def children(points, score, goal):
    old = twice(points)
    candidates = sorted(z for a, b in combinations(points, 2) for z in six(a, b))
    for z, run in groupby(candidates):
        d = len(list(run))
        if z in old or score + d < goal:
            continue
        child = old + (z,)
        ts = verify(child, expected_count=score + d)
        ds = degrees(ts, len(child))
        check(ds[-1] == d, "补点重数与新增三角形不符")
        if d == min(ds):
            yield normalized(child)


def exceptional_parents():
    # 全九点表反向删除，发现四个不在八点逐点扩展表中的形状。
    eight = sorted(p for _, p in rows(8, 12))
    extra = []
    for score, p in rows(9, 17):
        ts = verify(p, expected_count=score)
        ds = degrees(ts, 9)
        for i, v in enumerate(ds):
            if v != min(ds):
                continue
            q = normalized(p[:i] + p[i+1:])
            if contains(eight, q) or q in extra:
                continue
            if min(degrees(verify(q), 8)) > 0:
                extra.append(q)
    check(len(extra) == 4, ("八点补充行", len(extra)))
    maxima = []
    for q in extra:
        paths = list(children(q, len(verify(q)), 17))
        check(paths and all(not list(children(u, len(verify(u)), 23)) for u in paths),
              ("补充行有连续两次最低度扩展", q))
        maxima.append(max(s for u in paths for s, _ in extensions(u)))
    check(sorted(maxima) == [22, 22, 22, 25], ("补充行无约束加点最高分", maxima))
    print("反向发现 4 个表外八点类，允许第二步任意加点时最高分依次为", sorted(maxima),
          "，要求两步都补回最低度点则无一通过")
    return [(len(verify(p)), p) for p in extra]


def seed8():
    nine = sorted(p for _, p in rows(9, 17))
    extra = exceptional_parents()
    ten = sorted(p for _, p in rows(10, 23))
    viable = []
    for score, p in rows(9, 17):
        child = next(children(p, score, 23), None)
        if child is not None:
            check(contains(ten, child), ("十点缺行", child))
            viable.append(p)
    viable.sort()
    selected = []
    total = potential = links = first = 0
    for s, p in list(rows(8, 12)) + extra:
        ts = verify(p, expected_count=s)
        ds = degrees(ts, 8)
        check(min(ds) > 0, ("意外孤点", p))
        total += 1
        can = can_grow(s, ds, 17)
        potential += can
        # 即使未通过数值条件，也单独枚举所有新点，以测试必要性。
        outgoing = list(children(p, s, 17))
        if outgoing:
            check(can and all(contains(nine, q) for q in outgoing), ("错误排除或九点缺行", p))
            first += 1
            links += len(outgoing)
            if any(contains(viable, q) for q in outgoing):
                selected.append((s, p))
    print(f"8 点原表加补充行 {total} 类，度数条件 {potential} 类，可补一步 {first} 类，"
          f"第一步转移 {links} 条，可连补两步 {len(selected)} 类")
    return selected


def test_loose_bound():
    # 两个图形仅共享原点。度数必要条件不能代替存在性。
    for a in (11, 12, 13):
        p = ((0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (a, 0), (0, a), (a, a))
        ts = verify(p, expected_count=12)
        check(can_grow(12, degrees(ts, 8), 17), "必要条件样本异常")
        check(not list(children(p, 12, 17)), "不能过关的八点例通过了")
        check(max(s for s, _ in extensions(p)) == 16, "独立核对失败")


def test_backwards(seeds):
    # 回查十点主表的所有最低度双删，直接查找八点坐标。
    count = 0
    recovered = []
    for s, p in rows(10, 23):
        ts = verify(p, expected_count=s)
        ds = degrees(ts, 10)
        for i, di in enumerate(ds):
            if di != min(ds):
                continue
            u = [t for t in ts if i not in t]
            d = degrees(u, 10)
            d[i] = len(ts) + 1
            for j, dj in enumerate(d):
                if dj != min(d):
                    continue
                q = normalized(tuple(x for k, x in enumerate(p) if k not in (i, j)))
                check(contains(seeds, q), ("八点层缺失", p, i, j))
                count += 1
                recovered.append(q)
    check([p for p, _ in groupby(sorted(recovered))] == seeds, "双删与正向连续补点所得八点类不一致")
    check(count == 18923, ("双删路径条数", count))
    print(f"十点表 {count} 条最低度双删路径均回到八点候选中")


def test_order(seeds):
    # 八点以下的每层保持门槛和无孤点。记录多少种可行的删点规则。
    gates = (0, 0, 0, 1, 2, 3, 5, 8, 12)

    def path(p, minimum, universal):
        ts = verify(p)
        n = len(p)
        if len(ts) < gates[n]:
            return False
        if n == 3:
            return True
        ds = degrees(ts, n)
        if min(ds) == 0:
            return False
        results = (path(p[:i] + p[i+1:], minimum, universal)
                   for i, d in enumerate(ds) if not minimum or d == min(ds))
        return all(results) if universal else any(results)

    bad = [sum(not path(p, low, every) for p in seeds)
           for low, every in ((True, True), (True, False), (False, False))]
    check(bad == [15, 11, 0], ("最低度删除边界", bad))
    print("八点以下，任意最低度路径、存在最低度路径、存在任意路径，失败类数分别为", bad)


def filter_layers():
    first = seed8()
    old = sorted(p for _, p in first)
    test_backwards(old)
    test_order(old)
    catalogue = [(8, s, p) for s, p in first]
    for n in range(9, 17):
        selected = []
        total = eligible = 0
        for s, p in rows(n, GATES[n-8]):
            total += 1
            ts = verify(p, expected_points=n, expected_count=s)
            ds = degrees(ts, n)
            check(0 < min(ds), ("意外孤点", n, p))
            if n < 16 and s <= LIMITS[n-8] and not can_grow(s, ds, GATES[n-7]):
                continue
            eligible += 1
            parents = (normalized(p[:i] + p[i+1:]) for i, value in enumerate(ds) if value == min(ds))
            if any(contains(old, q) for q in parents):
                check(s <= LIMITS[n-8], ("超限构型", n, s, p))
                selected.append(p)
                catalogue.append((n, s, p))
        print(f"{n} 点原表 {total} 类，保留条件 {eligible} 类，有上层来源 {len(selected)} 类")
        old = sorted(selected)
    check(len(old) == 1 and catalogue[-1][1] == 97, "十六点终层异常")
    sizes = [sum(1 for _ in group) for _, group in groupby(catalogue, key=lambda row: row[0])]
    check(sizes == [232, 3670, 8396, 8076, 5710, 2944, 961, 128, 1], ("类数变化", sizes))
    data = "".join(" ".join(map(str, [n, s, *(v for xy in p for v in xy)])) + "\n"
                   for n, s, p in catalogue).encode("ascii")
    target = ROOT / "build" / "filtered.txt"
    target.write_bytes(data)
    check(target.read_bytes() == data, "写回不一致")
    print(f"build/filtered.txt 共 {len(catalogue)} 行")


if __name__ == "__main__":
    test_loose_bound()
    filter_layers()
