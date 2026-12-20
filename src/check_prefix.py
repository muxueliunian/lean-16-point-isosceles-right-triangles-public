"""对给定八点表逐个检查可生成的六点与七点子集。"""
from itertools import combinations
from exceptions import by_lengths, by_rotation, closure
from check_paths import check, rows
from small_cert import six


def scan(p):
    ts = by_lengths(p)
    check(ts == by_rotation(p), "两种计数不同")
    full = tuple(range(8))
    best = dense = shut = 0
    for i in full:
        left = [t for t in ts if i not in t]
        if any(len(closure(t, left)) == 7 for t in left):
            best = max(best, len(left))
    for i, j in combinations(full, 2):
        # 当两个点都是核外点，没有任何三角形只用其中一个，六点核才闭。
        sub = [t for t in ts if i not in t and j not in t]
        if not any(len(closure(t, sub)) == 6 for t in sub):
            continue
        check(len(sub) >= 4, "六点生成分数太低")
        x = sum(i in t and j not in t for t in ts)
        y = sum(j in t and i not in t for t in ts)
        k = sum(i in t and j in t for t in ts)
        if x+y == 0:
            shut += 1
            check(k <= 2 and len(sub) >= 10, ("闭六核违反双生界", p))
            if 17 <= len(ts)+2*k+1:
                check(k == 2, ("可扩张的闭六核缺少两个补点", p))
        if x+y and len(sub)+max(x, y) <= 6:
            dense += 1
            check(k >= 4, ("两种补法均不足 7 分，未见高共度", p))
    return best, dense, shut


def shared_pair():
    # 稠密六点引理只需四补点的下界为 6，同时检查从任一补点删去后的情形。
    third = six((0, 0), (1, 0))
    for n, minimum in ((3, 4), (4, 8), (5, 14), (6, 20)):
        scores = []
        for group in combinations(third, n):
            p = ((0, 0), (2, 0)) + group
            ts = by_lengths(p)
            check(ts == by_rotation(p), ("补点三角形计数不一致", p))
            other = [t for t in ts if not (0 in t and 1 in t)]
            check(other, ("双生界未触发", p))
            if n == 4:
                for i in range(2, 6):
                    check(any(i not in t for t in other), ("移去补点后没有第二个三角形", p, i))
            scores.append(len(ts))
        check(min(scores) == minimum, ("公共补点最低分变化", n))
        print("补点数", n, "子集", len(scores), "最低分", min(scores))


def main():
    shared_pair()
    table = list(rows(8,12))
    results = [scan(p) for s,p in table]
    best, dense, shut = zip(*results)
    print("总数", len(best), "最优前缀最低分", min(best), "仅 7 分", best.count(7),
          "触发换核的六点子集", sum(dense), "闭六核", sum(shut))
    check((len(best), min(best), best.count(7), sum(dense), sum(shut)) ==
          (2718, 7, 13, 0, 176), "前缀分数分布变化")
    # 门槛提高到 8 时，会排除本身可逐点生成的 12 分构型。
    p = ((0, 0), (1, -1), (2, 0), (3, -3), (3, -1), (3, 0), (3, 3), (6, 0))
    check((12, p) in table and scan(p) == (7, 0, 0), "七点门槛的反例变化")


if __name__ == "__main__":
    main()
