"""扫描共同锚点框架的所有达标最低度加点，换删另一个最低度点。"""
from itertools import combinations, groupby

from check_frames import distinct, positions, shared, unique
from check_paths import check
from classify9 import normalized
from exceptions import by_lengths, by_rotation, closure
from small_cert import twice


def common(p):
    triples = by_lengths(p)
    if len(triples) != 12:
        return
    for b in combinations(range(8), 5):
        if sum(all(i in b for i in t) for t in triples) != 8:
            continue
        outside = tuple(i for i in range(8) if i not in b)
        for a in b:
            square = (a,) + outside
            if sum(all(i in square for i in t) for t in triples) == 4:
                yield outside


def main():
    shapes = unique(normalized(q) for q in shared() if distinct(q) and len(by_lengths(q)) == 12)
    high = minimum = swapped = ordinary = 0
    nine = []
    for p in shapes:
        blocks = list(common(p))
        check(len(blocks) == 1, ("共同锚点分解异常", p))
        old = twice(p)
        for y, group in groupby(positions(p)):
            d = len(list(group))
            if y in old or d < 5:
                continue
            high += 1
            q = old + (y,)
            ts = by_lengths(q)
            check(ts == by_rotation(q) and len(ts) == 12 + d, ("九点计数不符", q))
            degrees = [sum(i in t for t in ts) for i in range(9)]
            if min(degrees) != d:
                continue
            minimum += 1
            nine.append(normalized(q))
            ties = [i for i in blocks[0] if degrees[i] == d]
            check(ties, ("没有并列最低度的外点", q))
            for z in ties:
                r = q[:z] + q[z+1:]
                faces = by_lengths(r)
                check(len(faces) == 12 and not list(common(r)), ("换删后仍为共同锚点", r))
                swapped += 1
                ordinary += any(len(closure(t, faces)) == 8 for t in faces)
    check((len(shapes), high, minimum, len(unique(nine)), swapped, ordinary) ==
          (682, 34, 2, 1, 4, 4), "换删样本变化")
    print("共同锚点 12 分", len(shapes), "达标加点", high, "最低度", minimum,
          "九点相似类", len(unique(nine)), "换删", swapped, "可逐点生成", ordinary)


if __name__ == "__main__":
    main()
