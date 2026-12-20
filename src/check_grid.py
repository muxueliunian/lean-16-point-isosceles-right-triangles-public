"""对照六个补点公式，重算各层卷积、每个必要后继及其遗漏测试。"""
from bisect import bisect_left
from itertools import combinations, groupby

from block_proof import load
from check_paths import check
from classify9 import normalized
from filter_layers import GATES
from grid_proof import grid, idx, seeds, short_seeds
from small_cert import six, twice


def convolution(p):
    def column(offset, a, b):
        return sum(1 << (11*(offset + a*x + b*y)) for x, y in p)

    return (column(768, -96, 100)*column(32, 98, -2)
            + column(16, 100, 96)*column(784, -98, 2)
            + column(400, -48, 50)*column(400, 50, 48))


def verify_layer(n, parents, children):
    reached = [False]*len(children)
    links = wide = maximum = 0
    unit = (2048**2401-1)//2047
    for shape, score in parents:
        q = grid(shape, None)
        old = twice(q)
        places = sorted(z for a, b in combinations(q, 2) for z in six(a, b))
        need = max(1, GATES[n-7]-score)
        hits = [(z, len(list(g))) for z, g in groupby(places) if z not in old]
        keep = [(z, d) for z, d in hits if d >= need]
        if max(max(z) for z in q) > 8:
            wide += 1
            check(n == 8 and not keep, ("快速网格以外发现达标后继", q))
        else:
            h = convolution(q)
            full = places + list(old)*3
            check(h == sum(1 << (11*idx(z)) for z in full), ("卷积不符", q))
            check(sum(((h >> (11*idx(z))) % 2048)-3 for z in old) == 3*score,
                  ("分数不符", q))
            live = (h + (1024-need)*unit) & (1024*unit)
            mask = sum(1024 << (11*idx(z)) for z in list(old) + [z for z, _ in keep])
            check(live | mask == mask, ("掩码错误", q))
            for z, _ in keep:
                bad = mask - (1024 << (11*idx(z)))
                check(live | bad != bad, ("漏点未被识别", q, z))
        for z, d in keep:
            child = normalized((z,) + old), score+d
            j = bisect_left(children, child)
            check(j < len(children) and children[j] == child, ("缺失后继", n, q, z))
            reached[j] = True
        links += len(keep)
        maximum = max(maximum, len(keep))
    check(all(reached), ("下一层有行未被覆盖", n))
    print(n, "父行", len(parents), "网格外", wide, "补点", links, "最大分支数", maximum,
          "命中下一层", sum(reached), flush=True)
    return links


def main():
    short = short_seeds()
    check(verify_layer(8, short, load(9)) == 26644, "换删路线补点总数变化")
    parents = seeds()
    from check_sources import difference
    check(not difference(short, parents), "换删路线出现原表外八点代表")
    removed = difference(parents, short)
    check(len(removed) == 682 and all(s == 12 for _, s in removed), "换删移除的分支变化")
    for n, expected in enumerate((26678, 57811, 100507, 64674, 30610, 9047, 1239), 8):
        children = load(n+1)
        check(verify_layer(n, parents, children) == expected, ("补点总数变化", n))
        parents = children


if __name__ == "__main__":
    main()
