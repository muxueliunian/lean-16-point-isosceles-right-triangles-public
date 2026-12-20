"""从七分版 Lean 源码独立核查三至八点路径和双锚定位，按完整坐标比较。

默认读取 Triangles16，--staged 读取 build/short7 和 build 的候选文件。
两种模式均从 Triangles16/SmallData.lean 取小核。这里只检查有限数据。
"""
import argparse
import re
from itertools import combinations, permutations, groupby

from check_fast import records
from check_paths import ROOT, check
from exceptions import by_lengths

SIZES = (0, 0, 0, 1, 4, 24, 385, 1835, 2734)
CUTS = (0, 0, 0, 7, 12, 17, 23, 30, 40)
# 单位点对的六个补点放大两倍，次序须与 DoubleFrame.coeffs 相同。
COEFFS = ((0, 2), (0, -2), (2, -2), (2, 2), (1, 1), (1, -1))
TR = r"⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(true|false),(\d+)⟩"
REF = r"(fromEight Layer8\.)?r(\d+)_(\d+), " + TR + "⟩"
LINK = re.compile(r"⟨\((-?\d+),(-?\d+)\), " + REF)
ROW = re.compile(r"^def r(\d+)_(\d+) : Row Finish \[([\d, ]+)\] :=\n"
                 r"  accept (\d+) \[([^\]]+)\]\n    \[(.*?)\] \(by decide \+kernel\)$", re.M | re.S)


def points(text):
    check(re.fullmatch(r"\(-?\d+, *-?\d+\)(?:, *\(-?\d+, *-?\d+\))*", text), "坐标格式错误")
    return tuple((int(x), int(y)) for x, y in re.findall(r"\((-?\d+), *(-?\d+)\)", text))


def distinct(p):
    return all(a != b for a, b in combinations(p, 2))


def verify_map(source, target, params):
    a, b, c, d, mirror, den = params
    a, b, c, d, den = map(int, (a, b, c, d, den))
    check(den > 0 and a*a + b*b > 0 and distinct(source), "退化变换或源点重合")
    image = []
    for x, y in source:
        if mirror == "true":
            y = -y
        u, v = a*x - b*y + c, b*x + a*y + d
        check(u % den == v % den == 0, ("变换像非整数", source, params))
        image.append((u//den, v//den))
    check(tuple(sorted(image)) == target, ("坐标不符", source, target, params))


def destination(n, source, ref, table):
    prefix, layer, index, *params = ref
    j = int(index)
    check(int(layer) == n and bool(prefix) == (n == 8) and j < len(table), ("目标行错误", n, j))
    verify_map(source, table[j], params)
    return j


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def check_row(n, p, links, targets):
    old = tuple((2*x, 2*y) for x, y in p)
    need = max(1, CUTS[n-3] - len(by_lengths(p)))
    places = []
    for a, b in combinations(p, 2):
        for m in COEFFS:
            u, v = mul(m, sub(b, a))
            places.append((2*a[0]+u, 2*a[1]+v))
    expected = [z for z, g in groupby(sorted(places)) if z not in old and len(list(g)) >= need]
    check(len(links) == len(expected), ("达标补点数不符", n, p))
    result = []
    for z, item in zip(expected, links, strict=True):
        parsed = LINK.fullmatch(item)
        check(parsed and tuple(map(int, parsed.groups()[:2])) == z, ("达标位置不符", n, p, z))
        j = destination(n+1, (z,) + old, parsed.groups()[2:], targets)
        check(len(by_lengths(targets[j])) >= CUTS[n-3], ("目标分数不足", n+1, j))
        result.append(j)
    return result


def read_trail(folder):
    tables = [[None]*size for size in SIZES[:8]]
    edges = [[None]*size for size in SIZES[:8]]
    normal = (folder / "TrailNormal.lean").read_text(encoding="utf-8")
    parts = [normal]
    for n, size in ((6, 96), (7, 512)):
        imports = normal if n == 6 else (folder / "Trail7.lean").read_text(encoding="utf-8")
        for i in range(0, SIZES[n], size):
            name = f"Trail{n}_{i}_{min(size, SIZES[n]-i)}"
            check(f"import Triangles16.{name}" in imports.splitlines(), ("缺少分块导入", name))
            parts.append((folder / f"{name}.lean").read_text(encoding="utf-8"))
    for src in parts:
        matches = ROW.findall(src)
        check(len(matches) == src.count("def r"), "父行格式错误")
        for layer, j, cuts, gate, coords, links in matches:
            n, i = int(layer), int(j)
            check(3 <= n <= 7 and i < SIZES[n] and tables[n][i] is None, ("重复或错误行号", n, i))
            check(tuple(map(int, cuts.split(","))) == CUTS[n-3:] and int(gate) == CUTS[n-3],
                  ("门槛变化", n, i))
            p = points(coords)
            check(len(p) == n and distinct(p) and all(0 <= a <= 8 for z in p for a in z),
                  ("代表坐标错误", n, i))
            tables[n][i] = p
            edges[n][i] = links.split(",\n     ") if links else []
    check(all(all(table) for table in tables), "三至七点存在缺行")
    start = re.search(r"start r3_0 " + TR, normal)
    check(start and "[0,0,0,7,12] ++ gates" in normal, "起点或门槛不符")
    verify_map(((0, 0), (1, -1), (2, 0)), tables[3][0], start.groups())
    return tables, edges


def frames(p):
    for a, b in permutations(p, 2):
        for m, k in combinations(COEFFS, 2):
            outer = tuple(mul(sub(v, m), sub(b, a)) for v in ((0, 0), (2, 0)))
            yield outer + tuple(mul(sub(z, a), sub(k, m)) for z in p)


def frame_target(n, q, entry, targets):
    if not distinct(q):
        check(entry == "none", "退化框架被标为有效")
        return None
    item = re.fullmatch("some ⟨" + REF, entry)
    check(item is not None, "有效框架被忽略或变换格式错误")
    return destination(n, q, item.groups(), targets)


def reject(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise ValueError(("错误输入通过", func.__name__))


def check_double(folder, tables, seen):
    source = (ROOT / "Triangles16/SmallData.lean").read_text(encoding="utf-8")
    small = re.findall(r"^def small(\d+) : Row :=\n  ⟨\[([^\]]+)\], (\d+),", source, re.M)
    ids = [int(i) for i, _, _ in small]
    actual = re.findall(r"small(\d+)", source.split("def small : List Row :=")[-1])
    check(ids == list(range(32)) == list(map(int, actual)), "小表行序变化")
    core = []
    for i, coords, score in small:
        p = points(coords)
        check(distinct(p) and len(by_lengths(p)) == int(score), ("小核计数错误", i))
        if (len(p) == 5 and int(score) >= 5) or (len(p) == 6 and int(score) >= 10):
            core.append((int(i), p))
    src = (folder / "DoubleProof.lean").read_text(encoding="utf-8")
    blocks = re.findall(r"^private def doubleProofs(\d+) .*? :=\n  \[(.*?)\]\n\n", src, re.M | re.S)
    ids = [i for i, _ in core]
    indices = re.findall(r"small(\d+)\.pts", "".join(re.findall(r"rw \[show cores .*", src)))
    check(ids == [6, 7, 8, 9, 14, 15, 18, 20] == [int(i) for i, _ in blocks] ==
          list(map(int, indices)) == list(map(int, re.findall(r"· exact doubleCovered(\d+)", src))),
          "双锚核次序不符")
    accepted = skipped = 0
    for (i, p), (_, items) in zip(core, blocks, strict=True):
        n = len(p)+2
        cuts = "(12 :: gates)" if n == 7 else "gates"
        statement = (f"doubleCovered{i} : Covered {n} {cuts} (DoubleFrame.frames small{i}.pts) :=\n"
                     f"  covered_of_check (proofs := doubleProofs{i})")
        check(statement in src, ("双锚声明变化", i))
        for q, item in zip(frames(p), items.split(",\n   "), strict=True):
            j = frame_target(n, q, item, tables[n])
            if j is None:
                skipped += 1
            else:
                if not accepted:
                    reject(frame_target, n, q, "none", tables[n])
                seen[n][j] = True
                accepted += 1
    check((accepted, skipped) == (2226, 774), "双锚统计变化")
    print("双锚有效", accepted, "退化", skipped)


def audit(staged):
    grid = ROOT / ("build" if staged else "Triangles16")
    folder = grid / "short7" if staged else grid
    tables, edges = read_trail(folder)
    tables.append([q for q, _ in records(8, SIZES[8], grid)])
    seen = [[False]*n for n in SIZES]
    seen[3][0] = True
    for n in range(3, 8):
        for p, links in zip(tables[n], edges[n], strict=True):
            for j in check_row(n, p, links, tables[n+1]):
                seen[n+1][j] = True
        print(n, "点", SIZES[n], "行，转移", sum(map(len, edges[n])), "命中", sum(seen[n+1]))
    check((sum(seen[7]), sum(seen[8])) == (1826, 2734), "六至七点或七至八点覆盖范围变化")
    check_double(folder, tables, seen)
    check(all(all(layer) for layer in seen), "合并双锚后仍有未命中的行")
    p, links = tables[3][0], edges[3][0]
    reject(check_row, 3, p, links[1:], tables[4])
    reject(check_row, 3, p, links[::-1], tables[4])
    # 只在内存中损坏真实的起始边，检查错误行号对应的坐标和错误平移。
    x, y, _, _, index, *tr = LINK.fullmatch(links[0]).groups()
    src = ((int(x), int(y)),) + tuple((2*a, 2*b) for a, b in p)
    reject(verify_map, src, tables[4][(int(index)+1) % SIZES[4]], tr)
    tr[2] = int(tr[2])+1
    reject(verify_map, src, tables[4][int(index)], tr)
    print("三至七点", sum(SIZES[3:8]), "行，八点", len(tables[8]), "行，5 项故障测试通过")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="读取 build 中尚未收录的候选文件")
    audit(parser.parse_args().staged)
