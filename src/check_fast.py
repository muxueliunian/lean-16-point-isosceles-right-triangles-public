"""从实际 Lean 分块读取坐标与边，独立核对已验收的父行区间及错误输入。

第一个参数为点数，第二个参数为从零开始的行数。默认读取 Triangles16/ 下的
完整分块，--staged 改为读取 build/ 中的候选。目标层必须已全部生成。
"""
import argparse
import re
from itertools import combinations, groupby

from check_paths import check
from classify9 import COEFFS, twice_third
from exceptions import by_lengths
from filter_layers import GATES, LIMITS
from join_layer import ROOT, SIZES as BLOCK_SIZES
from small_cert import maps_to, twice


SIZES = {**BLOCK_SIZES, 13: 4075, 14: 1085, 15: 138}


def files(n, end):
    if n == 13:
        yield "Layer13A.lean", 2048
        yield "Layer13B.lean", 4075
    elif n == 14:
        yield "Layer14.lean", 1085
    else:
        for start in range(0, end, 512):
            take = min(512, SIZES[n]-start)
            yield f"Layer{n}_{start}_{take}.lean", start + take


def final_rows(directory):
    source = (directory / "LastData.lean").read_text(encoding="utf-8")
    pattern = r"^def last(\d+) : List ZPoint × ℕ :=\n  \(\[([^\]]+)\], (\d+)\)$"
    rows = []
    for i, coord, score in re.findall(pattern, source, re.M):
        check(int(i) == len(rows), ("十五点定义缺行或错序", i))
        pts = tuple((int(x), int(y)) for x, y in re.findall(r"\((-?\d+), (-?\d+)\)", coord))
        check(len(pts) == 15 and all(a < b for a, b in combinations(pts, 2)), ("十五点坐标错误", i))
        check(GATES[7] <= int(score) == len(by_lengths(pts)) <= LIMITS[7], ("十五点分数错误", i))
        rows.append((pts, int(score)))
    names = re.findall(r"last(\d+)", source.split("def lastRows :")[-1])
    check(len(rows) == SIZES[15] and list(map(int, names)) == list(range(len(rows))), "十五点表错序")
    return rows


def records(n, end, directory=ROOT / "Triangles16"):
    row = re.compile(
        rf"^def r{n}_(\d+) : Checked {15-n} :=\n  (?:accept|fastAccept) {14-n} "
        r"\[([^\]]+)\]\n    \[(.*?)\] \(by decide \+kernel\)$", re.M | re.S)
    index = 0
    for name, expected in files(n, end):
        path = directory / name
        for match in row.finditer(path.read_text(encoding="utf-8")):
            j, pts, links = match.groups()
            p = tuple((int(x), int(y)) for x, y in re.findall(r"\((\d+),(\d+)\)", pts))
            check(int(j) == index and len(p) == n, ("行号或坐标数错误", path, j))
            check(all(0 <= a <= 8 for z in p for a in z), ("坐标超出网格", n, j))
            check(all(p[a] < p[b] for a, b in combinations(range(n), 2)), ("顺序或重复点", n, j))
            yield p, links
            index += 1
        check(index == expected, ("分块行数错误", path))
    check(index == end, ("结束位置不符", n, end))


def fast(p, z, q, tr):
    if tr != (1, 0, 0, 0, False, 2):
        return maps_to((z,) + twice(p), q, tr)
    i = 0
    while i < min(len(p), len(q)) and p[i] == q[i]:
        i += 1
    return i < len(q) and z == (2*q[i][0], 2*q[i][1]) and p[i:] == q[i+1:]


def audit(n, end, directory=ROOT / "Triangles16", child_dir=None):
    check(0 < end <= SIZES[n] and (end == SIZES[n] or (n <= 12 and end % 512 == 0)),
          "请指定完整分块的行数")
    child_dir = child_dir or directory
    if n == 14:
        children = [q for q, _ in final_rows(child_dir)]
        dest = r"leaf (\d+), "
    else:
        children = [q for q, _ in records(n+1, SIZES[n+1], child_dir)]
        dest = rf"Layer{n+1}\.r{n+1}_(\d+), "
    edge = re.compile(r"⟨\((-?\d+),(-?\d+)\), " + dest +
                      r"⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(true|false),(\d+)⟩⟩")
    seen = [False] * len(children)
    total = direct = 0
    for j, (p, links) in enumerate(records(n, end, directory)):
        old = twice(p)
        score = len(by_lengths(p))
        check(GATES[n-8] <= score <= LIMITS[n-8], ("父行分数越界", n, j, score))
        need = max(1, GATES[n-7] - score)
        places = sorted(twice_third(a, b, c) for a, b in combinations(p, 2) for c in COEFFS)
        expected = [z for z, g in groupby(places) if z not in old and len(list(g)) >= need]
        actual = []
        for item in links.split(",\n     ") if links else []:
            found = edge.fullmatch(item)
            check(found is not None, ("后继格式错误", n, j, item))
            x, y, target, a, b, c, d, mirror, den = found.groups()
            z = (int(x), int(y))
            check(int(target) < len(children), ("目标越界", n, j, target))
            q = children[int(target)]
            tr = (int(a), int(b), int(c), int(d), mirror == "true", int(den))
            check(maps_to((z,) + old, q, tr) and fast(p, z, q, tr), ("相似变换错误", n, j, z))
            wrong = tr[:2] + (tr[2]+1,) + tr[3:]
            check(not fast(p, z, q[:-1], tr), ("少一个目标点却通过", n, j))
            check(not fast(p, (z[0]+1, z[1]), q, tr), ("补点被改却通过", n, j))
            check(not fast(p, z, q, wrong), ("平移被改却通过", n, j))
            seen[int(target)] = True
            actual.append(z)
            direct += tr == (1, 0, 0, 0, False, 2)
        check(actual == expected, ("实际补点与按坐标独立重算不符", n, j))
        total += len(actual)
    if end == SIZES[n]:
        check(all(seen), ("未覆盖下一整层", n))
    print(n, "点", end, "行，实际补点", total, "纯缩放", direct, "一般变换", total-direct,
          "命中后继", sum(seen), "故障测试", 3*total, flush=True)
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=range(8, 15))
    parser.add_argument("end", type=int)
    parser.add_argument("--staged", action="store_true", help="核对 build 中的候选源码，不表示 Lean 已验收")
    args = parser.parse_args()
    check(not args.staged or args.n <= 10, "十一点起的整表从已收录的模块读取")
    print("候选分块" if args.staged else "已收录分块")
    audit(args.n, args.end, ROOT / ("build" if args.staged else "Triangles16"),
          ROOT / "Triangles16" if args.n == 10 else None)
