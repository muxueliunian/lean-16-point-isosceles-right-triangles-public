"""生成局部证明或复用下一层的内核证明。索引从 0 开始，按完整字段比对。"""
import argparse
from bisect import bisect_left
from itertools import combinations, groupby

from block_proof import ROOT, load
from check_paths import check
from classify9 import normalized
from filter_layers import GATES
from oracle.triangles import verify
from small_cert import find_map, six, twice


def divmod_g(a, b):
    x, y = a
    u, v = b
    norm = u*u + v*v
    t = (x*u + y*v + norm//2)//norm
    w = (y*u - x*v + norm//2)//norm
    return (t, w), (x-u*t+v*w, y-u*w-v*t)


def grid(p, limit=8):
    """除以高斯整数公因子，平移到第一象限。逐项复查相似性。"""
    g = (0, 0)
    for a in p:
        while a != (0, 0):
            g, a = a, divmod_g(g, a)[1]
    q = [divmod_g(z, g)[0] for z in p]
    u = min(x for x, y in q)
    v = min(y for x, y in q)
    result = tuple(sorted((x-u, y-v) for x, y in q))
    check(limit is None or all(0 <= a <= limit for z in result for a in z), ("超出快速检查区域", p))
    check(normalized(result) == p, ("相似变换错误", p))
    return result


def seeds():
    from check_frames import double, shared, select, unique
    from check_paths import rows

    _, a = select(double())
    _, b = select(shared())
    base = unique([p for _, p in rows(8, 12)] + a + b)
    check(len(base) == 3416, "八点类数变化")
    return [(p, len(verify(p))) for p in base]


def short_seeds():
    """换删归约的八点入口。与普通表合并时按完整坐标排序，不保留共同锚点专属行。"""
    from check_frames import unique
    from check_paths import rows
    from check_sources import difference, frames, grow

    ordinary = [p for _, p in rows(8, 12)]
    extra = difference(frames(5, 5), [p for _, p in rows(7, 0)])
    hits, new = grow(extra, 12)
    six_core = frames(6, 10)
    merged = unique(ordinary + new + six_core)
    check((len(ordinary), len(extra), hits, len(new), len(merged)) == (2718, 9, 22, 16, 2734),
          "换删归约入口变化")
    check(not difference(six_core, unique(ordinary + new)), "六核含未覆盖的八点代表")
    result = [(p, len(verify(p))) for p in merged]
    check(all(s >= 12 and grid(p) for p, s in result), "换删入口的八点分数或网格越界")
    return result


def idx(z):
    return 800 + z[0] + 49*z[1]


def edges(p, score, layer, gate=None):
    n = len(p)
    old = twice(p)
    verify(p, expected_count=score)
    places = sorted(z for a, b in combinations(p, 2) for z in six(a, b))
    check(all(-16 <= v <= 32 for z in places for v in z), ("越界", p))
    full = places + list(old)*3
    h = sum(1 << (11*idx(z)) for z in full)
    check(sum(((h >> (11*idx(z))) % 2048)-3 for z in old) == 3*score, ("重数错误", p))
    need = max(1, (GATES[n-7] if gate is None else gate)-score)
    k = (2048**2401-1)//2047
    live = (h + (1024-need)*k) & (1024*k)
    links = []
    for z, group in groupby(places):
        hits = len(list(group))
        if z in old or hits < need:
            continue
        q = normalized((z,) + old)
        j = bisect_left(layer, (q, score+hits))
        check(j < len(layer) and layer[j] == (q, score+hits), ("缺少后继", p, z))
        dest = q if n == 14 else grid(q)
        verify(dest, expected_count=score+hits)
        links.append((z, j, find_map((z,) + old, dest)))
    mask = sum(1024 << (11*idx(z)) for z in list(old) + [z for z, _, _ in links])
    check(live | mask == mask, ("掩码错误", p))
    for z, _, _ in links:
        bad = mask - (1024 << (11*idx(z)))
        check(live | bad != bad, ("未检测出后继缺失", p, z))
    return links


def point(z):
    return f"({z[0]},{z[1]})"


def render(n, start, count, separate=False, fault=False, reuse=False, full_seeds=False, fast=False):
    check(n >= 13 or reuse, "较早层请显式使用 --reuse 连接下一层已证结果")
    check(not reuse or (not separate and n < 14), "复用模式与单独验算或终层模式互斥")
    check(not full_seeds or n == 8, "完整种子表只用于八点")
    initial = seeds if full_seeds else short_seeds
    data = [initial() if i == 8 else load(i) for i in range(n, n+2 if reuse else 16)]
    check(0 <= start and 0 < count and start + count <= len(data[0]), "行范围无效")
    name = f"Grid{n}_{start}_{count}" + ("Split" if separate else "") + ("Fault" if fault else "")
    if reuse:
        name += "Reuse"
    complete = start == 0 and count == len(data[0]) and fault and (reuse or n == 14)
    if complete:
        name = f"Layer{n}"
    source = f"Layer{n+1}" if reuse else "GridStep"
    imports = [f"import Triangles16.{source}"]
    if full_seeds:
        imports.append("import Triangles16.Wide")
    if fast:
        imports.append("import Triangles16.GridFast")
    test, accept = ("fastTest", "fastAccept") if fast else ("test", "accept")
    out = [*imports, "", "-- 由 src/grid_proof.py 生成，索引从零开始。",
           f"namespace Triangles16.Cert.{name}", "open Grid Witness",
           "set_option maxRecDepth 12000", "set_option maxHeartbeats 6000000", ""]
    written = []
    link_counts = [0] * (15-n)
    damage = []

    def emit(level, j, suffix=""):
        m = n + level
        label = f"r{m}_{j}{suffix}"
        if level > 0 and label in written:
            return label
        shape, s = data[level][j]
        p = grid(shape, None if full_seeds else 8)
        if full_seeds and max(max(z) for z in p) > 8:
            from block_proof import successors
            check(not successors(s, p), ("表外八点构型有达标后继", j))
            pts = "[" + ",".join(map(point, p)) + "]"
            out.extend([f"def {label} : Checked 7 :=", f"  stopped {pts} (by decide +kernel)", ""])
            written.append(label)
            return label
        opts = edges(p, s, data[level+1])
        dests = []
        for z, target, tr in opts:
            if reuse:
                dest = f"Layer{m+1}.r{m+1}_{target}"
            elif m == 14:
                dest = f"leaf {target}"
            else:
                dest = emit(level+1, target, f"p{j}" if separate else "")
            a, b, c, d, mirror, den = tr
            t = f"⟨{a},{b},{c},{d},{str(mirror).lower()},{den}⟩"
            dests.append(f"⟨{point(z)}, {dest}, {t}⟩")
        pts = "[" + ",".join(map(point, p)) + "]"
        if fault and level == 0 and len(dests) >= 2 and not damage:
            damage.append(label)
            out.extend([f"example : {test} {14-m} {pts} [{','.join(dests[1:])}] = false := by",
                        "  decide +kernel", ""])
        out.extend([f"def {label} : Checked {15-m} :=",
                    f"  {accept} {14-m} {pts}", "    [" + ",\n     ".join(dests) + "] (by decide +kernel)", ""])
        written.append(label)
        link_counts[level] += len(dests)
        return label

    labels = [emit(0, j) for j in range(start, start+count)]
    check(not fault or damage, "故障测试需包含至少两个补点的父行")
    out.extend([f"def checked : List (Checked {15-n}) :=",
                "  [" + ",\n   ".join(",".join(labels[j:j+12]) for j in range(0, len(labels), 12)) + "]", "",
                *([f"theorem size : checked.length = {count} := by decide +kernel", ""] if complete else []),
                f"theorem verified {{P : List ZPoint}} (m : P ∈ table checked) : Safe {15-n} P :=",
                "  table_safe m", "#print axioms verified", f"end Triangles16.Cert.{name}", ""])
    print(name, "实际验算行数", len(written), "各层新验算补点数", link_counts, "故障测试", damage)
    return name, "\n".join(out).encode("utf-8")


def parts(name, raw):
    """两个模块分别处理不相交的父行，合并模块仍逐行引用两边的结果。"""
    check(name == "Layer13", "只为完整的 13 点层分两份")
    text = raw.decode("utf-8")
    decls, rest = text.split("def checked :", 1)
    header = decls[:decls.index("def r13_0 :")]
    cut = decls.index("def r13_2048 :")
    end = "end Triangles16.Cert.Layer13\n"
    yield "Layer13A", (decls[:cut] + end).encode("utf-8")
    yield "Layer13B", (header + decls[cut:] + end).encode("utf-8")
    imports = "import Triangles16.Layer13A\nimport Triangles16.Layer13B"
    header = header.replace("import Triangles16.Layer14", imports)
    yield name, (header + "def checked :" + rest).encode("utf-8")


def block(n, start, count, name, raw):
    """同层分块共享行名空间，便于下一层直接调用已证明的行。"""
    text = raw.decode("utf-8")
    header, footer = text.split("def checked :", 1)
    ns = f"Triangles16.Cert.Layer{n}"
    original = f"Triangles16.Cert.{name}"
    sub = f"Block{start}_{count}"
    header = header.replace("namespace " + original, "namespace " + ns)
    footer = footer.replace("end " + original, f"end {sub}\nend {ns}")
    out = header + f"namespace {sub}\n" + "def checked :" + footer
    yield f"Layer{n}_{start}_{count}", out.encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=range(8, 15))
    parser.add_argument("start", type=int)
    parser.add_argument("count", type=int)
    parser.add_argument("--separate", action="store_true", help="不同父行单独验证同一后继")
    parser.add_argument("--fault", action="store_true", help="额外验证漏掉一个达标补点时拒绝")
    parser.add_argument("--compare", action="store_true", help="与 Triangles16 下已收录的源文件逐字节比对")
    parser.add_argument("--reuse", action="store_true", help="直接引用已编译的下一层")
    parser.add_argument("--parts", action="store_true", help="拆分完整的 13 点层")
    parser.add_argument("--block", action="store_true", help="保留分块文件，行名与整层模式相同")
    parser.add_argument("--full-seeds", action="store_true", help="复查旧八点路线的 3416 行及网格外分支")
    parser.add_argument("--fast", action="store_true", help="复用父行的互异性证明，直接核对纯缩放插入")
    args = parser.parse_args()
    check(not args.fast or args.block, "快速模式仅用于分块")
    check(not (args.full_seeds and args.block), "八点主表分块仅使用换删后的 2734 行")
    check(not args.block or (args.reuse and not args.parts), "分块需复用下一层，不能重复拆分")
    name, raw = render(args.n, args.start, args.count, args.separate, args.fault, args.reuse,
                       args.full_seeds, args.fast)
    files = parts(name, raw) if args.parts else [(name, raw)]
    if args.block:
        files = block(args.n, args.start, args.count, name, raw)
    for module, content in files:
        folder = ROOT / ("Triangles16" if args.compare else "build")
        if args.parts and not args.compare:
            folder = folder / "parts"
            folder.mkdir(exist_ok=True)
        path = folder / (module + ".lean")
        if not args.compare and not path.exists():
            path.write_bytes(content)
        check(path.read_bytes() == content, ("文件和生成结果不一致", path))
        print(path)


if __name__ == "__main__":
    main()
