"""合并 512 行的 Lean 网格分块，核对定义、引用和整层覆盖范围。"""
import argparse
import re

from check_paths import check
from grid_proof import ROOT

SIZES = {8: 2734, 9: 6473, 10: 11733, 11: 18542, 12: 8360}


def check_block(text, n, start, count):
    wanted = list(range(start, start + count))
    header, table = text.split("def checked :", 1)
    defined = re.findall(rf"^def r{n}_(\d+) : Checked {15-n} :=", header, re.MULTILINE)
    used = re.findall(rf"\br{n}_(\d+)\b", table)
    check(list(map(int, defined)) == wanted, ("父行定义有缺漏、重复或错序", n, start))
    check(list(map(int, used)) == wanted, ("分块引用有缺漏、重复或错序", n, start))


def length_proof(blocks, size):
    if size <= 10000:
        return [f"theorem size : checked.length = {size} := by",
                "  simp only [checked, List.length_append]",
                "  decide +kernel", ""]
    # 逐块验长度。合并时只使用加法，不再展开所有行。
    lines = ["private theorem join_size {α : Type} {L R : List α} {i j : ℕ}",
             "    (a : L.length = i) (b : R.length = j) : (L ++ R).length = i+j := by",
             "  rw [List.length_append,a,b]", ""]
    for i, name in enumerate(blocks):
        count = min(512, size - i*512)
        lines += [f"private theorem size{i} : {name}.length = {count} := by decide +kernel"]
    eq = f"size{len(blocks)-1}"
    for i in reversed(range(len(blocks)-1)):
        eq = f"(join_size size{i} {eq})"
    return lines + ["", f"theorem size : checked.length = {size} := by",
                    f"  have total := {eq}", "  exact total", ""]


def render(n):
    size = SIZES[n]
    imports = []
    blocks = []
    for start in range(0, size, 512):
        count = min(size-start, 512)
        mod = f"Layer{n}_{start}_{count}"
        path = ROOT / "Triangles16" / (mod + ".lean")
        check_block(path.read_text(encoding="utf-8"), n, start, count)
        imports.append(f"import Triangles16.{mod}")
        blocks.append(f"Block{start}_{count}.checked")
    expr = " ++\n  ".join(blocks)
    if size > 10000:
        # 与 join_size 的括号次序完全相同，避免归约巨大的列表来判断结合方式。
        expr = " ++ (\n  ".join(blocks) + ")" * (len(blocks) - 1)
    out = [*imports, "", "-- 由 src/join_layer.py 生成，按原行号拼接已验收的分块。",
           f"namespace Triangles16.Cert.Layer{n}", "open Grid Witness", "",
           f"def checked : List (Checked {15-n}) :=", "  " + expr, "",
           *length_proof(blocks, size),
           f"theorem verified {{P : List ZPoint}} (m : P ∈ table checked) : Safe {15-n} P :=",
           "  table_safe m", "", "#print axioms size", "#print axioms verified",
           f"end Triangles16.Cert.Layer{n}", ""]
    return "\n".join(out).encode("utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=SIZES)
    parser.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    content = render(args.n)
    path = ROOT / ("Triangles16" if args.compare else "build") / f"Layer{args.n}.lean"
    if not args.compare and not path.exists():
        path.write_bytes(content)
    check(path.read_bytes() == content, ("合并模块不符", path))
    print(path, "父行定义及引用连续", SIZES[args.n])
