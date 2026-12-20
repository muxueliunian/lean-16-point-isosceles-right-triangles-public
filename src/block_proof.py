"""生成给定父行的独立 Lean 核验文件。运行 python -B src/block_proof.py 13 2875。
索引从 0 开始，采用 build/target 顺序。只写本项目 build/ 目录，已有文件内容不同时停止。
"""

import argparse
from bisect import bisect_left
from itertools import combinations, groupby
from pathlib import Path

from check_paths import check, rows
from classify9 import normalized
from filter_layers import GATES
from oracle.triangles import verify
from small_cert import six, twice

ROOT = Path(__file__).resolve().parents[1]


def successors(score, p):
    old = twice(p)
    goal = GATES[len(p)-7]
    candidates = sorted(z for a, b in combinations(p, 2) for z in six(a, b))
    passing = []
    for z, group in groupby(candidates):
        if z in old:
            continue
        total = score + sum(1 for _ in group)
        if total >= goal:
            q = normalized((z,) + old)
            verify(q, expected_count=total)
            passing.append((q, total))
    return [row for row, _ in groupby(sorted(passing))]


def load(n):
    layer = [(p, s) for s, p in rows(n, GATES[n-8])]
    check(all(a[0] < b[0] for a, b in zip(layer, layer[1:])), ("order", n))
    return layer


def write_proof(n, start, count):
    layers = [load(k) for k in range(n, 16)]
    required = [[] for _ in layers]
    links = [[] for _ in layers]
    check(0 <= start and 1 <= count and start + count <= len(layers[0]), "指定范围不在表中")
    required[0] = list(range(start, start + count))
    for i, layer in enumerate(layers[:-1]):
        children = []
        for j in required[i]:
            p, score = layer[j]
            verify(p, expected_count=score)
            targets = []
            for q in successors(score, p):
                k = bisect_left(layers[i+1], q)
                check(k < len(layers[i+1]) and layers[i+1][k] == q, ("缺少后继", n+i,j,q))
                targets.append(k)
            links[i].append((j, targets))
            children.extend(targets)
        required[i+1] = [x for x, _ in groupby(sorted(children))]
    out = ["import Triangles16.RunBlocks", "", "open Triangles16 Triangles16.Cert",
           f"namespace Triangles16.Block{n}_{start}_{count}",
           "set_option maxHeartbeats 16000000", "set_option maxRecDepth 16000", ""]
    # 子行放在父行前面。每个父行在内核中重算全部位置和分数上界。
    for i in reversed(range(len(layers)-1)):
        k = n+i
        for j, targets in links[i]:
            p, _ = layers[i][j]
            label = f"r{k}_{j}"
            pts = ", ".join(f"({x},{y})" for x,y in p)
            out.append(f"def {label} : List Witness.ZPoint := [{pts}]")
            if k == 14:
                tab, proof = "finalTable", "terminal_run"
            else:
                names = [f"r{k+1}_{t}" for t in targets]
                tab = "[" + ",".join(names) + "]"
                proof = "(run_cover (C := []) (k := " + str(14-k) + ") (by simp))"
                for name in reversed(names):
                    proof = f"(run_append ok_{name} {proof})"
            out += [f"theorem ok_{label} : run {15-k} [{label}] = true :=",
                    f"  run_step (D := {tab}) (by decide +kernel) {proof}", ""]
    labels = [f"r{n}_{j}" for j in required[0]]
    proof = "ok_" + labels[-1]
    for name in reversed(labels[:-1]):
        proof = f"(run_append ok_{name} {proof})"
    out += ["theorem verified : run " + str(15-n) + " [" + ",".join(labels) + "] = true :=",
            "  " + proof, "#print axioms verified", f"end Triangles16.Block{n}_{start}_{count}", ""]
    path = ROOT / "build" / f"Block{n}_{start}_{count}.lean"
    raw = "\n".join(out).encode("utf-8")
    if path.exists():
        check(path.read_bytes() == raw, ("文件已存在且不同", path.name))
    else:
        path.write_bytes(raw)
        check(path.read_bytes() == raw, "生成文件回读不符")
    print("各层涉及的构型数", list(map(len,required)))
    print("待 Lean 内核检查", path)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, choices=range(9,15))
    ap.add_argument("start", type=int)
    ap.add_argument("--count", type=int, default=1)
    args = ap.parse_args()
    write_proof(args.n, args.start, args.count)
