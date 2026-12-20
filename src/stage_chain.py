"""从本项目的枚举结果重建三至十点的 Lean 候选数据，仅补齐 build 下的缺失文件。

先生成 build/target 和 build/catalogue.txt。复查已存在的候选和已收录的源码时
一律直接比较 UTF-8 字节。运行完可用 python -B src/check_chain.py --staged 复核。
"""
from check_paths import ROOT, check
from double_proof import render as double
from grid_proof import block, render as grid
from join_layer import SIZES, check_block
from trail_proof import render as trail

BUILD = ROOT / "build"
SOURCE = ROOT / "Triangles16"


def save(folder, name, data):
    filename = name + ".lean"
    official = SOURCE / filename
    if official.exists():
        check(official.read_bytes() == data, ("重建结果与已收录文件不符", official))
    candidate = folder / filename
    if not candidate.exists():
        with candidate.open("xb") as stream:
            stream.write(data)
    check(candidate.read_bytes() == data, ("重建结果与候选文件不符", candidate))


def main():
    for name in ("catalogue.txt", "target/11.txt"):
        check((BUILD / name).is_file(), ("缺少枚举结果，可先运行 check.ps1 -SearchOnly", name))
    for n in (10, 9, 8):
        for start in range(0, SIZES[n], 512):
            count = min(512, SIZES[n]-start)
            name, raw = grid(n, start, count, fault=True, reuse=True, fast=True)
            (module, data), = block(n, start, count, name, raw)
            check_block(data.decode("utf-8"), n, start, count)
            save(BUILD, module, data)
        print(n, "点重建完成", SIZES[n], flush=True)
    folder = BUILD / "short7"
    folder.mkdir(exist_ok=True)
    for module, lines in list(trail(dense=True)):
        save(folder, module, "\n".join(lines).encode("utf-8"))
    save(folder, "DoubleProof", double(dense=True))
    print("三至七点及双锚候选重建完成，未运行 Lean")


if __name__ == "__main__":
    main()
