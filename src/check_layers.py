"""固定参数回归检查。完备性另由 replay.cpp 对目标层逐类检查。"""
import json
from pathlib import Path
from exceptions import similar
from oracle.triangles import verify

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "build" / "target"
PAPER = ROOT / "build" / "paper"


def check_layers(directory, counts):
    for size, expected in enumerate(counts, 3):
        with (directory / f"{size}.txt").open(encoding="ascii") as fh:
            actual = sum(1 for row in fh)
        if actual != expected:
            raise ValueError(f"{directory.name} {size} 点类数为 {actual}，预期 {expected}")


def check_final(row, reference):
    score, *values = map(int, row.split())
    if score != 97 or len(values) != 32:
        raise ValueError("最终层记录格式或分数错误")
    points = list(zip(values[::2], values[1::2]))
    verify(points, expected_points=16, expected_count=score)
    if not similar(reference, points):
        raise ValueError("最终层与附录构型不相似")


if __name__ == "__main__":
    prefix = [1, 4, 24, 385, 9606, 335403, 6473, 11733]
    check_layers(PAPER, prefix + [9813, 4560, 1242, 171, 11, 0])
    check_layers(TARGET, prefix + [18542, 8360, 4075, 1085, 138, 1])
    for n in range(3, 11):
        if (PAPER / f"{n}.txt").read_bytes() != (TARGET / f"{n}.txt").read_bytes():
            raise ValueError(f"两个参数组的公共层 {n} 有差异")
    sample = json.loads((ROOT / "data" / "kurz16.json").read_text(encoding="utf-8"))
    check_final((TARGET / "16.txt").read_text(encoding="ascii"), sample["points"])
    print("两组类数符合记录，3 至 10 点层字节一致，最终唯一类与 97 见证相似。")
