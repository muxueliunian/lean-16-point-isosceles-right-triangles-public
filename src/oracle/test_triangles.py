"""整数见证回归、双算法对照和故障注入。"""

from itertools import combinations, product
import json
from pathlib import Path
import unittest
from unittest.mock import patch

if __package__:
    from . import triangles
else:
    import triangles


SAMPLE = Path(__file__).resolve().parents[2] / "data" / "kurz16.json"


class TriangleTests(unittest.TestCase):
    def setUp(self):
        self.points = json.loads(SAMPLE.read_text(encoding="utf-8"))["points"]

    def test_kurz16(self):
        n, triples = triangles.load_sample(SAMPLE)
        self.assertEqual((n, len(triples)), (16, 97))
        # 直接按附录 A 的上下顺序复核点阵，计数相同也不允许换成其他构型。
        diagram = ["..x.x..", ".x.x.x.", "x.xxx.x", ".x.x.x.", "..x.x..", "...x..."]
        rows = [[x, y] for y, row in enumerate(reversed(diagram))
                for x, mark in enumerate(row) if mark == "x"]
        self.assertEqual(self.points, rows)

    def test_extremal_single_point_moves(self):
        # 只检查给定格窗内改动一个点的邻居。满分时直接比较旋转后的坐标。
        sample = list(map(tuple, self.points))
        winners = []
        tried = 0
        for i in range(len(sample)):
            for z in product(range(-1, 8), range(-1, 7)):
                if z in sample:
                    continue
                moved = sample[:i] + [z] + sample[i+1:]
                score = len(triangles.verify(moved))
                tried += 1
                self.assertLessEqual(score, 97)
                if score == 97:
                    for turns in range(4):
                        if sorted(moved) == sorted(sample):
                            winners.append((i, z, turns))
                            break
                        moved = [(6-y, x) for x, y in moved]
                    else:
                        self.fail(f"满分构型未能旋转回样本，替换下标 {i}，新点 {z}")
        self.assertEqual(tried, 896)
        self.assertEqual(winners, [(0, (3, 6), 2), (6, (3, 6), 3), (10, (3, 6), 1)])

    def test_small_point_sets(self):
        for n in range(5):
            self.assertEqual(triangles.verify([(i, 0) for i in range(n)]), [])
        self.assertEqual(triangles.verify([(0, 0), (3, 0), (0, 4)]), [])
        self.assertEqual(triangles.verify([(-1, 0), (1, 0), (0, 4)]), [])
        self.assertEqual(triangles.verify([(0, 0), (2, 1), (-1, 2)]), [(0, 1, 2)])
        self.assertEqual(
            triangles.verify([(0, 0), (1, 0), (1, 1), (0, 1)]),
            list(combinations(range(4), 3)),
        )

    def test_all_subsets_of_three_by_three_grid(self):
        grid = list(product(range(3), repeat=2))
        for n in range(10):
            for subset in combinations(grid, n):
                triangles.verify(subset)
        triangles.verify(grid, expected_count=28)

    def test_large_integer_similarity_and_relabeling(self):
        scale = 10**100
        moved = [(scale * (2 * x + y) + 1, scale * (x - 2 * y) - 1)
                 for x, y in self.points]
        self.assertEqual(triangles.verify(moved), triangles.verify(self.points))
        triangles.verify(moved[::-1], expected_count=97)

    def test_reject_invalid_points(self):
        for invalid in ([[0, 0], (0, 0)], [[1, True]], [[3.0, 1]], [["2", 0]],
                        [[0, 1, 2]], [[1]], [None], None):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                triangles.verify(invalid)

    def test_reject_corrupted_witness(self):
        with self.assertRaisesRegex(ValueError, "预期点数"):
            triangles.verify(self.points[:-1], expected_points=16)
        with self.assertRaisesRegex(ValueError, "预期三角形数"):
            triangles.verify(self.points, expected_count=98)
        self.points[0] = [3, -1]
        with self.assertRaisesRegex(ValueError, "预期三角形数"):
            triangles.verify(self.points, expected_points=16, expected_count=97)

    def test_reject_algorithm_faults(self):
        pts = [(0, 0), (1, 0), (0, 1), (9, 9)]
        self.assertEqual(triangles.verify(pts), [(0, 1, 2)])
        for faulty in ([], [(0, 1, 3)], [(0, 1, 2), (0, 1, 2)]):
            with self.subTest(faulty=faulty), patch.object(
                triangles, "by_rotation", return_value=faulty
            ):
                with self.assertRaisesRegex(ValueError, "两种算法"):
                    triangles.verify(pts)

    def test_json_contract(self):
        with patch.object(Path, "read_text", return_value="[[0,0],[2,0],[0,2]]"):
            self.assertEqual(triangles.load_sample(SAMPLE), (3, [(0, 1, 2)]))
        for bad in ('{"points":[]}', '{"points":[],"expected_count":null,"expected_points":0}',
                    '{"points":[],"expected_count":false,"expected_points":0}'):
            with patch.object(Path, "read_text", return_value=bad):
                with self.assertRaises(ValueError):
                    triangles.load_sample(SAMPLE)


if __name__ == "__main__":
    unittest.main()
