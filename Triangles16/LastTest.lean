import Triangles16.Certificate

/-! 补点计数同时给出父点集的总分上界和每个新点的增量上界。 -/
namespace Triangles16.Cert
open Witness

/-- 与已验算下界的点集逐点一致。 -/
def winner : List ZPoint :=
  [(3, 0), (2, 1), (4, 1), (1, 2), (3, 2), (5, 2), (0, 3), (2, 3),
   (3, 3), (4, 3), (6, 3), (1, 4), (3, 4), (5, 4), (2, 5), (4, 5)]

theorem winner_eq : winner.toFinset = sample := by decide +kernel

/-- 只要某一变换通过全部坐标检查，就能把等号构型送到固定见证。 -/
def winningMaps : List Transform :=
  [⟨1, 0, 0, 6, false, 2⟩, ⟨-1, 0, 12, 6, false, 2⟩,
   ⟨-5, 1, 260, 104, false, 52⟩, ⟨-1, -5, 208, 260, false, 52⟩]

def finalPlace (old : List ZPoint) (s : ℕ) (z : ZPoint) (d : ℕ) : Bool :=
  decide (s + d < 97) || old.contains z ||
    (decide (s + d = 97) && winningMaps.any (fun t => t.check (z :: old) winner))

def lastOK (r : List ZPoint × ℕ) : Bool :=
  let old := r.1.map twice
  let tree := Bag.build (places r.1)
  decide (old.Nodup ∧ r.1.length = 15 ∧ r.2 < 97) &&
    ((old.map tree.get).sum == 3 * r.2) &&
    tree.all (finalPlace old r.2)

end Triangles16.Cert
