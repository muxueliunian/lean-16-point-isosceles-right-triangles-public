import Triangles16.Catalogue

/-! 对整数点对，整体放大两倍后枚举补点。计算端不需要除法或实数比较。 -/
namespace Triangles16.Cert
open Witness

def twice (p : ZPoint) : ZPoint := (2 * p.1, 2 * p.2)

private def leftLeg (a b : ZPoint) : ZPoint :=
  twice (a.1 - (b.2 - a.2), a.2 + (b.1 - a.1))

private def rightLeg (a b : ZPoint) : ZPoint :=
  twice (a.1 + (b.2 - a.2), a.2 - (b.1 - a.1))

private def center (a b : ZPoint) : ZPoint :=
  (a.1 + b.1 - (b.2 - a.2), a.2 + b.2 + (b.1 - a.1))

/-- 与实平面六个候选位置同序。即使两端点相同也保留六项。 -/
def six (a b : ZPoint) : List ZPoint :=
  [leftLeg a b, rightLeg a b, leftLeg b a, rightLeg b a, center a b, center b a]

theorem six_nodup {a b : ZPoint} (h : a ≠ b) : (six a b).Nodup := by
  simp only [six, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    or_false, not_or, and_true]
  repeat' apply And.intro
  all_goals
    intro eq
    apply h
    simp only [leftLeg, rightLeg, center, twice, Prod.mk.injEq] at eq <;>
      apply Prod.ext <;> omega

private theorem embed_pair (p : ZPoint) : embed p = ((p.1 : ℝ), (p.2 : ℝ)) := rfl

private theorem embed_left (a b : ZPoint) :
    embed (leftLeg a b) = quarter (embed (twice a)) (embed (twice b)) := by
  apply Prod.ext <;> simp [embed_pair, leftLeg, twice, quarter] <;> ring

private theorem embed_right (a b : ZPoint) :
    embed (rightLeg a b) = clockwise (embed (twice a)) (embed (twice b)) := by
  apply Prod.ext <;> simp [embed_pair, rightLeg, twice, clockwise] <;> ring

private theorem embed_center (a b : ZPoint) :
    embed (center a b) = rotationCenter (embed (twice a)) (embed (twice b)) := by
  apply Prod.ext <;> simp [embed_pair, center, twice, rotationCenter] <;> ring

theorem map_six (a b : ZPoint) :
    (six a b).toFinset.map embed = sixThirds (embed (twice a)) (embed (twice b)) := by
  simp [six, sixThirds, embed_left, embed_right, embed_center]

theorem mem_six (a b z : ZPoint) :
    z ∈ six a b ↔ embed z ∈ sixThirds (embed (twice a)) (embed (twice b)) := by
  rw [← map_six]
  simp

theorem cover_six (a b : ZPoint) (p : Point)
    (hp : p ∈ sixThirds (embed (twice a)) (embed (twice b))) :
    ∃ z ∈ six a b, embed z = p := by
  rw [← map_six] at hp
  obtain ⟨z, hz, eq⟩ := Finset.mem_map.mp hp
  exact ⟨z, List.mem_toFinset.mp hz, eq⟩

/-- 坐标均乘二，平方距离乘四。 -/
noncomputable def scale2 : SimMap where
  emb := ⟨fun p => (2 * p.1, 2 * p.2), by
    intro p q eq
    obtain ⟨hx, hy⟩ := Prod.mk.inj eq
    apply Prod.ext <;> linarith⟩
  scale := 4
  pos := by norm_num
  dist a b := by
    change squaredDist (2 * a.1, 2 * a.2) (2 * b.1, 2 * b.2) = 4 * squaredDist a b
    unfold squaredDist
    ring

theorem scale2_embed (p : ZPoint) : scale2.emb (embed p) = embed (twice p) := by
  change (2 * (embed p).1, 2 * (embed p).2) = _
  simp [embed_pair, twice]

end Triangles16.Cert
