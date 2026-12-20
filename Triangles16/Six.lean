import Triangles16.Incidence
import Triangles16.Rotation

/-! 固定两个顶点，分别枚举直角在第一个点、第二个点和第三个点的情形。 -/
namespace Triangles16
open Finset

noncomputable section

/-- 围绕 a 顺时针旋转 90 度。 -/
def clockwise (a b : Point) : Point :=
  (a.1 + (b.2 - a.2), a.2 - (b.1 - a.1))

/-- 将 b 逆时针旋转 90 度送到 c 的中心。 -/
def rotationCenter (b c : Point) : Point :=
  ((b.1 + c.1 - (c.2 - b.2)) / 2, (b.2 + c.2 + (c.1 - b.1)) / 2)

/-- 已知 v 和 w 时，第三点的六个候选位置。 -/
def sixThirds (v w : Point) : Finset Point :=
  {quarter v w, clockwise v w, quarter w v, clockwise w v,
   rotationCenter v w, rotationCenter w v}

private theorem ordered_triangle {T : Finset Point} (ht : IsRightIsosceles T) :
    ∃ a b c, T = {a, b, c} ∧ quarter a b = c := by
  obtain ⟨_, a, b, c, eq, h⟩ := ht
  rcases apex_quarter (show Apex a b c from h) with hq | hq
  · exact ⟨a, b, c, eq, hq⟩
  · exact ⟨a, c, b, by rw [eq, pair_comm b c], hq⟩

/-- 含有不同顶点 v 和 w 的任意合格三元组均可从六个候选位置之一补出。 -/
theorem pair_completion {T : Finset Point} {v w : Point} (ht : IsRightIsosceles T)
    (hv : v ∈ T) (hw : w ∈ T) (hne : v ≠ w) :
    ∃ z ∈ sixThirds v w, T = {z, v, w} := by
  obtain ⟨a, b, c, rfl, hq⟩ := ordered_triangle ht
  have hx := congrArg Prod.fst hq
  have hy := congrArg Prod.snd hq
  simp only [quarter] at hx hy
  have ha : a = rotationCenter b c := by
    apply Prod.ext <;> simp only [rotationCenter] <;> linarith
  have hb : b = clockwise a c := by
    apply Prod.ext <;> simp only [clockwise] <;> linarith
  simp only [mem_insert, mem_singleton] at hv hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    try exact (hne rfl).elim
  · refine ⟨c, by simp [sixThirds, hq], ?_⟩
    ext
    simp [or_comm, or_left_comm]
  · refine ⟨b, by simp [sixThirds, hb], ?_⟩
    rw [insert_comm]
  · refine ⟨c, by simp [sixThirds, hq], ?_⟩
    ext
    simp [or_comm, or_left_comm]
  · exact ⟨a, by simp [sixThirds, ha], rfl⟩
  · refine ⟨b, by simp [sixThirds, hb], ?_⟩
    ext
    simp [or_comm, or_left_comm]
  · exact ⟨a, by simp [sixThirds, ha], by rw [pair_comm]⟩

/-- 无须额外假设点集约化或三角形族包含所有合格三元组。 -/
theorem codegree_le_six {F : Family} (hf : ∀ T ∈ F, IsRightIsosceles T)
    {v w : Point} (hne : v ≠ w) : codegree F v w ≤ 6 := by
  let triples := (sixThirds v w).image (fun z => ({z, v, w} : Finset Point))
  have sub : F.filter (fun T => v ∈ T ∧ w ∈ T) ⊆ triples := by
    intro T hT
    obtain ⟨ht, hv, hw⟩ := mem_filter.mp hT
    obtain ⟨z, hz, eq⟩ := pair_completion (hf T ht) hv hw hne
    exact mem_image.mpr ⟨z, hz, eq.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans card_le_six)

end
end Triangles16
