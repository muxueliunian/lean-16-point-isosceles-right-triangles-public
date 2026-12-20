import Triangles16.Six
import Triangles16.Orbit

/-! 从三角形中补回删去的顶点，并验证六种补点都给出非退化的等腰直角三角形。 -/
namespace Triangles16
open Finset

noncomputable section

/-- 正度顶点所在的任一三角形，删点后都还留有两个互异的旧点。 -/
theorem recover_vertex {P : Finset Point} {F : Family} {v : Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (hd : 0 < degree F v) :
    ∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c := by
  unfold degree at hd
  obtain ⟨T, hT⟩ := card_pos.mp hd
  obtain ⟨ht, hv⟩ := mem_filter.mp hT
  obtain ⟨sub, tri⟩ := (hf T).mp ht
  have two : 1 < (T.erase v).card := by
    rw [card_erase_of_mem hv, tri.1]
    decide
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp two
  obtain ⟨hbv, hbT⟩ := mem_erase.mp hb
  obtain ⟨hcv, hcT⟩ := mem_erase.mp hc
  obtain ⟨z, hz, eq⟩ := pair_completion tri hbT hcT hbc
  rw [eq] at hv
  have vz : v = z := (mem_insert.mp hv).resolve_right (by simp [hbv.symm, hcv.symm])
  exact ⟨b, mem_erase.mpr ⟨hbv, sub hbT⟩, c, mem_erase.mpr ⟨hcv, sub hcT⟩,
    hbc, vz.symm ▸ hz⟩

private theorem rotated_leg {v w : Point} (hne : v ≠ w) :
    IsRightIsosceles {quarter v w, v, w} := by
  rw [insert_comm (quarter v w) v, pair_comm (quarter v w) w]
  exact quarter_triangle hne

private theorem clockwise_leg {v w : Point} (hne : v ≠ w) :
    IsRightIsosceles {clockwise v w, v, w} := by
  have inv : quarter v (clockwise v w) = w := by
    apply Prod.ext <;> simp only [quarter, clockwise] <;> ring
  have ne : v ≠ clockwise v w := by
    intro eq
    rw [← eq] at inv
    exact hne (by simpa [quarter] using inv)
  have tri := quarter_triangle ne
  rw [inv, insert_comm] at tri
  exact tri

private theorem center_triangle {v w : Point} (hne : v ≠ w) :
    IsRightIsosceles {rotationCenter v w, v, w} := by
  have inv : quarter (rotationCenter v w) v = w := by
    apply Prod.ext <;> simp only [quarter, rotationCenter] <;> ring
  have ne : rotationCenter v w ≠ v := by
    intro eq
    rw [eq] at inv
    exact hne (by simpa [quarter] using inv)
  have tri := quarter_triangle ne
  rw [inv] at tri
  exact tri

/-- 从一对互异的点补出的任何候选都能组成合格三角形。 -/
theorem completion_triangle {v w z : Point} (hne : v ≠ w) (hz : z ∈ sixThirds v w) :
    IsRightIsosceles {z, v, w} := by
  simp only [sixThirds, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rotated_leg hne
  · exact clockwise_leg hne
  · rw [pair_comm v w]
    exact rotated_leg hne.symm
  · rw [pair_comm v w]
    exact clockwise_leg hne.symm
  · exact center_triangle hne
  · rw [pair_comm v w]
    exact center_triangle hne.symm

end
end Triangles16
