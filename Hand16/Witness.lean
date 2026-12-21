import Hand16.Lattice

/-! Section 1. Direct calculation from the defining integer set. -/
namespace Triangles16.Hand
open Finset

def interval : Finset ℤ := {-3,-2,-1,0,1,2,3}
def diamond : Shape :=
  (interval ×ˢ interval).filter fun z =>
    |z.1| + |z.2| ∈ ({0,1,3} : Finset ℤ) ∧ z ≠ (0,3)

noncomputable def W : Cloud := plane diamond

theorem W_formula (p : Point) : p ∈ W ↔
    ∃ x y : ℤ, p = ((x : ℝ),(y : ℝ)) ∧
      |x| + |y| ∈ ({0,1,3} : Finset ℤ) ∧ (x,y) ≠ (0,3) := by
  have bound (x : ℤ) (h : |x| ≤ 3) : x ∈ interval := by
    have := abs_le.mp h
    simp only [interval,mem_insert,mem_singleton]
    omega
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_map.mp h
    exact ⟨x,y,rfl,(mem_filter.mp m).2⟩
  · rintro ⟨x,y,rfl,h⟩
    have size : |x| + |y| ≤ 3 := by
      have := h.1
      simp only [mem_insert,mem_singleton] at this
      omega
    have := abs_nonneg x
    have := abs_nonneg y
    exact emb_mem.mpr (show (x,y) ∈ diamond from mem_filter.mpr
      ⟨mk_mem_product (bound x (by omega)) (bound y (by omega)),h⟩)

theorem W_card : W.card = 16 := by
  rw [W,plane_card]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem W_score : score W = 97 := by
  rw [W,inside_real]
  decide +kernel

theorem lower : 97 ∈ attainableCounts :=
  ⟨W,faces W,W_card,fun _ => mem_faces,(score_eq W).symm.trans W_score⟩

/-- A similarity onto the set specified in the paper. -/
def Unique : Prop := ∀ P : Cloud, P.card = 16 → score P = 97 → Fits P diamond

#print axioms W_formula
#print axioms W_score
#print axioms lower
end Triangles16.Hand
