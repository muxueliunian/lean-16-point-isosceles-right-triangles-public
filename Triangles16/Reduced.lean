import Triangles16.Deletion

/-! 用相邻点数的上界和相同三角形集合的度数界，排除删除最低度点后产生孤点。 -/

namespace Triangles16

open Finset

/-- 每一点至少参与一个三角形。 -/
def Reduced (P : Finset Point) (F : Family) : Prop :=
  ∀ v ∈ P, 0 < degree F v

/-- 任意 n 点集所确定的全部等腰直角三角形至多有 m 个。 -/
def Upper (n m : ℕ) : Prop :=
  ∀ (P : Finset Point) (F : Family),
    (∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) → P.card = n → F.card ≤ m

theorem reduced_of_upper {P : Finset Point} {F : Family} {m : ℕ}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hu : Upper (P.card - 1) m) (h : m < F.card) : Reduced P F := by
  intro v hv
  have bound := hu _ _ (drop_complete hf v) (card_erase_of_mem hv)
  have eq := drop_card F v
  omega

/-- 删除最低度点 v 后若 w 孤立，原来含 w 的三角形都含 v。
最低度条件把这一包含关系加强为相等。 -/
private theorem same_triangles {F : Family} {v w : Point}
    (hmin : degree F v ≤ degree F w) (hiso : ¬ 0 < degree (dropPoint F v) w) :
    ∀ T ∈ F, v ∈ T ↔ w ∈ T := by
  have sub : (F.filter fun T => w ∈ T) ⊆ (F.filter fun T => v ∈ T) := by
    intro T hT
    obtain ⟨ht, hw⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨ht, ?_⟩
    by_contra hv
    exact hiso (card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hv⟩, hw⟩⟩)
  have eq := eq_of_subset_of_card_le sub hmin
  intro T ht
  have e := Finset.ext_iff.mp eq T
  simpa only [mem_filter, ht, true_and] using e.symm

theorem reduced_drop {P : Finset Point} {F : Family} {v : Point} {m : ℕ}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (hv : v ∈ P)
    (hd : ∀ w ∈ P, degree F v ≤ degree F w)
    (tw : ∀ w ∈ P, v ≠ w → (∀ T ∈ F, v ∈ T ↔ w ∈ T) → degree F v ≤ 2)
    (h : 3 ≤ degree F v ∨ (Upper (P.card - 2) m ∧ m + 2 < F.card)) :
    Reduced (P.erase v) (dropPoint F v) := by
  intro w hw
  by_contra hiso
  obtain ⟨hne, hwP⟩ := mem_erase.mp hw
  have low := tw w hwP hne.symm (same_triangles (hd w hwP) hiso)
  rcases h with high | ⟨hu, hcount⟩
  · omega
  · have hu' : Upper ((P.erase v).card - 1) m := by
      rw [card_erase_of_mem hv, Nat.sub_sub]
      exact hu
    have eq := drop_card F v
    have gt : m < (dropPoint F v).card := by omega
    exact hiso (reduced_of_upper (drop_complete hf v) hu' gt w hw)

#print axioms reduced_of_upper
#print axioms reduced_drop

end Triangles16
