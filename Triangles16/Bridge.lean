import Triangles16.Regular
import Triangles16.Deletion
import Triangles16.Six

/-! 十二点到十点的两个连续删除步骤。这里只用实平面几何，不用论文中的任何上界。 -/
namespace Triangles16
open Finset

/-- 当每点度数为 10，某一对点至少有三个共同的三角形。 -/
theorem high_pair_twelve {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hn : P.card = 12) (hd : ∀ v ∈ P, degree F v = 10) :
    ∃ v ∈ P, ∃ w ∈ P, v ≠ w ∧ 3 ≤ codegree F v w := by
  by_contra bad
  apply no_regular_twelve hf hn hd
  intro v w ne
  by_contra! e
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (F.filter fun T => v ∈ T ∧ w ∈ T).card from
    Nat.lt_trans (by decide : 0 < 2) e)
  obtain ⟨hT,hv,hw⟩ := mem_filter.mp hT
  exact bad ⟨v,((hf T).mp hT).1 hv,w,((hf T).mp hT).1 hw,ne,e⟩

/-- 对任意至少有 40 个三角形的十二点集，可连续两次选择最低度点，
留下至少 30 和 23 个三角形。若第一步只留 30 个，则第二次删点的度至少为 3。 -/
theorem twelve_to_ten {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hn : P.card = 12) (ht : 40 ≤ F.card) :
    ∃ v ∈ P, (∀ u ∈ P, degree F v ≤ degree F u) ∧ 30 ≤ (dropPoint F v).card ∧
    ∃ w ∈ P.erase v, (∀ u ∈ P.erase v, degree (dropPoint F v) w ≤ degree (dropPoint F v) u) ∧
      23 ≤ (dropPoint (dropPoint F v) w).card ∧
      (3 ≤ degree (dropPoint F v) w ∨ 31 ≤ (dropPoint F v).card) := by
  obtain ⟨a,ha,hm,_⟩ := exists_drop hf (by omega)
  by_cases easy : 31 ≤ (dropPoint F a).card
  · have n11 : (P.erase a).card = 11 := by rw [card_erase_of_mem ha, hn]
    obtain ⟨w,hw,hmin,h⟩ := exists_drop (drop_complete hf a) (by omega)
    rw [n11] at h
    exact ⟨a,ha,hm,by omega,w,hw,hmin,by omega,Or.inr easy⟩
  have tight (v) (hv : v ∈ P) : (dropPoint F v).card ≤ 30 := by
    have := hm v hv
    have := drop_card F v
    have := drop_card F a
    omega
  obtain ⟨total,regular⟩ := regular_of_tight hf hn ht tight
  obtain ⟨v,hv,b,hb,ne,high⟩ := high_pair_twelve hf hn regular
  have n11 : (P.erase v).card = 11 := by rw [card_erase_of_mem hv, hn]
  have h30 : (dropPoint F v).card = 30 := by
    have := drop_card F v
    rw [regular v hv, total] at this
    omega
  obtain ⟨w,hw,hmin,_⟩ := exists_drop (drop_complete hf v) (by omega)
  have hw' := mem_erase.mp hw
  have six := codegree_le_six (fun T hT => ((hf T).mp hT).2) hw'.1.symm
  have lo := drop_degree F v w
  rw [regular w hw'.2] at lo
  have hi := drop_degree F v b
  rw [regular b hb] at hi
  have := hmin b (mem_erase.mpr ⟨ne.symm,hb⟩)
  have := drop_card (dropPoint F v) w
  exact ⟨v,hv,fun u hu => by rw [regular v hv, regular u hu],h30.ge,
    w,hw,hmin,by omega, Or.inl (by omega)⟩

#print axioms twelve_to_ten

end Triangles16
