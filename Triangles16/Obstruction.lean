import Triangles16.Filtered

/-! 八点以下反向删除遇到孤点时，限制剩余的分支。这里只分类分数和度数。 -/
namespace Triangles16
open Finset

/-- n 为当前点数，s 为当前三角形总数，d 为即将删除的点的度。 -/
def TwinCases (n s d : ℕ) : Prop :=
  (n = 6 ∧ ((d = 1 ∧ s = 5) ∨ (d = 2 ∧ 5 ≤ s ∧ s ≤ 6))) ∨
  (n = 7 ∧ ((d = 1 ∧ s = 9) ∨ (d = 2 ∧ 8 ≤ s ∧ s ≤ 10))) ∨
  (n = 8 ∧ d = 2 ∧ 12 ≤ s ∧ s ≤ 13)

/-- x 是上一步最低度删除的点，v 是本次要删的最低度点。若本次删除会产生孤点，
则 v 必与另一个点共用所有三角形，且只可能出现 TwinCases 列出的情形。 -/
theorem obstruction {Q : Finset Point} {x v : Point}
    (hx : x ∈ Q) (minX : ∀ w ∈ Q, degree (triangles Q) x ≤ degree (triangles Q) w)
    (hv : v ∈ Q.erase x)
    (minV : ∀ w ∈ Q.erase x, degree (triangles (Q.erase x)) v ≤ degree (triangles (Q.erase x)) w)
    (red : Reduced (Q.erase x) (triangles (Q.erase x)))
    (scores :
      (Q.card = 6 ∧ 5 ≤ (triangles Q).card ∧ 3 ≤ (triangles (Q.erase x)).card) ∨
      (Q.card = 7 ∧ 8 ≤ (triangles Q).card ∧ 5 ≤ (triangles (Q.erase x)).card) ∨
      (Q.card = 8 ∧ 12 ≤ (triangles Q).card ∧ 8 ≤ (triangles (Q.erase x)).card) ∨
      (Q.card = 9 ∧ 17 ≤ (triangles Q).card ∧ 12 ≤ (triangles (Q.erase x)).card))
    (fail : ¬ Reduced ((Q.erase x).erase v) (triangles ((Q.erase x).erase v))) :
    TwinCases (Q.erase x).card (triangles (Q.erase x)).card (degree (triangles (Q.erase x)) v) ∧
    ∃ w ∈ (Q.erase x).erase v, ∀ T ∈ triangles (Q.erase x), v ∈ T ↔ w ∈ T := by
  let P := Q.erase x
  let F := triangles P
  have size : P.card = Q.card - 1 := card_erase_of_mem hx
  change ¬ Reduced (P.erase v) (triangles (P.erase v)) at fail
  rw [← erase_triangles] at fail
  obtain ⟨w,hw⟩ := not_forall.mp fail
  obtain ⟨hw,neg⟩ := Classical.not_imp.mp hw
  have zero : degree (dropPoint F v) w ≤ 0 := Nat.le_of_not_lt neg
  obtain ⟨ne,hwP⟩ := mem_erase.mp hw
  have sub : F.filter (fun T => w ∈ T) ⊆ F.filter (fun T => v ∈ T) := by
    intro T hT
    obtain ⟨ht,wt⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨ht, ?_⟩
    by_contra vt
    exact zero.not_gt (card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,vt⟩,wt⟩⟩)
  have eq := eq_of_subset_of_card_le sub (minV w hwP)
  have twins : ∀ T ∈ F, v ∈ T ↔ w ∈ T := by
    intro T ht
    have h := Finset.ext_iff.mp eq T
    simpa only [mem_filter,ht,true_and] using h.symm
  refine ⟨?_,w,hw,twins⟩
  have pos : 0 < degree F v := red _ hv
  have tiny : degree F v ≤ 2 := twin_bound (mem_triangles P) hv hwP ne.symm twins
  have same : degree F w = degree F v := congrArg Finset.card eq
  have back := degree_after_drop_pair (mem_triangles Q) minX hv hwP ne.symm
  rw [erase_triangles] at back
  have first := drop_card (triangles Q) x
  rw [erase_triangles] at first
  have second := drop_card F v
  have third := drop_card (dropPoint F v) w
  have size2 : ((P.erase v).erase w).card = P.card - 2 := by
    rw [card_erase_of_mem hw,card_erase_of_mem hv,Nat.sub_sub]
  have rest : ∀ T, T ∈ dropPoint (dropPoint F v) w ↔
      T ⊆ (P.erase v).erase w ∧ IsRightIsosceles T :=
    drop_complete (drop_complete (mem_triangles P) v) w
  have mass : P.card * degree F v ≤ 3 * F.card := by
    rw [← total_degree (mem_triangles P)]
    simpa only [sum_const,smul_eq_mul] using
      (show (∑ _ ∈ P, degree F v) ≤ ∑ t ∈ P, degree F t from sum_le_sum minV)
  obtain ⟨u4,u5,u6,_⟩ := upper_four_to_eight
  change TwinCases P.card F.card (degree F v)
  unfold TwinCases
  change (dropPoint (dropPoint F v) w).card + degree (dropPoint F v) w = _ at third
  change degree (triangles Q) x ≤ degree F v + degree F w + 1 at back
  change F.card + degree (triangles Q) x = _ at first
  rcases scores with h | h | h | h
  · have b := Coverage.upper_three _ _ rest (by omega)
    change _ ∧ _ ∧ 3 ≤ F.card at h
    rw [show P.card = 5 by omega] at mass
    omega
  · have b := u4 _ _ rest (by omega)
    change _ ∧ _ ∧ 5 ≤ F.card at h
    omega
  · have b := u5 _ _ rest (by omega)
    change _ ∧ _ ∧ 8 ≤ F.card at h
    omega
  · have b := u6 _ _ rest (by omega)
    change _ ∧ _ ∧ 12 ≤ F.card at h
    omega

#print axioms obstruction
end Triangles16
