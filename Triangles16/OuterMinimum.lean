import Triangles16.SeedList

/-!
共同锚点情形有三个核外点。加回九点集的最低度点后，其中至少一个
核外点与它同度，可以改删该核外点而保持相同的分数。
-/
namespace Triangles16
open Finset Regular
noncomputable section

private theorem old_outer_sum {P B : Finset Point} (sub : B ⊆ P)
    (three : (P \ B).card = 3) (core : (triangles B).card = 8)
    (total : (triangles P).card = 12) :
    ∑ x ∈ P \ B, degree (triangles P) x ≤ 9 := by
  let C := P \ B
  have none : triangles B ⊆ layer (triangles P) C 0 := by
    intro T ht
    obtain ⟨tb,tri⟩ := (mem_triangles B T).mp ht
    have dis : Disjoint C T := disjoint_left.mpr fun x hx xt =>
      (mem_sdiff.mp hx).2 (tb xt)
    exact mem_filter.mpr ⟨(mem_triangles P T).mpr ⟨tb.trans sub,tri⟩,
      by rw [hits,disjoint_iff_inter_eq_empty.mp dis,card_empty]⟩
  have full : layer (triangles P) C 3 ⊆ C.powersetCard 3 := by
    intro T ht
    obtain ⟨hT,count⟩ := mem_filter.mp ht
    have sz := ((mem_triangles P T).mp hT).2.1
    change (C ∩ T).card = 3 at count
    have eq : C ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by rw [sz,count])
    exact mem_powersetCard.mpr ⟨by rw [← eq]; exact inter_subset_left,sz⟩
  have lo := card_le_card none
  have hi := card_le_card full
  rw [card_powersetCard,show C.card = 3 from three,show Nat.choose 3 3 = 1 by decide] at hi
  obtain ⟨a,b⟩ := census (F := triangles P)
    (fun T hT => ((mem_triangles P T).mp hT).2.1) C
  change ∑ x ∈ C, degree (triangles P) x ≤ 9
  omega

/-- 含 y 的三角形至多用两个核外点。用到两个时，删去 y 即可恢复唯一点对。 -/
private theorem new_outer_sum {H : Family} {C : Finset Point} {y : Point}
    (three : C.card = 3) (out : y ∉ C)
    (through : ∀ T ∈ H, y ∈ T) (size : ∀ T ∈ H, T.card = 3) :
    ∑ x ∈ C, degree H x ≤ H.card + 3 := by
  have sub (T : Finset Point) : C ∩ T ⊆ T.erase y := by
    intro z hz
    obtain ⟨zc,zt⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun e => out (e ▸ zc),zt⟩
  have two (T) (ht : T ∈ H) : (T.erase y).card = 2 := by
    rw [card_erase_of_mem (through T ht),size T ht]
  have empty : layer H C 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨hT,count⟩ := mem_filter.mp ht
    have le := card_le_card (sub T)
    rw [two T hT] at le
    change (C ∩ T).card = 3 at count
    omega
  have pairs : (layer H C 2).card ≤ (C.powersetCard 2).card := by
    refine card_le_card_of_injOn (fun T => T.erase y) ?_ ?_
    · intro T ht
      obtain ⟨hT,count⟩ := mem_filter.mp ht
      change (C ∩ T).card = 2 at count
      have eq := eq_of_subset_of_card_le (sub T) (by rw [two T hT,count])
      exact mem_powersetCard.mpr ⟨by change T.erase y ⊆ C; rw [← eq]; exact inter_subset_left,two T hT⟩
    · intro T ht U hu eq
      change T.erase y = U.erase y at eq
      have same := congrArg (fun A : Finset Point => insert y A) eq
      exact (insert_erase (through T (mem_filter.mp ht).1)).symm.trans
        (same.trans (insert_erase (through U (mem_filter.mp hu).1)))
  rw [card_powersetCard,three,show Nat.choose 3 2 = 3 by decide] at pairs
  obtain ⟨a,b⟩ := census size C
  rw [empty,card_empty] at a b
  omega

theorem outer_minimum {Q B : Finset Point} {y : Point} (size : Q.card = 9)
    (high : 17 ≤ (triangles Q).card) (hy : y ∈ Q)
    (hm : ∀ w ∈ Q, degree (triangles Q) y ≤ degree (triangles Q) w)
    (h : CommonAnchor (Q.erase y) B) :
    ∃ z ∈ (Q.erase y) \ B, degree (triangles Q) z = degree (triangles Q) y := by
  obtain ⟨sub,_,_,five,core,score,_⟩ := h
  let C := (Q.erase y) \ B
  let H := (triangles Q).filter fun T => y ∈ T
  have three : C.card = 3 := by
    unfold C
    rw [card_sdiff_of_subset sub,card_erase_of_mem hy,size,five]
  have out : y ∉ C := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have old : ∑ x ∈ C, degree (triangles (Q.erase y)) x ≤ 9 :=
    old_outer_sum sub three core score
  have extra : ∑ x ∈ C, degree H x ≤ degree (triangles Q) y + 3 :=
    new_outer_sum (H := H) three out (fun _ ht => (mem_filter.mp ht).2)
      (fun T ht => ((mem_triangles Q T).mp (mem_filter.mp ht).1).2.1)
  have total : ∑ x ∈ C, degree (triangles Q) x =
      (∑ x ∈ C, degree (triangles (Q.erase y)) x) + ∑ x ∈ C, degree H x := by
    rw [← erase_triangles,incidence,incidence,incidence,add_comm]
    exact (sum_filter_add_sum_filter_not (triangles Q) (fun T => y ∈ T) (hits C)).symm
  have lost := drop_card (triangles Q) y
  rw [erase_triangles,score] at lost
  by_contra bad
  have strict (z) (hz : z ∈ C) : degree (triangles Q) y + 1 ≤ degree (triangles Q) z := by
    have le := hm z (mem_erase.mp (mem_sdiff.mp hz).1).2
    have ne : degree (triangles Q) z ≠ degree (triangles Q) y :=
      fun e => bad ⟨z,hz,e⟩
    omega
  have low := sum_le_sum strict
  rw [sum_const,three,smul_eq_mul,total] at low
  omega

#print axioms outer_minimum
end
end Triangles16
