import Hand16.HitsBounds

/-! A missed position costs at least one hit. -/
namespace Triangles16.Hand
open Finset
noncomputable section
open scoped Classical

def candidates (U V : Finset Point) : Finset Point :=
  ((U ×ˢ V).image fun p => center p.1 p.2) ∪ ((V ×ˢ U).image fun p => center p.1 p.2)

theorem mem_candidates {U V : Finset Point} {a : Point} :
    a ∈ candidates U V ↔ 0 < weight U V a := by
  simp only [candidates,weight,mem_union,mem_image,Nat.add_pos_iff_pos_or_pos,
    card_pos,Finset.Nonempty,mem_filter]

theorem mixed_all (U V : Finset Point) :
    mixed U V (candidates U V) = 2 * U.card * V.card := by
  have one : ((U ×ˢ V).filter fun p => center p.1 p.2 ∈ candidates U V) = U ×ˢ V :=
    filter_true_of_mem fun _ hp => mem_union_left _ (mem_image_of_mem _ hp)
  have two : ((U ×ˢ V).filter fun p => center p.2 p.1 ∈ candidates U V) = U ×ˢ V := by
    apply filter_true_of_mem
    intro p hp
    exact mem_union_right _ (mem_image.mpr ⟨p.swap,mem_product.mpr (mem_product.mp hp).symm,rfl⟩)
  rw [mixed_eq_filters,one,two,card_product,Nat.mul_assoc,two_mul]

theorem mixed_le_support (U V C : Finset Point) :
    mixed U V C + ((candidates U V).card - C.card) ≤ 2 * U.card * V.card := by
  let S := candidates U V
  have dis : Disjoint C (S \ C) := disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h
  have bound := mixed_le_pairs U V (C ∪ (S \ C))
  have cost : (S \ C).card ≤ ∑ a ∈ S \ C, weight U V a := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun _ h => mem_candidates.mp (mem_sdiff.mp h).1
  have count : S.card - C.card ≤ (S \ C).card := le_card_sdiff _ _
  rw [mixed,sum_union dis] at bound
  exact (Nat.add_le_add_left (count.trans cost) _).trans bound

theorem mixed_eq_all_iff (U V C : Finset Point) :
    mixed U V C = 2 * U.card * V.card ↔ candidates U V ⊆ C := by
  constructor
  · intro eq a ha
    by_contra miss
    have pos := mem_candidates.mp ha
    have b := mixed_le_pairs U V (insert a C)
    unfold mixed at eq b
    rw [sum_insert miss,eq] at b
    omega
  · intro sub
    exact le_antisymm (mixed_le_pairs U V C) ((mixed_all U V).symm.le.trans
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _))

#print axioms mixed_le_support
#print axioms mixed_eq_all_iff
end
end Triangles16.Hand
