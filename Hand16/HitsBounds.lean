import Hand16.Hits
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting hypotenuses, including the opposite diagonal when both centres occur. -/
namespace Triangles16.Hand
open Finset
noncomputable section
open scoped Classical

theorem weight_le (U V : Finset Point) (a : Point) : weight U V a ≤ 2 * U.card := by
  rw [weight,two_mul]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn Prod.fst (fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).1) ?_
    intro p hp q hq eq
    have x := center_eq_iff.mp (mem_filter.mp hp).2
    have y := center_eq_iff.mp (mem_filter.mp hq).2
    exact Prod.ext eq (by rw [← x,← y,eq])
  · refine card_le_card_of_injOn Prod.snd (fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).2) ?_
    intro p hp q hq eq
    have e : quarter a p.1 = quarter a q.1 :=
      (center_eq_iff.mp (mem_filter.mp hp).2).trans
        (eq.trans (center_eq_iff.mp (mem_filter.mp hq).2).symm)
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    simp only [quarter] at x y
    refine Prod.ext ?_ eq
    apply Prod.ext <;> linarith only [x,y]

theorem mixed_le_centers (U V C : Finset Point) :
    mixed U V C ≤ 2 * C.card * U.card := by
  calc
    _ ≤ ∑ _a ∈ C, 2 * U.card := sum_le_sum fun a _ => weight_le U V a
    _ = _ := by rw [sum_const,smul_eq_mul]; ring

/-- Tally the two ordered centres separately on the same product U × V. -/
theorem mixed_eq_filters (U V C : Finset Point) :
    mixed U V C = ((U ×ˢ V).filter (fun p => center p.1 p.2 ∈ C)).card +
      ((U ×ˢ V).filter (fun p => center p.2 p.1 ∈ C)).card := by
  unfold mixed weight
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter (U ×ˢ V) C
    (fun p => center p.1 p.2), sum_card_fiberwise_eq_card_filter (V ×ˢ U) C
    (fun p => center p.1 p.2)]
  congr 1
  refine card_bij' (fun p _ => p.swap) (fun q _ => q.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    obtain ⟨h,m⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp h).symm,m⟩
  · intro p hp
    obtain ⟨h,m⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp h).symm,m⟩

theorem mixed_le_pairs (U V C : Finset Point) :
    mixed U V C ≤ 2 * U.card * V.card := by
  rw [mixed_eq_filters,Nat.mul_assoc,two_mul,← card_product]
  exact Nat.add_le_add (card_le_card (filter_subset _ _)) (card_le_card (filter_subset _ _))

private def diagonal (p : Point × Point) : Point × Point :=
  (center p.1 p.2, center p.2 p.1)

private theorem diagonal_injective : Function.Injective diagonal := by
  intro p q eq
  have e := congrArg diagonal eq
  simpa only [diagonal,center_diagonal,Prod.mk.injEq,and_comm,Prod.ext_iff] using e

/-- Orient the other diagonal by the colours of its endpoints. -/
private def charge (f : Point → Bool) (p : Point × Point) :=
  if f (diagonal p).1 then diagonal p else (diagonal p).swap

private theorem charge_inj {U V : Finset Point} (hd : Disjoint U V) (f : Point → Bool) :
    Set.InjOn (charge f) ↑(U ×ˢ V) := by
  intro p hp q hq eq
  have bad : p ≠ q.swap := by
    intro e
    have left := (mem_product.mp hp).1
    rw [e] at left
    exact disjoint_left.mp hd left (mem_product.mp hq).2
  unfold charge at eq
  split at eq <;> split at eq
  · exact diagonal_injective eq
  · exact (bad (diagonal_injective eq)).elim
  · exact (bad (diagonal_injective (congrArg Prod.swap eq))).elim
  · exact diagonal_injective (congrArg Prod.swap eq)

private theorem pair_product (a b : ℕ) : a * b ≤ (a+b)^2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rcases le_total a b with h | h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (c*c)]
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (c*c)]

theorem mixed_le_square_of {U V C : Finset Point} (hd : Disjoint U V)
    (hf : ∃ f : Point → Bool, ∀ x ∈ U, ∀ y ∈ V, center x y ∈ C → center y x ∈ C →
      f (center x y) ≠ f (center y x)) :
    mixed U V C ≤ U.card * V.card + C.card^2 / 4 := by
  obtain ⟨f,hf⟩ := hf
  let A := (U ×ˢ V).filter (fun p => center p.1 p.2 ∈ C)
  let B := (U ×ˢ V).filter (fun p => center p.2 p.1 ∈ C)
  let L := C.filter (fun a => f a = true)
  let R := C.filter (fun a => ¬ f a = true)
  have partition : L.card + R.card = C.card :=
    card_filter_add_card_filter_not (fun a => f a = true)
  have sub : A ∪ B ⊆ U ×ˢ V := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound : (A ∩ B).card ≤ (L ×ˢ R).card := by
    apply card_le_card_of_injOn (charge f)
    · intro p hp
      obtain ⟨a,b⟩ := mem_inter.mp hp
      obtain ⟨m,x⟩ := mem_filter.mp a
      have y := (mem_filter.mp b).2
      obtain ⟨l,r⟩ := mem_product.mp m
      have diff := hf _ l _ r x y
      unfold charge diagonal
      split
      · rename_i h
        exact mem_product.mpr ⟨mem_filter.mpr ⟨x,h⟩,
          mem_filter.mpr ⟨y,fun e => diff (h.trans e.symm)⟩⟩
      · rename_i h
        have yes : f (center p.2 p.1) = true := by
          cases hx : f (center p.1 p.2) <;> cases hy : f (center p.2 p.1) <;>
            simp_all
        exact mem_product.mpr ⟨mem_filter.mpr ⟨y,yes⟩,mem_filter.mpr ⟨x,h⟩⟩
    · exact (charge_inj hd f).mono (show (↑(A ∩ B) : Set (Point × Point)) ⊆ ↑(U ×ˢ V) from
        fun _ m => (mem_filter.mp (mem_inter.mp m).1).1)
  rw [mixed_eq_filters,← card_union_add_card_inter A B]
  have b := card_le_card sub
  rw [card_product] at b bound
  exact Nat.add_le_add b (bound.trans ((pair_product L.card R.card).trans_eq (by rw [partition])))

theorem mixed_le_square {U V C : Finset Point} (hd : Disjoint U V)
    (hf : ∃ f : Point → Bool, ∀ x ∈ U, ∀ y ∈ V, f (center x y) ≠ f (center y x)) :
    mixed U V C ≤ U.card * V.card + C.card^2 / 4 := by
  obtain ⟨f,h⟩ := hf
  exact mixed_le_square_of hd ⟨f,fun x hx y hy _ _ => h x hx y hy⟩

#print axioms weight_le
#print axioms mixed_eq_filters
#print axioms mixed_le_pairs
#print axioms mixed_le_centers
#print axioms mixed_le_square_of
#print axioms mixed_le_square
end
end Triangles16.Hand
