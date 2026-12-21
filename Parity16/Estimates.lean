import Parity16.Centres
import Parity16.Star
import Mathlib.Data.Fintype.EquivFin

/-! Inequalities (3)–(6) for X itself, including the case where k is
larger than the number of distinct positive-weight positions. -/
namespace Triangles16.Parity
open Hand Finset
open scoped Classical

variable {U V S : Cloud}

theorem X_attained (U V : Cloud) (k : ℕ) :
    ∃ C : Cloud, C.card = k ∧ mixed U V C = X U V k := by
  obtain ⟨A,_,bound,val⟩ := X_sharp U V k
  let _ : Infinite Point := Infinite.of_injective (fun n : ℕ => ((n : ℝ), (0 : ℝ))) (by
    intro n m e
    exact Nat.cast_injective (congrArg Prod.fst e : (n : ℝ) = (m : ℝ)))
  obtain ⟨C,sub,card⟩ := Infinite.exists_superset_card_eq A k bound
  refine ⟨C,card,le_antisymm (card ▸ mixed_le_X U V C) ?_⟩
  rw [val]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _

/-- No strictly heavier position can be omitted in a maximizing choice.
Thus positions above the cutoff are forced and ties are arbitrary. -/
theorem cutoff {C : Cloud} (opt : mixed U V C = X U V C.card)
    {a b : Point} (ha : a ∈ C) (hb : b ∉ C) : weight U V b ≤ weight U V a := by
  have bfree : b ∉ C.erase a := fun h => hb (mem_of_mem_erase h)
  let B := insert b (C.erase a)
  have sz : B.card = C.card := by
    dsimp only [B]
    rw [card_insert_of_notMem bfree,
      card_erase_of_mem ha]
    have := card_pos.mpr (show C.Nonempty from ⟨a,ha⟩)
    omega
  have h := mixed_le_X U V B
  rw [sz,← opt] at h
  change (∑ p ∈ insert b (C.erase a), weight U V p) ≤ ∑ p ∈ C, weight U V p at h
  rw [sum_insert bfree,← sum_erase_add C _ ha] at h
  omega

theorem eq3 (h : Split S U V) (k : ℕ) :
    X U V k ≤ min (2*U.card*V.card) (min (2*k*U.card) (U.card*V.card+k^2/4)) := by
  obtain ⟨C,rfl,e⟩ := X_attained U V k
  rw [← e]
  exact h.basic_bound C

/-- Integer characterization of the ceiling in (4) for all required v. -/
theorem ceiling (v : ℕ) (hv : v ≤ 16) :
    4*v ≤ (loss v)^2 ∧ (loss v = 0 ∨ (loss v-1)^2 < 4*v) := by
  have h : ∀ i : Fin 17, 4*i.val ≤ (loss i.val)^2 := by decide +kernel
  exact ⟨h ⟨v,by omega⟩,loss_ok hv⟩

theorem eq5 (h : Split S U V) {k : ℕ} (hk : 2 ≤ k) (v : V.card ≤ 16) :
    X U V k + (k * loss V.card + 1) / 2 ≤ k * S.card := by
  obtain ⟨C,rfl,e⟩ := X_attained U V k
  have i := mixed_loss U V C h.le hk (loss V.card) (ceiling _ v).2
  rw [h.size,Nat.mul_assoc 2 C.card,e] at i
  omega

theorem eq6_three (h : Split S U V) (v : 7 ≤ V.card) :
    X U V 3 + 10 ≤ 3 * S.card := by
  obtain ⟨C,k,e⟩ := X_attained U V 3
  rw [← e,← h.size]
  exact mixed_three U V C h.le v k

theorem eq6_four (h : Split S U V) (v : 6 ≤ V.card) :
    X U V 4 + 14 ≤ 4 * S.card := by
  obtain ⟨C,k,e⟩ := X_attained U V 4
  rw [← e,← h.size]
  exact Parity.mixed_four U V C h.le v k

theorem omitted (U V : Cloud) (k : ℕ) :
    X U V k + ((candidates U V).card - k) ≤ 2*U.card*V.card := by
  obtain ⟨C,rfl,e⟩ := X_attained U V k
  rw [← e]
  exact mixed_le_support U V C

#print axioms X_attained
#print axioms cutoff
#print axioms eq3
#print axioms eq5
#print axioms eq6_three
#print axioms eq6_four
#print axioms omitted
end Triangles16.Parity
