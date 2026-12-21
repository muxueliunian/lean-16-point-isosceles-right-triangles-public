import Hand16.Grid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A simultaneous bound for two steps along the same lattice.
A row of at least two points has cost at least three for the two steps. -/
namespace Triangles16.Hand.Grid
open Finset
noncomputable section

private theorem twice_ne {w : Point} (hw : w ≠ 0) : w+w ≠ 0 := by
  intro e
  have h := grow hw w
  rw [e] at h
  have h' := grow hw 0
  rw [zero_add] at h'
  exact (not_lt_of_ge h'.le) h

theorem row_cost {w : Point} (hw : w ≠ 0) (E : Finset Point) (h : 2 ≤ E.card) :
    3 ≤ deficit E w + deficit E (w+w) := by
  have ne : E.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,mx⟩ := exists_max_image E (proj w) ne
  have hx1 : x + w ∉ E := fun h => (grow hw x).not_ge (mx _ h)
  have hx2 : x + (w+w) ∉ E := fun h => ((grow hw x).trans
    (by rw [← add_assoc]; exact grow hw (x+w))).not_ge (mx _ h)
  have old : (E.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨y,hy,my⟩ := exists_max_image (E.erase x) (proj w) old
  obtain ⟨diff,mem⟩ := mem_erase.mp hy
  have outside {p : Point} (hp : p ∈ E) (gt : proj w y < proj w p) : p = x :=
    Classical.byContradiction fun e => gt.not_ge (my _ (mem_erase.mpr ⟨e,hp⟩))
  have two (v : Point) (a : x+v ∉ E) (b : y+v ∉ E) : 2 ≤ deficit E v := by
    have sub : ({y,x} : Finset Point) ⊆ E.filter (fun z => z+v ∉ E) :=
      insert_subset (mem_filter.mpr ⟨mem,b⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,a⟩))
    have bd := card_le_card sub
    rw [card_pair diff] at bd
    exact bd
  by_cases ha : y+w ∈ E
  · have e := outside ha (grow hw y)
    have hb : y+(w+w) ∉ E := by rw [← add_assoc, e]; exact hx1
    exact add_le_add (last_point ne hw) (two _ hx2 hb)
  exact add_le_add (two _ hx1 ha) (last_point ne (twice_ne hw))

/-- Each row has size at most p+1. Weight the cost by p to distinguish
singleton rows without subtracting natural numbers. -/
private theorem weighted (E : Finset Point) {w : Point} (hw : w ≠ 0)
    (f g : Point → ℝ) (inv : ∀ x, f (x+w) = f x)
    (sep : ∀ x y, f x = f y → g x = g y → x = y)
    (p : ℕ) (pos : 1 ≤ p) (cap : (E.image g).card ≤ p + 1) :
    E.card + (2*p-1) * (E.image f).card ≤ p * (deficit E w + deficit E (w+w)) := by
  let row (a : ℝ) := E.filter fun x => f x = a
  have single (a : ℝ) (ha : a ∈ E.image f) :
      (row a).card + (2*p-1) ≤ p*(deficit (row a) w + deficit (row a) (w+w)) := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp ha
    have non : (row a).Nonempty := ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
    by_cases ht : 2 ≤ (row a).card
    · have bd : (row a).card ≤ (E.image g).card := by
        apply card_le_card_of_injOn g
        · exact fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
        · intro x hx y hy e
          exact sep x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
      have := Nat.mul_le_mul_left p (row_cost hw (row a) ht)
      omega
    have := Nat.mul_le_mul_left p (Nat.add_le_add
      (last_point non hw) (last_point non (twice_ne hw)))
    omega
  have h := sum_le_sum single
  have inv2 (x) : f (x + (w+w)) = f x := by rw [← add_assoc, inv, inv]
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm (E.image f).card,
      ← Finset.mul_sum, sum_add_distrib] at h
  change (∑ a ∈ E.image f, (E.filter fun x => f x = a).card) +
      (2*p-1)*(E.image f).card ≤ _ at h
  rw [← card_eq_sum_card_image] at h
  rw [slice_sum E inv,slice_sum E inv2]
  exact h

theorem double_bound (E : Finset Point) {w : Point} (hw : w ≠ 0)
    (hv : 6 ≤ E.card) (short : D E w ≤ 6) : 14 ≤ D E w + D E (w+w) := by
  let r := (E.image (proj (turn w))).card
  let s := (E.image (proj w)).card
  have prod : 6 ≤ s*r := hv.trans (line_product E hw)
  have cost : r+s ≤ 6 := (Nat.add_le_add (projected E hw (horiz w))
    (projected E (turn_ne hw) (vert w))).trans short
  have cases : (r ≤ 3 ∧ s ≤ 3 ∧ 5 ≤ r+s) ∨ (r ≤ 4 ∧ s ≤ 4 ∧ 6 ≤ r+s) := by
    have helper : ∀ i j : Fin 7, 6 ≤ j.val*i.val → i.val+j.val ≤ 6 →
        (i.val ≤ 3 ∧ j.val ≤ 3 ∧ 5 ≤ i.val+j.val) ∨
        (i.val ≤ 4 ∧ j.val ≤ 4 ∧ 6 ≤ i.val+j.val) := by decide +kernel
    exact helper ⟨r,by omega⟩ ⟨s,by omega⟩ prod cost
  have x (p) (hp : 1 ≤ p) (c : s ≤ p+1) :
      E.card + (2*p-1)*r ≤ p*(deficit E w + deficit E (w+w)) :=
    weighted E hw _ _ (horiz w) (fun _ _ a b => separate hw b a) p hp c
  have y (p) (hp : 1 ≤ p) (c : r ≤ p+1) :
      E.card + (2*p-1)*s ≤ p*(deficit E (turn w) + deficit E (turn w+turn w)) :=
    weighted E (turn_ne hw) _ _ (vert w) (fun _ _ a b => separate hw a b) p hp c
  have dbl : turn (w+w) = turn w + turn w := by ext <;> simp [turn]
  change 14 ≤ deficit E w + deficit E (turn w) + (deficit E (w+w) + deficit E (turn (w+w)))
  rw [dbl]
  rcases cases with ⟨a,b,h⟩ | ⟨a,b,h⟩
  · have := x 2 (by decide) b
    have := y 2 (by decide) a
    omega
  · have := x 3 (by decide) b
    have := y 3 (by decide) a
    omega

#print axioms double_bound
end
end Triangles16.Hand.Grid
