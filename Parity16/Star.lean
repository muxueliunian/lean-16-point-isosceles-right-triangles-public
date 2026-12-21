import Hand16.GridCentres
import Hand16.HitsRotate

/-! Section 3. Select one short edge from each perfect matching of four
centres. They must be a star. The opposite pair of spokes forces us to
pay simultaneously for a step and its double. -/
namespace Triangles16.Parity
open Finset Triangles16.Hand Triangles16.Hand.Grid
noncomputable section

namespace Star

/-- The two projections exhaust their product when the rectangle is full. -/
private theorem full {E : Finset Point} (f g : Point → ℝ)
    (sep : ∀ x y, f x = f y → g x = g y → x = y)
    (size : (E.image f).card * (E.image g).card ≤ E.card) :
    ∀ a ∈ E.image f, ∀ b ∈ E.image g, ∃ x ∈ E, f x = a ∧ g x = b := by
  let F (x : Point) := (f x,g x)
  have inj : Function.Injective F := fun x y e => sep x y (congrArg Prod.fst e) (congrArg Prod.snd e)
  have sub : E.image F ⊆ E.image f ×ˢ E.image g :=
    image_subset_iff.mpr fun _ hx => mk_mem_product (mem_image_of_mem _ hx) (mem_image_of_mem _ hx)
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_product,card_image_of_injective _ inj]; exact size)
  intro a ha b hb
  obtain ⟨x,hx,e⟩ := mem_image.mp (eq.symm ▸ mk_mem_product ha hb : (a,b) ∈ E.image F)
  exact ⟨x,hx,congrArg Prod.fst e,congrArg Prod.snd e⟩

private theorem full_cost (E : Finset Point) {w : Point} (hw : w ≠ 0) (f g : Point → ℝ)
    (inv : ∀ x, f (x+w) = f x)
    (filled : ∀ a ∈ E.image f, ∀ b ∈ E.image g, ∃ x ∈ E, f x = a ∧ g x = b)
    (wide : 2 ≤ (E.image g).card) :
    3 * (E.image f).card ≤ deficit E w + deficit E (w+w) := by
  have inv2 (x) : f (x+(w+w)) = f x := by rw [← add_assoc,inv,inv]
  rw [slice_sum E inv,slice_sum E inv2,← sum_add_distrib]
  have single (a : ℝ) (ha : a ∈ E.image f) :
      3 ≤ deficit (E.filter fun x => f x = a) w + deficit (E.filter fun x => f x = a) (w+w) := by
    have sub : E.image g ⊆ (E.filter fun x => f x = a).image g := by
      intro b hb
      obtain ⟨x,hx,e,r⟩ := filled a ha b hb
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩,r⟩
    exact row_cost hw _ (wide.trans ((card_le_card sub).trans card_image_le))
  simpa only [sum_const,smul_eq_mul,Nat.mul_comm 3] using sum_le_sum single

/-- With five occupied rows and columns and at least six points, the
rectangle is full, of dimensions two by three. Each line costs three. -/
theorem full_rectangle (E : Finset Point) {w : Point} (hw : w ≠ 0)
    (hv : 6 ≤ E.card)
    (five : (E.image (proj (turn w))).card + (E.image (proj w)).card = 5) :
    15 ≤ D E w + D E (w+w) := by
  let r := (E.image (proj (turn w))).card
  let s := (E.image (proj w)).card
  have prod : 6 ≤ s*r := hv.trans (line_product E hw)
  change r+s = 5 at five
  have bounds : 2 ≤ r ∧ 2 ≤ s ∧ s*r = 6 := by
    have lr : 2 ≤ r := by
      by_contra! no
      have := Nat.mul_le_mul_left s (show r ≤ 1 by omega)
      have : r ≠ 0 := fun h => by rw [h,mul_zero] at prod; omega
      omega
    have ls : 2 ≤ s := by
      by_contra! no
      have := Nat.mul_le_mul_right r (show s ≤ 1 by omega)
      have : s ≠ 0 := fun h => by rw [h,zero_mul] at prod; omega
      omega
    refine ⟨lr,ls,?_⟩
    rcases (show r = 2 ∨ r = 3 by omega) with h|h <;> rw [h] <;> omega
  obtain ⟨lr,ls,size⟩ := bounds
  have fill := full (E := E) (proj w) (proj (turn w)) (fun _ _ h k => separate hw h k)
    (show s*r ≤ E.card by omega)
  have y := full_cost E (turn_ne hw) _ _ (vert w) fill lr
  have x := full_cost E hw (proj (turn w)) (proj w) (horiz w) (by
    intro a ha b hb
    obtain ⟨z,hz,p,q⟩ := fill b hb a ha
    exact ⟨z,hz,q,p⟩) ls
  have dbl : turn (w+w) = turn w + turn w := by ext <;> simp [turn]
  change 15 ≤ deficit E w + deficit E (turn w) + (deficit E (w+w) + deficit E (turn (w+w)))
  rw [dbl]
  omega

/-- If there are more points than lines, at least one line costs three
and all the rest cost at least two. -/
private theorem crowded (E : Finset Point) {w : Point} (hw : w ≠ 0) (f : Point → ℝ)
    (inv : ∀ x, f (x+w) = f x) (few : (E.image f).card < E.card) :
    2 * (E.image f).card < deficit E w + deficit E (w+w) := by
  have inv2 (x) : f (x+(w+w)) = f x := by rw [← add_assoc,inv,inv]
  have hw2 : w+w ≠ 0 := by
    intro e
    have t := grow hw w
    rw [e] at t
    have q := grow hw 0
    rw [zero_add] at q
    exact t.not_ge q.le
  have more : ∃ a ∈ E.image f, 2 ≤ (E.filter fun x => f x = a).card := by
    by_contra! no
    have inj : Set.InjOn f ↑E := by
      intro x hx y hy e
      have bound := no (f x) (mem_image_of_mem f hx)
      exact card_le_one.mp (by omega : (E.filter fun z => f z = f x).card ≤ 1)
        x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,e.symm⟩)
    exact few.ne (card_image_of_injOn inj)
  obtain ⟨b,hb,many⟩ := more
  rw [slice_sum E inv,slice_sum E inv2,← sum_add_distrib]
  have lower (a : ℝ) (ha : a ∈ E.image f) :
      2 ≤ deficit (E.filter fun x => f x = a) w + deficit (E.filter fun x => f x = a) (w+w) := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp ha
    have ne : (E.filter fun x => f x = a).Nonempty := ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
    exact Nat.add_le_add (last_point ne hw) (last_point ne hw2)
  simpa only [sum_const,smul_eq_mul,Nat.mul_comm 2] using
    sum_lt_sum lower ⟨b,hb,row_cost hw _ many⟩

theorem doubled (E : Finset Point) {w : Point} (hw : w ≠ 0)
    (hv : 6 ≤ E.card) (short : D E w ≤ 6) : 14 ≤ D E w + D E (w+w) := by
  let r := (E.image (proj (turn w))).card
  let s := (E.image (proj w)).card
  have prod : 6 ≤ s*r := hv.trans (line_product E hw)
  have cost : r+s ≤ 6 := (Nat.add_le_add (projected E hw (horiz w))
    (projected E (turn_ne hw) (vert w))).trans short
  have lo : 5 ≤ r+s := by
    by_contra! small
    have e : r+s ≤ 4 := by omega
    zify at e prod
    nlinarith [sq_nonneg ((r : ℤ)-s)]
  by_cases eq : r+s = 5
  · exact (show 14 ≤ 15 by decide).trans (full_rectangle E hw hv eq)
  have pos : 0 < s ∧ 0 < r := by
    constructor
    · exact Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at prod; omega
    · exact Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at prod; omega
  have x := crowded E hw _ (horiz w) (show r < E.card by omega)
  have y := crowded E (turn_ne hw) _ (vert w) (show s < E.card by omega)
  have dbl : turn (w+w) = turn w + turn w := by ext <;> simp [turn]
  change 14 ≤ deficit E w + deficit E (turn w) + (deficit E (w+w) + deficit E (turn (w+w)))
  rw [dbl]
  omega

def Short (E : Finset Point) (a b : Point) : Prop := D E (step a b) ≤ 6

theorem Short.flip {E : Finset Point} {a b : Point} (h : Short E a b) : Short E b a := by
  unfold Short
  rw [step_reverse a b,D_neg]
  exact h

/-- Choose a short edge from each perfect matching. Of the eight possible
choices, four are triangles and the other four are stars. -/
theorem matching_star {E : Finset Point} (hv : 6 ≤ E.card) {a b c e : Point}
    (ab : a ≠ b) (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) (ce : c ≠ e)
    (i : Short E a b ∨ Short E c e) (j : Short E a c ∨ Short E b e)
    (k : Short E a e ∨ Short E b c) :
    (Short E a b ∧ Short E a c ∧ Short E a e) ∨
    (Short E b a ∧ Short E b c ∧ Short E b e) ∨
    (Short E c a ∧ Short E c b ∧ Short E c e) ∨
    (Short E e a ∧ Short E e b ∧ Short E e c) := by
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k
  · exact .inl ⟨i,j,k⟩
  · exact (no_triangle hv ab ac bc i j k).elim
  · exact (no_triangle hv ab ae be i k j).elim
  · exact .inr (.inl ⟨i.flip,k,j⟩)
  · exact (no_triangle hv ac ae ce j k i).elim
  · exact .inr (.inr (.inl ⟨j.flip,k.flip,i⟩))
  · exact .inr (.inr (.inr ⟨k.flip,j.flip,i.flip⟩))
  · exact (no_triangle hv bc be ce k j i).elim

private theorem different {a b c : Point} (ne : b ≠ c) : step a b ≠ step a c := by
  intro eq
  have h := step_chain a b c
  rw [← eq] at h
  exact step_ne_zero ne (add_left_cancel (h.trans (add_zero _).symm))

/-- Of three distinct spokes drawn in the four unit directions, two
must be opposite. -/
theorem opposite {u v w : Point} (p : UnitDir u v) (q : UnitDir u w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    v = -u ∨ w = -u ∨ w = -v := by
  by_cases a : v = -u
  · exact .inl a
  by_cases b : w = -u
  · exact .inr (.inl b)
  right
  right
  rcases (p.resolve_left uv.symm).resolve_left a with rfl|rfl <;>
    rcases (q.resolve_left uw.symm).resolve_left b with rfl|rfl
  · exact (vw rfl).elim
  · rfl
  · exact (neg_neg _).symm
  · exact (vw rfl).elim

/-- Pair the two opposite leaves and use the unused spoke. These two
edges cost as much as a lattice step and its double. -/
private theorem pair_leaves {E : Finset Point} (hv : 6 ≤ E.card) {a b c e : Point}
    (ac : a ≠ c) (ae : a ≠ e) (q : Short E a c) (r : Short E a e)
    (opp : step a c = -step a b) : 14 ≤ D E (step a e) + D E (step b c) := by
  have chain := step_chain b a c
  rw [step_reverse a b,← opp] at chain
  have same := (directions hv (step_ne_zero ac) (step_ne_zero ae) q r).cost E
  rw [same,← chain]
  exact doubled E (step_ne_zero ac) hv q

theorem spokes {E A : Finset Point} (d : Point → ℕ) (hv : 6 ≤ E.card)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D E (step a b) ≤ d a + d b)
    {a b c e : Point} (ma : a ∈ A) (mb : b ∈ A) (mc : c ∈ A) (me : e ∈ A)
    (ab : a ≠ b) (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) (ce : c ≠ e)
    (star : Short E a b ∧ Short E a c ∧ Short E a e) :
    14 ≤ d a + d b + d c + d e := by
  obtain ⟨p,q,r⟩ := star
  have u := directions hv (step_ne_zero ab) (step_ne_zero ac) p q
  have v := directions hv (step_ne_zero ab) (step_ne_zero ae) p r
  rcases opposite u v (different bc) (different be) (different ce) with i|i|i
  · have := (pair_leaves hv ac ae q r i).trans (Nat.add_le_add (h _ ma _ me ae) (h _ mb _ mc bc))
    omega
  · have := (pair_leaves hv ae ac r q i).trans (Nat.add_le_add (h _ ma _ mc ac) (h _ mb _ me be))
    omega
  · have := (pair_leaves hv ae ab r p i).trans (Nat.add_le_add (h _ ma _ mb ab) (h _ mc _ me ce))
    omega

end Star
open Triangles16.Parity.Star

/-- If two disjoint edges are both long, they already cost fourteen.
Otherwise the three perfect matchings produce a short star. -/
theorem four_centres (E A : Finset Point) (d : Point → ℕ) (hv : 6 ≤ E.card)
    (ha : A.card = 4)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D E (step a b) ≤ d a + d b) :
    14 ≤ ∑ a ∈ A, d a := by
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < A.card by omega)
  have size : (A.erase a).card = 3 := by rw [card_erase_of_mem ma,ha]
  obtain ⟨b,c,e,bc,be,ce,left⟩ := card_eq_three.mp size
  have rest {x : Point} (hx : x ∈ ({b,c,e} : Finset Point)) : a ≠ x ∧ x ∈ A := by
    rw [← left] at hx
    exact ⟨(mem_erase.mp hx).1.symm,(mem_erase.mp hx).2⟩
  obtain ⟨ab,mb⟩ := rest (x := b) (by simp)
  obtain ⟨ac,mc⟩ := rest (x := c) (by simp)
  obtain ⟨ae,me⟩ := rest (x := e) (by simp)
  have total := sum_erase_add A d ma
  rw [left,sum_insert (by simp [bc,be]),sum_insert (by simp [ce]),sum_singleton] at total
  by_contra! low
  have i : Short E a b ∨ Short E c e := by
    have := h _ ma _ mb ab
    have := h _ mc _ me ce
    unfold Short
    omega
  have j : Short E a c ∨ Short E b e := by
    have := h _ ma _ mc ac
    have := h _ mb _ me be
    unfold Short
    omega
  have k : Short E a e ∨ Short E b c := by
    have := h _ ma _ me ae
    have := h _ mb _ mc bc
    unfold Short
    omega
  rcases matching_star hv ab ac ae bc be ce i j k with p|p|p|p
  · have := spokes d hv h ma mb mc me ab ac ae bc be ce p
    omega
  · have := spokes d hv h mb ma mc me ab.symm bc be ac ae ce p
    omega
  · have := spokes d hv h mc ma mb me ac.symm bc.symm ce ab ae be p
    omega
  · have := spokes d hv h me ma mb mc ae.symm be.symm ce.symm ab ac bc p
    omega

theorem mixed_four (U V C : Finset Point) (le : U.card ≤ V.card)
    (hv : 6 ≤ V.card) (hc : C.card = 4) :
    mixed U V C + 14 ≤ 4 * (U.card + V.card) := by
  have bound := Parity.four_centres V C (fun a => U.card + V.card - weight U V a)
    hv hc (fun _ _ _ _ ne => pair_deficit U V ne)
  have total := deficit_total U V C le
  rw [hc] at total
  exact (Nat.add_le_add_left bound _).trans_eq total

#print axioms Star.full_rectangle
#print axioms Star.doubled
#print axioms Star.matching_star
#print axioms Star.spokes
#print axioms four_centres
#print axioms mixed_four
end
end Triangles16.Parity
