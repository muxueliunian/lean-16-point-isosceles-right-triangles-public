import Hand16.GridDouble
import Hand16.GridLattice

/-! The strengthened three- and four-centre estimates in §3. -/
namespace Triangles16.Hand
open Finset
noncomputable section
namespace Grid

theorem UnitDir.cost {w z : Point} (dir : UnitDir w z) (E : Finset Point) :
    D E z = D E w := by
  rcases dir with rfl|rfl|rfl|rfl
  · rfl
  · exact D_neg _ _
  · exact D_turn _ _
  · exact (D_neg _ _).trans (D_turn _ _)

theorem UnitDir.length {w z : Point} (dir : UnitDir w z) : proj z z = proj w w := by
  rcases dir with rfl|rfl|rfl|rfl <;> simp [proj,turn] <;> ring

/-- A step plus another unit step cannot be a unit step. -/
private theorem cannot_close {u v w : Point} (hu : u ≠ 0) (eq : u+v=w)
    (a : UnitDir u v) (b : UnitDir u w) : False := by
  have pos := positive hu
  have len := b.length
  rw [← eq] at len
  rcases a with rfl|rfl|rfl|rfl <;>
    simp only [proj,turn,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] at len pos <;>
    linarith

theorem no_triangle {E : Finset Point} (hv : 6 ≤ E.card)
    {a b c : Point} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : D E (step a b) ≤ 6) (q : D E (step a c) ≤ 6) (r : D E (step b c) ≤ 6) :
    False :=
  cannot_close (step_ne_zero ab) (step_chain a b c)
    (directions hv (step_ne_zero ab) (step_ne_zero bc) p r)
    (directions hv (step_ne_zero ab) (step_ne_zero ac) p q)

private theorem distinct {a b c : Point} (h : b ≠ c) : step a b ≠ step a c := by
  intro eq
  have k := step_chain a b c
  rw [← eq] at k
  exact step_ne_zero h (add_left_cancel (k.trans (add_zero _).symm))

private theorem opposite {u v w : Point} (p : UnitDir u v) (q : UnitDir u w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    v = -u ∨ w = -u ∨ w = -v := by
  rcases p with rfl | h | rfl | rfl
  · exact (uv rfl).elim
  · exact .inl h
  · rcases q with rfl | h | rfl | rfl
    · exact (uw rfl).elim
    · exact .inr (.inl h)
    · exact (vw rfl).elim
    · exact .inr (.inr rfl)
  · rcases q with rfl | h | rfl | rfl
    · exact (uw rfl).elim
    · exact .inr (.inl h)
    · exact .inr (.inr (neg_neg _).symm)
    · exact (vw rfl).elim

private theorem paired {E : Finset Point} (hv : 6 ≤ E.card) {a b c e : Point}
    (ac : a ≠ c) (ae : a ≠ e) (q : D E (step a c) ≤ 6) (s : D E (step a e) ≤ 6)
    (opp : step a c = -step a b) : 14 ≤ D E (step a e) + D E (step b c) := by
  have eq := step_chain b a c
  rw [step_reverse a b,← opp] at eq
  have same := (directions hv (step_ne_zero ac) (step_ne_zero ae) q s).cost E
  rw [same,← eq]
  exact double_bound E (step_ne_zero ac) hv q

end Grid
open Grid

/-- With seven or more points, the three pair bounds sum to at least 19. -/
theorem three_centres (E A : Finset Point) (d : Point → ℕ) (hv : 7 ≤ E.card)
    (ha : A.card = 3)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D E (step a b) ≤ d a + d b) :
    10 ≤ ∑ a ∈ A, d a := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ha
  have lo {x y : Point} (ne : x ≠ y) : 6 ≤ D E (step x y) := by
    have t := line_bound E (step_ne_zero ne)
    by_contra! small
    have := Nat.pow_le_pow_left (show D E (step x y) ≤ 5 by omega) 2
    omega
  have := lo ab
  have := lo ac
  have := lo bc
  have p := h a (by simp) b (by simp) ab
  have q := h a (by simp) c (by simp) ac
  have r := h b (by simp) c (by simp) bc
  simp only [sum_insert (by simp [ab,ac] : a ∉ ({b,c} : Finset Point)),
    sum_insert (by simp [bc] : b ∉ ({c} : Finset Point)),sum_singleton]
  by_contra! low
  exact no_triangle (E := E) (by omega) ab ac bc (by omega) (by omega) (by omega)

/-- A least-deficit centre must be joined by short edges to all three
others if the sum is below 14. A pair of opposite spokes rules this out. -/
theorem four_centres (E A : Finset Point) (d : Point → ℕ) (hv : 6 ≤ E.card)
    (ha : A.card = 4)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D E (step a b) ≤ d a + d b) :
    14 ≤ ∑ a ∈ A, d a := by
  obtain ⟨a,ma,small⟩ := exists_min_image A d (card_pos.mp (by omega))
  have size : (A.erase a).card = 3 := by rw [card_erase_of_mem ma,ha]
  obtain ⟨b,c,e,bc,be,ce,left⟩ := card_eq_three.mp size
  have rest {x : Point} (hx : x ∈ ({b,c,e} : Finset Point)) : a ≠ x ∧ x ∈ A := by
    rw [← left] at hx
    exact ⟨(mem_erase.mp hx).1.symm,(mem_erase.mp hx).2⟩
  obtain ⟨ab,mb⟩ := rest (x := b) (by simp)
  obtain ⟨ac,mc⟩ := rest (x := c) (by simp)
  obtain ⟨ae,me⟩ := rest (x := e) (by simp)
  have sum := sum_erase_add A d ma
  rw [left,sum_insert (by simp [bc,be]),sum_insert (by simp [ce]),sum_singleton] at sum
  have long {x y : Point} (mx : x ∈ A) (my : y ∈ A) (ax : a ≠ x) (ay : a ≠ y)
      (xy : x ≠ y) : 7 ≤ d x + d y := by
    have := small x mx
    have := small y my
    by_contra! low
    exact no_triangle hv ax ay xy ((h _ ma _ mx ax).trans (by omega))
      ((h _ ma _ my ay).trans (by omega)) ((h _ mx _ my xy).trans (by omega))
  have := long mb mc ab ac bc
  have := long mb me ab ae be
  have := long mc me ac ae ce
  have p := h _ ma _ mb ab
  have q := h _ ma _ mc ac
  have r := h _ ma _ me ae
  by_contra! low
  have ps : D E (step a b) ≤ 6 := by omega
  have qs : D E (step a c) ≤ 6 := by omega
  have rs : D E (step a e) ≤ 6 := by omega
  have u := directions hv (step_ne_zero ab) (step_ne_zero ac) ps qs
  have v := directions hv (step_ne_zero ab) (step_ne_zero ae) ps rs
  rcases opposite u v (distinct bc) (distinct be) (distinct ce) with i|i|i
  · have := paired hv ac ae qs rs i
    have := h _ mb _ mc bc
    omega
  · have := paired hv ae ac rs qs i
    have := h _ mb _ me be
    omega
  · have := paired hv ae ab rs ps i
    have := h _ mc _ me ce
    omega

#print axioms three_centres
#print axioms four_centres
end
end Triangles16.Hand
