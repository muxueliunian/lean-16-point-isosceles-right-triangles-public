import Hand16.GridStep

/-! Short displacements determine one common square lattice. -/
namespace Triangles16.Hand.Grid
open Finset
noncomputable section
open scoped Classical

/-- Integral span of a vector and its quarter-turn. -/
def InLattice (w z : Point) : Prop :=
  ∃ m n : ℤ, z.1 = m*w.1 - n*w.2 ∧ z.2 = m*w.2 + n*w.1

theorem InLattice.sub {w a b : Point} (ha : InLattice w a) (hb : InLattice w b) :
    InLattice w (a-b) := by
  obtain ⟨m,n,h1,h2⟩ := ha
  obtain ⟨p,q,h3,h4⟩ := hb
  exact ⟨m-p,n-q, by simp [h1,h3]; ring, by simp [h2,h4]; ring⟩

theorem InLattice.add {w a b : Point} (ha : InLattice w a) (hb : InLattice w b) :
    InLattice w (a+b) := by
  obtain ⟨m,n,h1,h2⟩ := ha
  obtain ⟨p,q,h3,h4⟩ := hb
  exact ⟨m+p,n+q, by simp [h1,h3]; ring, by simp [h2,h4]; ring⟩

theorem shift_iff {w v : Point} (hv : InLattice w v) (a x : Point) :
    InLattice w (x+v-a) ↔ InLattice w (x-a) := by
  rw [add_sub_right_comm]
  exact ⟨fun h => by simpa using h.sub hv,fun h => h.add hv⟩

private theorem split (E : Finset Point) (p : Point → Prop) [DecidablePred p] {w : Point}
    (inv : ∀ x, p (x+w) ↔ p x) :
    deficit (E.filter p) w + deficit (E.filter fun x => ¬p x) w = deficit E w := by
  have eq (q : Point → Prop) [DecidablePred q] (h : ∀ x, q (x+w) ↔ q x) :
      (E.filter q).filter (fun x => x+w ∉ E.filter q) =
        (E.filter (fun x => x+w ∉ E)).filter q := by
    ext x
    simp only [mem_filter,h]
    tauto
  unfold deficit
  rw [eq p inv, eq (fun x => ¬p x) (fun x => not_congr (inv x))]
  exact card_filter_add_card_filter_not _

private theorem separated_cost (a b c d : ℕ) (pa : 0 < a) (pb : 0 < b)
    (sum : 6 ≤ a+b) (x : 4*a ≤ c^2) (y : 4*b ≤ d^2) : 7 ≤ c+d := by
  have c2 : 2 ≤ c := by
    by_contra! h
    have := Nat.pow_le_pow_left (show c ≤ 1 by omega) 2
    omega
  have d2 : 2 ≤ d := by
    by_contra! h
    have := Nat.pow_le_pow_left (show d ≤ 1 by omega) 2
    omega
  by_contra! h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le c2
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le d2
  have := Nat.pow_le_pow_left (show u+v ≤ 2 by omega) 2
  nlinarith

theorem same_coset {E : Finset Point} {w : Point} (hv : 6 ≤ E.card)
    (hw : w ≠ 0) (short : D E w ≤ 6) {x y : Point} (hx : x ∈ E) (hy : y ∈ E) :
    InLattice w (x-y) := by
  let p (z : Point) := InLattice w (z-y)
  have self : p y := by unfold p; rw [sub_self]; exact ⟨0,0,by simp,by simp⟩
  by_contra miss
  let A := E.filter p
  let B := E.filter fun z => ¬p z
  have a : 0 < A.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,self⟩⟩
  have b : 0 < B.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,miss⟩⟩
  have size : A.card+B.card = E.card := card_filter_add_card_filter_not _
  have w1 : InLattice w w := ⟨1,0,by simp,by simp⟩
  have w2 : InLattice w (turn w) := ⟨0,1,by simp [turn],by simp [turn]⟩
  have total : D A w + D B w = D E w := by
    have r : deficit A w + deficit B w = deficit E w := split E p (shift_iff w1 y)
    have c : deficit A (turn w) + deficit B (turn w) = deficit E (turn w) :=
      split E p (shift_iff w2 y)
    change deficit A w + deficit A (turn w) + (deficit B w + deficit B (turn w)) =
      deficit E w + deficit E (turn w)
    omega
  have := separated_cost _ _ _ _ a b (by omega) (line_bound A hw) (line_bound B hw)
  omega

theorem unit_step {E : Finset Point} {w : Point} (hv : 6 ≤ E.card)
    (hw : w ≠ 0) (short : D E w ≤ 6) : ∃ x ∈ E, x+w ∈ E := by
  by_contra! bad
  have eq : deficit E w = E.card := by
    unfold deficit
    rw [filter_true_of_mem bad]
  have pos := last_point (E := E) (card_pos.mp (by omega)) (turn_ne hw)
  change deficit E w + deficit E (turn w) ≤ 6 at short
  omega

def UnitDir (w z : Point) : Prop := z = w ∨ z = -w ∨ z = turn w ∨ z = -turn w

private theorem norm_mul {w z : Point} {m n : ℤ}
    (p : z.1 = m*w.1 - n*w.2) (q : z.2 = m*w.2 + n*w.1) :
    proj z z = ((m^2+n^2 : ℤ) : ℝ) * proj w w := by
  simp [proj,p,q]
  ring

private theorem le_norm {w z : Point} (nz : z ≠ 0) (h : InLattice w z) :
    proj w w ≤ proj z z := by
  obtain ⟨m,n,p,q⟩ := h
  have pos : 0 < m^2+n^2 := by
    by_contra! bad
    have m0 := sq_eq_zero_iff.mp (show m^2=0 by nlinarith [sq_nonneg m,sq_nonneg n])
    have n0 := sq_eq_zero_iff.mp (show n^2=0 by nlinarith [sq_nonneg m,sq_nonneg n])
    exact nz (Prod.ext (by simpa [m0,n0] using p) (by simpa [m0,n0] using q))
  have bound : (1 : ℝ) ≤ ((m^2+n^2 : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ m^2+n^2 by omega)
  rw [norm_mul p q]
  exact le_mul_of_one_le_left (by unfold proj; nlinarith [sq_nonneg w.1,sq_nonneg w.2]) bound

theorem directions {E : Finset Point} {w z : Point} (hv : 6 ≤ E.card)
    (hw : w ≠ 0) (hz : z ≠ 0) (sw : D E w ≤ 6) (sz : D E z ≤ 6) : UnitDir w z := by
  have inc {u v : Point} (nu : u ≠ 0) (nv : v ≠ 0) (su : D E u ≤ 6) (sv : D E v ≤ 6) :
      InLattice u v := by
    obtain ⟨x,hx,hy⟩ := unit_step hv nv sv
    simpa using same_coset hv nu su hy hx
  have h := inc hw hz sw sz
  have eq := le_antisymm (le_norm hw (inc hz hw sz sw)) (le_norm hz h)
  obtain ⟨m,n,p,q⟩ := h
  rw [norm_mul p q] at eq
  have one : ((m^2+n^2 : ℤ) : ℝ) = 1 :=
    mul_right_cancel₀ (positive hw).ne' (by rw [eq,one_mul])
  have sum : m^2+n^2 = 1 := by exact_mod_cast one
  have u : m = 0 ∨ m = 1 ∨ m = -1 := by
    have : -1 ≤ m ∧ m ≤ 1 := by constructor <;> nlinarith [sq_nonneg n]
    omega
  have v : n = 0 ∨ n = 1 ∨ n = -1 := by
    have : -1 ≤ n ∧ n ≤ 1 := by constructor <;> nlinarith [sq_nonneg m]
    omega
  rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;>
    norm_num at sum <;> norm_num [UnitDir, Prod.ext_iff, turn,p,q]

#print axioms same_coset
#print axioms directions
end
end Triangles16.Hand.Grid
