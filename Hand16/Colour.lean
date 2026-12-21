import Hand16.Hits
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Sections 1 and 2. The points themselves stay in the real plane. Auxiliary
rational coordinates commute with all quarter-turns, even at points outside
the set. Only points within the current set need integral labels. -/

namespace Triangles16.Hand
open Finset
noncomputable section

namespace Colour

/-- A labelling of the whole plane with integral values on S. -/
structure Chart (S : Finset Point) where
  X : Point → ℚ
  Y : Point → ℚ
  x : Point → ℤ
  y : Point → ℤ
  rot : ∀ a b, X (quarter a b) = X a - (Y b - Y a) ∧
    Y (quarter a b) = Y a + (X b - X a)
  fx : ∀ p ∈ S, X p = (x p : ℚ)
  fy : ∀ p ∈ S, Y p = (y p : ℚ)

variable {S B : Finset Point} {a b c u v : Point}

def Chart.col (g : Chart S) (p : Point) : Bool :=
  decide ((g.x p + g.y p) % 2 = 0)

def Chart.energy (g : Chart S) (u v : Point) : ℤ :=
  (g.x u - g.x v)^2 + (g.y u - g.y v)^2

theorem Chart.rot_int (g : Chart S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (rot : quarter a b = c) :
    g.x c = g.x a - (g.y b - g.y a) ∧ g.y c = g.y a + (g.x b - g.x a) := by
  have r := g.rot a b
  rw [rot, g.fx _ hc, g.fy _ hc, g.fx _ ha, g.fy _ ha, g.fx _ hb, g.fy _ hb] at r
  exact_mod_cast r

theorem Chart.rule (g : Chart S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (t : Apex a b c) :
    g.col b = g.col c ∧ (g.col a ≠ g.col b → g.y b % 2 ≠ g.y c % 2) := by
  simp only [col, ne_eq, decide_eq_decide]
  rcases apex_quarter t with h | h
  · obtain ⟨h₁,h₂⟩ := g.rot_int ha hb hc h
    omega
  · obtain ⟨h₁,h₂⟩ := g.rot_int ha hc hb h
    omega

/-- Both diagonal endpoints have rational coordinates summing to an integer. -/
def Chart.shade (g : Chart S) (p : Point) : Bool := by
  classical
  exact decide (∃ n : ℤ, g.X p + g.Y p = ((2 * n : ℤ) : ℚ))

theorem Chart.shade_center (g : Chart S) (hu : u ∈ S) (hv : v ∈ S) :
    g.shade (center u v) = true ↔ (g.x v + g.y u) % 2 = 0 := by
  classical
  have h := (g.rot (center u v) u).1
  rw [quarter_center_left] at h
  have sum : g.X (center u v) + g.Y (center u v) = ((g.x v + g.y u : ℤ) : ℚ) := by
    rw [Int.cast_add, ← g.fx _ hv, ← g.fy _ hu]
    linarith only [h]
  unfold shade
  rw [decide_eq_true_eq, sum]
  constructor
  · rintro ⟨n,hn⟩
    have : g.x v + g.y u = 2*n := by exact_mod_cast hn
    omega
  · intro e
    refine ⟨(g.x v + g.y u) / 2, ?_⟩
    exact_mod_cast (show g.x v + g.y u = 2 * ((g.x v + g.y u) / 2) by omega)

theorem Chart.shade_ne (g : Chart S) (hu : u ∈ S) (hv : v ∈ S)
    (diff : g.col u ≠ g.col v) : g.shade (center u v) ≠ g.shade (center v u) := by
  have h := g.shade_center hu hv
  have j := g.shade_center hv hu
  simp only [col, ne_eq, decide_eq_decide] at diff
  intro eq
  rw [eq] at h
  have := h.symm.trans j
  omega

/-- Translate by the label of o and divide by 1+i on a monochromatic part B. -/
def Chart.halve (g : Chart S) (sub : B ⊆ S) (o : Point) (ho : o ∈ B)
    (same : ∀ p ∈ B, g.col p = g.col o) : Chart B where
  X p := (g.X p - g.X o + (g.Y p - g.Y o)) / 2
  Y p := (g.Y p - g.Y o - (g.X p - g.X o)) / 2
  x p := (g.x p - g.x o + (g.y p - g.y o)) / 2
  y p := (g.y p - g.y o - (g.x p - g.x o)) / 2
  rot a b := by
    rw [(g.rot a b).1, (g.rot a b).2]
    constructor <;> ring
  fx p hp := by
    have h := same p hp
    simp only [col, decide_eq_decide] at h
    rw [g.fx _ (sub hp), g.fy _ (sub hp), g.fx _ (sub ho), g.fy _ (sub ho), div_eq_iff (by norm_num)]
    exact_mod_cast (show g.x p - g.x o + (g.y p - g.y o) =
      (g.x p - g.x o + (g.y p - g.y o)) / 2 * 2 by omega)
  fy p hp := by
    have h := same p hp
    simp only [col, decide_eq_decide] at h
    rw [g.fx _ (sub hp), g.fy _ (sub hp), g.fx _ (sub ho), g.fy _ (sub ho), div_eq_iff (by norm_num)]
    exact_mod_cast (show g.y p - g.y o - (g.x p - g.x o) =
      (g.y p - g.y o - (g.x p - g.x o)) / 2 * 2 by omega)

theorem Chart.half_energy (g : Chart S) (hu : u ∈ S) (hv : v ∈ S)
    (same : ∀ p ∈ S, g.col p = g.col u) :
    2 * (g.halve (Subset.refl S) u hu same).energy u v = g.energy u v := by
  let f := g.halve (Subset.refl S) u hu same
  have halves (p : Point) (hp : p ∈ S) :
      2 * f.x p = g.x p - g.x u + (g.y p - g.y u) ∧
      2 * f.y p = g.y p - g.y u - (g.x p - g.x u) := by
    have h := same p hp
    simp only [col, decide_eq_decide] at h
    dsimp only [f, halve]
    omega
  change 2 * f.energy u v = g.energy u v
  have h : 4 * f.energy u v = 2 * g.energy u v := by
    calc
      4 * f.energy u v = (2 * f.x u - 2 * f.x v)^2 + (2 * f.y u - 2 * f.y v)^2 := by
        unfold energy
        ring
      _ = 2 * g.energy u v := by
        rw [(halves u hu).1, (halves u hu).2, (halves v hv).1, (halves v hv).2]
        unfold energy
        ring
  omega

private theorem separate {u v : Point} (hne : u ≠ v) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, L u.1 ≠ L v.1 ∨ L u.2 ≠ L v.2 := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  by_contra h
  apply hne
  apply Prod.ext
  · apply B.repr.injective
    apply Finsupp.ext
    intro i
    by_contra hne'
    exact h ⟨B.coord i, Or.inl hne'⟩
  · apply B.repr.injective
    apply Finsupp.ext
    intro i
    by_contra hne'
    exact h ⟨B.coord i, Or.inr hne'⟩

private theorem clear_denominators (S : Finset ℚ) :
    ∃ (n : ℕ) (z : ℚ → ℤ), 0 < n ∧ ∀ q ∈ S, (z q : ℚ) = (n : ℚ) * q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, by decide, by simp⟩
  | @insert q S _ ih =>
    obtain ⟨n, z, hn, hz⟩ := ih
    refine ⟨n * q.den, fun r => if r = q then (n : ℤ) * q.num else (q.den : ℤ) * z r,
      Nat.mul_pos hn q.den_pos, ?_⟩
    intro r hr
    by_cases eq : r = q
    · subst r
      simp only [ite_true, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
        mul_assoc, Rat.den_mul_eq_num]
    · simp only [if_neg eq, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
        hz r ((Finset.mem_insert.mp hr).resolve_left eq)]
      ring

private theorem initial (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ g : Chart S, 0 < g.energy u v := by
  obtain ⟨L, hL⟩ := separate hne
  obtain ⟨n, z, hn, hz⟩ := clear_denominators
    (S.image (fun p => L p.1) ∪ S.image (fun p => L p.2))
  let g : Chart S := {
    X := fun p => (n : ℚ) * L p.1
    Y := fun p => (n : ℚ) * L p.2
    x := fun p => z (L p.1)
    y := fun p => z (L p.2)
    rot := fun a b => by simp [quarter, mul_add, mul_sub]
    fx := fun p hp => (hz _ (mem_union_left _ (mem_image_of_mem (fun q : Point => L q.1) hp))).symm
    fy := fun p hp => (hz _ (mem_union_right _ (mem_image_of_mem (fun q : Point => L q.2) hp))).symm
  }
  refine ⟨g, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold Chart.energy
  rcases hL with dx | dy
  · have h : g.x u ≠ g.x v := by
      intro e
      apply dx
      apply mul_left_cancel₀ hn'
      change g.X u = g.X v
      rw [g.fx _ hu, g.fx _ hv, e]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  · have h : g.y u ≠ g.y v := by
      intro e
      apply dy
      apply mul_left_cancel₀ hn'
      change g.Y u = g.Y v
      rw [g.fy _ hu, g.fy _ hv, e]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-- A positive minimum separation between the labels of u and v prevents a
further division by 1+i. Thus both colours occur. -/
theorem primitive (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ g : Chart S, ∃ w ∈ S, g.col u ≠ g.col w := by
  classical
  let good (n : ℕ) := ∃ g : Chart S, 0 < g.energy u v ∧ (g.energy u v).toNat = n
  have ex : ∃ n, good n := by
    obtain ⟨g, hpos⟩ := initial hu hv hne
    exact ⟨_, g, hpos, rfl⟩
  obtain ⟨g, hpos, he⟩ := Nat.find_spec ex
  refine ⟨g, ?_⟩
  by_contra bad
  have same (p) (hp : p ∈ S) : g.col p = g.col u := by
    by_contra h
    exact bad ⟨p, hp, Ne.symm h⟩
  let f := g.halve (Subset.refl S) u hu same
  have h : 2 * f.energy u v = g.energy u v := g.half_energy hu hv same
  have bound : Nat.find ex ≤ (f.energy u v).toNat :=
    Nat.find_min' ex ⟨f, by omega, rfl⟩
  omega

/-- The second colour digit of a pair of legs ending in B. -/
theorem Chart.halve_diff (g : Chart S) (sub : B ⊆ S) (o : Point) (ho : o ∈ B)
    (same : ∀ p ∈ B, g.col p = g.col o)
    (ha : a ∈ S) (hb : b ∈ B) (hc : c ∈ B) (t : Apex a b c)
    (opp : g.col a ≠ g.col b) :
    (g.halve sub o ho same).col b ≠ (g.halve sub o ho same).col c := by
  have d := (g.rule ha (sub hb) (sub hc) t).2 opp
  let f := g.halve sub o ho same
  have digit (p) (hp : p ∈ B) : f.x p + f.y p = g.y p - g.y o := by
    have parity := same p hp
    simp only [col, decide_eq_decide] at parity
    dsimp only [f, halve]
    omega
  change f.col b ≠ f.col c
  intro eq
  unfold col at eq
  rw [decide_eq_decide, digit b hb, digit c hc] at eq
  omega

end Colour

/-- A nontrivial, ordered colour partition. The last field retains the
labels so that the same construction can be applied on either part. -/
structure Split (S U V : Finset Point) : Prop where
  disj : Disjoint U V
  union : U ∪ V = S
  left : U.Nonempty
  right : V.Nonempty
  le : U.card ≤ V.card
  labels : ∃ g : Colour.Chart S, ∀ x ∈ U, ∀ y ∈ V, g.col x ≠ g.col y

variable {S U V : Finset Point} {a b c : Point}

private theorem split_of_chart (g : Colour.Chart S) {u v : Point}
    (hu : u ∈ S) (hv : v ∈ S) (hne : g.col u ≠ g.col v) :
    ∃ U V, Split S U V ∧ ∀ x ∈ U, ∀ y ∈ V, g.col x ≠ g.col y := by
  let A := S.filter fun p => g.col p = g.col u
  let B := S.filter fun p => g.col p ≠ g.col u
  have ha : A.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  have hb : B.Nonempty := ⟨v, mem_filter.mpr ⟨hv, hne.symm⟩⟩
  have disj : Disjoint A B :=
    disjoint_left.mpr fun _ hp hq => (mem_filter.mp hq).2 (mem_filter.mp hp).2
  have all : A ∪ B = S := by
    ext p
    by_cases h : g.col p = g.col u <;> simp [A, B, h]
  have diff (x) (hx : x ∈ A) (y) (hy : y ∈ B) : g.col x ≠ g.col y :=
    fun eq => (mem_filter.mp hy).2 (eq.symm.trans (mem_filter.mp hx).2)
  rcases le_total A.card B.card with h | h
  · exact ⟨A, B, ⟨disj, all, ha, hb, h, g, diff⟩, diff⟩
  have flip (x) (hx : x ∈ B) (y) (hy : y ∈ A) : g.col x ≠ g.col y :=
    (diff y hy x hx).symm
  exact ⟨B, A, ⟨disj.symm, (union_comm B A).trans all, hb, ha, h, g, flip⟩, flip⟩

theorem exists_split (S : Finset Point) (size : 2 ≤ S.card) : ∃ U V, Split S U V := by
  obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp size
  obtain ⟨g, w, hw, diff⟩ := Colour.primitive hu hv ne
  obtain ⟨U, V, split, _⟩ := split_of_chart g hu hw diff
  exact ⟨U, V, split⟩

namespace Split

theorem size (h : Split S U V) : U.card + V.card = S.card :=
  (card_union_of_disjoint h.disj).symm.trans (congrArg card h.union)

theorem sub_left (h : Split S U V) : U ⊆ S :=
  fun _ hx => h.union ▸ mem_union_left V hx

theorem sub_right (h : Split S U V) : V ⊆ S :=
  fun _ hx => h.union ▸ mem_union_right U hx

theorem cover (h : Split S U V) {p : Point} (hp : p ∈ S) : p ∈ U ∨ p ∈ V :=
  mem_union.mp (h.union.symm ▸ hp)

theorem same (h : Split S U V) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (t : Apex a b c) : (b ∈ U ∧ c ∈ U) ∨ (b ∈ V ∧ c ∈ V) := by
  obtain ⟨g, diff⟩ := h.labels
  have eq := (g.rule ha hb hc t).1
  rcases h.cover hb with x | x <;> rcases h.cover hc with y | y
  · exact .inl ⟨x, y⟩
  · exact (diff _ x _ y eq).elim
  · exact (diff _ y _ x eq.symm).elim
  · exact .inr ⟨x, y⟩

/-- A bipartition of all opposite diagonal endpoints, without restricting
the possible centres to another finite set. -/
theorem centres (h : Split S U V) :
    ∃ f : Point → Bool, ∀ x ∈ U, ∀ y ∈ V, f (center x y) ≠ f (center y x) := by
  obtain ⟨g, diff⟩ := h.labels
  exact ⟨g.shade, fun x hx y hy =>
    g.shade_ne (h.sub_left hx) (h.sub_right hy) (diff x hx y hy)⟩

private theorem bool_eq {i j k : Bool} (a : i ≠ k) (b : j ≠ k) : i = j := by
  cases i <;> cases j <;> cases k <;> simp_all

private theorem child {B C : Finset Point} (g : Colour.Chart S)
    (sub : B ⊆ S) (other : C ⊆ S) (ext : C.Nonempty)
    (diff : ∀ b ∈ B, ∀ c ∈ C, g.col b ≠ g.col c) (size : 2 ≤ B.card) :
    ∃ L R, Split B L R ∧ ∀ a ∈ C, ∀ b ∈ B, ∀ c ∈ B, Apex a b c →
      (b ∈ L ∧ c ∈ R) ∨ (b ∈ R ∧ c ∈ L) := by
  obtain ⟨o, ho, _⟩ := one_lt_card.mp size
  obtain ⟨w, hw⟩ := ext
  have same (p) (hp : p ∈ B) : g.col p = g.col o :=
    bool_eq (diff p hp w hw) (diff o ho w hw)
  let f := g.halve sub o ho same
  have separate (x) (hx : x ∈ C) (y) (hy : y ∈ B) (z) (hz : z ∈ B) (t : Apex x y z) :
      f.col y ≠ f.col z :=
    g.halve_diff sub o ho same (other hx) hy hz t (diff y hy x hx).symm
  by_cases active : ∃ x ∈ B, ∃ y ∈ B, f.col x ≠ f.col y
  · obtain ⟨x, hx, y, hy, ne⟩ := active
    obtain ⟨L, R, cut, unlike⟩ := split_of_chart f hx hy ne
    refine ⟨L, R, cut, ?_⟩
    intro a ha b hb c hc t
    have mixed := separate a ha b hb c hc t
    rcases cut.cover hb with l | l <;> rcases cut.cover hc with r | r
    · obtain ⟨v, hv⟩ := cut.right
      exact (mixed (bool_eq (unlike b l v hv) (unlike c r v hv))).elim
    · exact .inl ⟨l, r⟩
    · exact .inr ⟨l, r⟩
    · obtain ⟨u, hu⟩ := cut.left
      exact (mixed (bool_eq (unlike u hu b l).symm (unlike u hu c r).symm)).elim
  obtain ⟨L, R, cut⟩ := exists_split B size
  refine ⟨L, R, cut, ?_⟩
  intro a ha b hb c hc t
  exact (active ⟨b, hb, c, hc, separate a ha b hb c hc t⟩).elim

theorem child_left (h : Split S U V) (size : 2 ≤ U.card) :
    ∃ L R, Split U L R ∧ ∀ a ∈ V, ∀ b ∈ U, ∀ c ∈ U, Apex a b c →
      (b ∈ L ∧ c ∈ R) ∨ (b ∈ R ∧ c ∈ L) := by
  obtain ⟨g, diff⟩ := h.labels
  exact child g h.sub_left h.sub_right h.right diff size

theorem child_right (h : Split S U V) (size : 2 ≤ V.card) :
    ∃ L R, Split V L R ∧ ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ V, Apex a b c →
      (b ∈ L ∧ c ∈ R) ∨ (b ∈ R ∧ c ∈ L) := by
  obtain ⟨g, diff⟩ := h.labels
  exact child g h.sub_right h.sub_left h.left (fun x hx y hy => (diff y hy x hx).symm) size

end Split

#print axioms exists_split
#print axioms Split.same
#print axioms Split.centres
#print axioms Split.child_left
#print axioms Split.child_right
end
end Triangles16.Hand
