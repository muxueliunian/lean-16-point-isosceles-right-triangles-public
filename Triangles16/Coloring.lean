import Triangles16.Rotation
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
两层标色只用于分组，允许不同的实点得到相同的整数标号。
取一个有理线性泛函区分指定的两点，统一清分母后保留四分之一转的关系。
在所有这样的整数标号中，最小化这两点的正平方距离，保证第一层有两种颜色。
-/

namespace Triangles16

namespace Coloring

/-- 用两列整数记录正向四分之一转关系。 -/
private def Compatible (P : Finset Point) (X Y : Point → ℤ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, quarter a b = c →
    X c = X a - (Y b - Y a) ∧ Y c = Y a + (X b - X a)

private def energy (u v : Point) (X Y : Point → ℤ) : ℤ :=
  (X u - X v)^2 + (Y u - Y v)^2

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

private theorem initial (P : Finset Point) {u v : Point}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) :
    ∃ X Y, Compatible P X Y ∧ 0 < energy u v X Y := by
  obtain ⟨L, hL⟩ := separate hne
  obtain ⟨n, z, hn, hz⟩ := clear_denominators
    (P.image (fun p => L p.1) ∪ P.image (fun p => L p.2))
  let X (p : Point) := z (L p.1)
  let Y (p : Point) := z (L p.2)
  have hx (p : Point) (hp : p ∈ P) : (X p : ℚ) = (n : ℚ) * L p.1 :=
    hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Point => L p.1) hp))
  have hy (p : Point) (hp : p ∈ P) : (Y p : ℚ) = (n : ℚ) * L p.2 :=
    hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p : Point => L p.2) hp))
  refine ⟨X, Y, ?_, ?_⟩
  · intro a ha b hb c hc h
    subst c
    constructor
    · apply Int.cast_injective (α := ℚ)
      rw [Int.cast_sub, Int.cast_sub, hx _ hc, hx _ ha, hy _ hb, hy _ ha]
      simp only [quarter, map_sub, mul_sub]
    · apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, Int.cast_sub, hy _ hc, hy _ ha, hx _ hb, hx _ ha]
      simp only [quarter, map_add, map_sub, mul_add, mul_sub]
  · have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    unfold energy
    rcases hL with dx | dy
    · have h : X u ≠ X v := by
        intro e
        apply dx
        apply mul_left_cancel₀ hn'
        rw [← hx _ hu, ← hx _ hv, e]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    · have h : Y u ≠ Y v := by
        intro e
        apply dy
        apply mul_left_cancel₀ hn'
        rw [← hy _ hu, ← hy _ hv, e]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-- 若所有点的第一层颜色相同，平移后做半和、半差变换可将平方距离减半。 -/
private theorem halve {P : Finset Point} {u v : Point} {X Y : Point → ℤ}
    (hu : u ∈ P) (hv : v ∈ P) (hcomp : Compatible P X Y)
    (hsame : ∀ p ∈ P, (X p + Y p) % 2 = (X u + Y u) % 2) :
    ∃ X' Y', Compatible P X' Y' ∧ 2 * energy u v X' Y' = energy u v X Y := by
  let X' (p : Point) := (X p - X u + (Y p - Y u)) / 2
  let Y' (p : Point) := (Y p - Y u - (X p - X u)) / 2
  have hx (p : Point) (hp : p ∈ P) : 2 * X' p = X p - X u + (Y p - Y u) := by
    have := hsame p hp
    dsimp only [X']
    omega
  have hy (p : Point) (hp : p ∈ P) : 2 * Y' p = Y p - Y u - (X p - X u) := by
    have := hsame p hp
    dsimp only [Y']
    omega
  refine ⟨X', Y', ?_, ?_⟩
  · intro a ha b hb c hc h
    obtain ⟨h1,h2⟩ := hcomp a ha b hb c hc h
    have xa := hx a ha
    have xb := hx b hb
    have xc := hx c hc
    have ya := hy a ha
    have yb := hy b hb
    have yc := hy c hc
    constructor <;> omega
  · have h : 4 * energy u v X' Y' = 2 * energy u v X Y := by
      calc
        4 * energy u v X' Y' =
            (2 * X' u - 2 * X' v)^2 + (2 * Y' u - 2 * Y' v)^2 := by unfold energy; ring
        _ = 2 * energy u v X Y := by
          rw [hx u hu, hx v hv, hy u hu, hy v hv]
          unfold energy
          ring
    omega

private def outer (X Y : Point → ℤ) (p : Point) : Bool :=
  decide ((X p + Y p) % 2 = 0)

private def inner (X : Point → ℤ) (p : Point) : Bool :=
  decide (X p % 2 = 0)

/-- 能区分 u、v 的标号取最小正能量后，第一层不可能恒定。 -/
private theorem nonconstant (P : Finset Point) {u v : Point}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) :
    ∃ X Y, Compatible P X Y ∧ ∃ w ∈ P, outer X Y u ≠ outer X Y w := by
  classical
  let good (n : ℕ) := ∃ X Y, Compatible P X Y ∧ 0 < energy u v X Y ∧
      (energy u v X Y).toNat = n
  have ex : ∃ n, good n := by
    obtain ⟨X, Y, hc, hpos⟩ := initial P hu hv hne
    exact ⟨_, X, Y, hc, hpos, rfl⟩
  obtain ⟨X, Y, hc, hpos, he⟩ := Nat.find_spec ex
  refine ⟨X, Y, hc, ?_⟩
  by_contra h
  have hsame (p : Point) (hp : p ∈ P) : (X p + Y p) % 2 = (X u + Y u) % 2 := by
    have e : outer X Y u = outer X Y p := by
      by_contra ne
      exact h ⟨p, hp, ne⟩
    unfold outer at e
    rw [decide_eq_decide] at e
    omega
  obtain ⟨X', Y', hc', he'⟩ := halve hu hv hc hsame
  have bound : Nat.find ex ≤ (energy u v X' Y').toNat :=
    Nat.find_min' ex ⟨X', Y', hc', by omega, rfl⟩
  omega

private theorem quarter_colors {P : Finset Point} {X Y : Point → ℤ}
    (hc : Compatible P X Y) {a b c : Point}
    (ha : a ∈ P) (hb : b ∈ P) (hc' : c ∈ P) (h : quarter a b = c) :
    outer X Y b = outer X Y c ∧ (outer X Y a ≠ outer X Y b → inner X b ≠ inner X c) := by
  obtain ⟨h1,h2⟩ := hc a ha b hb c hc' h
  simp only [outer, inner, ne_eq, decide_eq_decide]
  omega

end Coloring

open Coloring in
/-- 任意至少两点的实平面有限集都有非恒定的第一层标色。
两个锐角点在第一层同色，若直角点异色，则它们在第二层异色。 -/
theorem exists_coloring (P : Finset Point) (hP : 2 ≤ P.card) :
    ∃ f g : Point → Bool, (∃ u ∈ P, ∃ v ∈ P, f u ≠ f v) ∧
      ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Apex a b c →
        f b = f c ∧ (f a ≠ f b → g b ≠ g c) := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hP
  obtain ⟨X, Y, hc, w, hw, diff⟩ := nonconstant P hu hv hne
  refine ⟨outer X Y, inner X, ⟨u, hu, w, hw, diff⟩, ?_⟩
  intro a ha b hb c hc' h
  rcases apex_quarter h with hq | hq
  · exact quarter_colors hc ha hb hc' hq
  · obtain ⟨same, mixed⟩ := quarter_colors hc ha hc' hb hq
    exact ⟨same.symm, fun ne => (mixed (fun e => ne (e.trans same))).symm⟩

#print axioms exists_coloring

end Triangles16
