import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Roots

/-! Section 1. The finitely many basis vectors used by the prescribed
real numbers receive distinct powers of a single integer t. -/
namespace Triangles16.Parity
open Finset Polynomial
open scoped Classical
noncomputable section

namespace Power

/-- A finite family of rational polynomials excludes only finitely many
integers, ignoring identically zero members of the family. -/
theorem avoid_roots (D : Finset ℝ) (P : ℝ → ℚ[X]) :
    ∃ t : ℤ, ∀ x ∈ D, (P x).eval (t : ℚ) = 0 → P x = 0 := by
  let bad := D.biUnion fun x => (P x).roots.toFinset
  have good : ∃ t : ℤ, (t : ℚ) ∉ bad := by
    by_contra h
    have cover (n : ℕ) : (n : ℚ) ∈ bad := by
      have hit : ((n : ℤ) : ℚ) ∈ bad := by_contra fun miss => h ⟨n,miss⟩
      simpa using hit
    have more := card_le_card_of_injOn (s := range (bad.card+1)) (t := bad)
      (fun n : ℕ => (n : ℚ)) (fun n _ => cover n)
      (fun _ _ _ _ e => Nat.cast_injective e)
    rw [card_range] at more
    exact (Nat.not_succ_le_self _ more)
  obtain ⟨t,ht⟩ := good
  refine ⟨t,?_⟩
  intro x hx root
  by_contra ne
  exact ht (mem_biUnion.mpr ⟨x,hx,Multiset.mem_toFinset.mpr ((mem_roots ne).mpr root)⟩)

/-- No two terms occupy the same degree. Reading back a coefficient
therefore recovers exactly the specified coordinate. -/
theorem read_coeff {ι : Type} [Fintype ι] (n : ι → ℕ) (inj : Function.Injective n)
    (c : ι → ℚ) (j : ι) :
    (∑ i, monomial (n i) (c i)).coeff (n j) = c j := by
  rw [finsetSum_coeff,sum_eq_single j]
  · simp
  · intro i _ ne
    simp [coeff_monomial,inj.ne ne]
  · simp

end Power

/-- Choose the values 1,t,t²,... on the relevant basis vectors. A nonzero
input in D yields a nonzero polynomial, so a single t works for all of D. -/
theorem avoid_by_powers (D : Finset ℝ) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ D, L x = 0 → x = 0 := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let I := D.biUnion fun x => (B.repr x).support
  let E := Fintype.equivFin ↥I
  let n (i : ↥I) : ℕ := (E i).val
  have inj : Function.Injective n := fun _ _ h => E.injective (Fin.ext h)
  let P (x : ℝ) : ℚ[X] := ∑ i : ↥I, monomial (n i) (B.repr x i.val)
  obtain ⟨t,good⟩ := Power.avoid_roots D P
  let L : ℝ →ₗ[ℚ] ℚ := ∑ i : ↥I, ((t : ℚ) ^ n i) • B.coord i.val
  have evalL (x : ℝ) : L x = (P x).eval (t : ℚ) := by
    unfold L P
    rw [LinearMap.sum_apply,eval_finsetSum]
    refine sum_congr rfl ?_
    intro i _
    rw [eval_monomial,LinearMap.smul_apply,smul_eq_mul,mul_comm]
    rfl
  refine ⟨L,?_⟩
  intro x hx hit
  have zero := good x hx ((evalL x).symm.trans hit)
  apply B.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro j
  change B.repr x j = 0
  by_contra h
  have mem : j ∈ I := mem_biUnion.mpr ⟨x,hx,Finsupp.mem_support_iff.mpr h⟩
  have c : (P x).coeff (n ⟨j,mem⟩) = B.repr x j :=
    Power.read_coeff n inj (fun i => B.repr x i.val) ⟨j,mem⟩
  rw [zero,coeff_zero] at c
  exact h c.symm

#print axioms Power.avoid_roots
#print axioms Power.read_coeff
#print axioms avoid_by_powers
end
end Triangles16.Parity
