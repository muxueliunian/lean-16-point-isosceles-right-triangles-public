import Triangles16.Rotation
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The ordered hypotenuse formula (1) of the parity proof. -/
namespace Triangles16.Hand
open Finset
noncomputable section
open scoped Classical

/-- The point (x + i y)/(1+i). -/
def center (x y : Point) : Point :=
  ((x.1 + y.1 + x.2 - y.2) / 2, (x.2 + y.2 + y.1 - x.1) / 2)

def weight (U V : Finset Point) (a : Point) : ℕ :=
  ((U ×ˢ V).filter (fun p => center p.1 p.2 = a)).card +
  ((V ×ˢ U).filter (fun p => center p.1 p.2 = a)).card

def mixed (U V C : Finset Point) : ℕ := ∑ a ∈ C, weight U V a

theorem center_eq_iff {x y a : Point} : center x y = a ↔ quarter a x = y := by
  constructor <;> intro h
  · have e := congrArg Prod.fst h
    have f := congrArg Prod.snd h
    simp only [center] at e f
    apply Prod.ext <;> simp only [quarter] <;> linarith only [e,f]
  · have e := congrArg Prod.fst h
    have f := congrArg Prod.snd h
    simp only [quarter] at e f
    apply Prod.ext <;> simp only [center] <;> linarith only [e,f]

@[simp] theorem quarter_center_left (x y : Point) : quarter (center x y) x = y :=
  center_eq_iff.mp rfl

@[simp] theorem center_diagonal (x y : Point) :
    center (center x y) (center y x) = y := by
  apply Prod.ext <;> simp only [center] <;> ring

theorem center_ne_swap {x y : Point} (h : x ≠ y) : center x y ≠ center y x := by
  intro eq
  apply h
  have e := center_diagonal x y
  have f := center_diagonal y x
  rw [eq] at e f
  exact f.symm.trans e

theorem weight_comm (U V : Finset Point) (a : Point) : weight U V a = weight V U a :=
  Nat.add_comm _ _

theorem mixed_comm (U V C : Finset Point) : mixed U V C = mixed V U C :=
  sum_congr rfl fun a _ => weight_comm U V a

#print axioms center_eq_iff
#print axioms center_diagonal
end
end Triangles16.Hand
