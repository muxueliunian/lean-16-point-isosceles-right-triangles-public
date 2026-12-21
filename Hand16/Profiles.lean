import Hand16.Profile
import Hand16.Match

/-! Use the entries in §4 only as proposed thresholds. The multiplicities and
the maximum score for each number of external centres are checked in Lean. -/
namespace Triangles16.Hand
open Finset
variable {S C : Cloud} {L : Shape}

theorem bills (s : Apart (plane L) C) (w : List ℕ) (g : ℕ → ℕ)
    (chk : ∀ i : Fin (w.length+1), bill L (w.getD i.val 0) i.val ≤ g i.val)
    (tail : ∀ k, w.length ≤ k → g w.length ≤ g k) :
    total (plane L) C ≤ g C.card := by
  by_cases h : w.length ≤ C.card
  · have t := chk ⟨w.length,by omega⟩
    change bill L (w.getD w.length 0) w.length ≤ g w.length at t
    have zero : w.getD w.length 0 = 0 := by simp [List.getD]
    rw [zero] at t
    apply (bill_bound s 0).trans
    rw [show bill L 0 C.card = bill L 0 w.length by simp [bill]]
    exact t.trans (tail _ h)
  exact (bill_bound s _).trans (chk ⟨C.card,by omega⟩)

def nonSq (k : ℕ) := [4,6,7,8].getD k 9

theorem tee_bound (C : Cloud) (s : Apart (plane tee) C) :
    total (plane tee) C ≤ [4,6,7,8].getD C.card 9 := by
  apply bills s [2,2,1,1] nonSq (by decide +kernel)
  intro k h
  change 4 ≤ k at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact le_rfl

theorem zig_bound (C : Cloud) (s : Apart (plane zig) C) :
    total (plane zig) C ≤ [4,6,7,8,8,9].getD C.card 10 := by
  apply bills s [2,2,1,1,1,1] (fun k => [4,6,7,8,8,9].getD k 10) (by decide +kernel)
  intro k h
  change 6 ≤ k at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact le_rfl

theorem zig_four (C : Cloud) (s : Apart (plane zig) C) (k : C.card = 4) :
    total (plane zig) C ≤ 8 := by
  have h := zig_bound C s
  rw [k] at h
  exact h

theorem Q_bound (C : Cloud) (s : Apart (plane Q) C) : total (plane Q) C ≤ cap 4 C.card := by
  apply bills s [4,1,1,1,1] (cap 4) (by decide +kernel)
  intro k h
  change 5 ≤ k at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact le_rfl

theorem tee_eq (C : Cloud) (s : Apart (plane tee) C) (k : C.card = 4)
    (high : 9 ≤ total (plane tee) C) : Fits C Q := by
  have t : bill tee 1 4 ≤ 9 := by decide +kernel
  have d := bill_force s (r := 1) (by decide) (by rw [k]; exact t.trans high)
    (by rw [k]; decide +kernel)
  exact Fits.by_motion d ⟨1,1,0,0,false,2⟩ (by decide +kernel)

#print axioms Q_bound
#print axioms tee_eq
end Triangles16.Hand
