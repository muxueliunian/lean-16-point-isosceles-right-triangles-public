import Hand16.Profiles

/-! Sharp profile bounds used for five and six points. -/
namespace Triangles16.Hand
open Finset
set_option maxHeartbeats 4000000

theorem P5_bound (C : Cloud) (s : Apart (plane P5) C) :
    total (plane P5) C ≤ cap 5 C.card := by
  apply bills s [4,2,2,1,1,1,1] (cap 5) (by decide +kernel)
  intro k h
  change 7 ≤ k at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact le_rfl

theorem cross5_bound (C : Cloud) (s : Apart (plane cross5) C) :
    total (plane cross5) C ≤ cap 5 C.card := by
  apply bills s [2,2,2,2,0,0,0] (cap 5) (by decide +kernel)
  intro k h
  change 7 ≤ k at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact le_rfl

theorem Q6_bound (C : Cloud) (s : Apart (plane Q6) C) :
    total (plane Q6) C ≤ cap 6 C.card := by
  apply bills s [4,3,3,2,1,1,1,1] (cap 6) (by decide +kernel)
  intro k h
  change 8 ≤ k at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact le_rfl

theorem P6_bound (C : Cloud) (s : Apart (plane P6) C) :
    total (plane P6) C ≤ cap 6 C.card := by
  apply bills s [4,4,2,2,2,2,1,1] (cap 6) (by decide +kernel)
  intro k h
  change 8 ≤ k at h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact le_rfl

theorem P5_four (C : Cloud) (s : Apart (plane P5) C) (k : C.card = 4) :
    total (plane P5) C ≤ 15 := by
  apply (bill_bound s 1).trans
  rw [k]
  decide +kernel

theorem cross5_seven (C : Cloud) (s : Apart (plane cross5) C) (k : C.card = 7) :
    total (plane cross5) C ≤ 16 := by
  apply (bill_bound s 0).trans
  rw [k]
  decide +kernel

theorem Q6_six (C : Cloud) (s : Apart (plane Q6) C) (k : C.card = 6) :
    total (plane Q6) C ≤ 25 := by
  apply (bill_bound s 1).trans
  rw [k]
  decide +kernel

#print axioms P5_bound
#print axioms P6_bound
end Triangles16.Hand
