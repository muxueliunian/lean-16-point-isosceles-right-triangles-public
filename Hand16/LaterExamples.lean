import Hand16.Profiles
/-! The fixed seven-, eight- and nine-point profiles from §4. -/
namespace Triangles16.Hand
open Finset
set_option maxHeartbeats 5000000

theorem bills_upto {L : Shape} {C : Cloud} (s : Apart (plane L) C) (n : ℕ) (w : List ℕ)
    (size : n+C.card ≤ 16)
    (chk : ∀ i : Fin (17-n), bill L (w.getD i.val 0) i.val ≤ cap n i.val) :
    total (plane L) C ≤ cap n C.card :=
  (bill_bound s _).trans (chk ⟨C.card,by omega⟩)

theorem P7_bound (C : Cloud) (s : Apart (plane P7) C) (size : 7+C.card ≤ 16) :
    total (plane P7) C ≤ cap 7 C.card :=
  bills_upto s 7 [5,5,3,3,2,2,1,1,1,1] size (by decide +kernel)

theorem L7_bound (C : Cloud) (s : Apart (plane L7) C) (size : 7+C.card ≤ 16) :
    total (plane L7) C ≤ cap 7 C.card :=
  bills_upto s 7 [4,4,4,4,1,1,1,1,1,1,1,1] size (by decide +kernel)

theorem B8_bound (C : Cloud) (s : Apart (plane B8) C) (size : 8+C.card ≤ 16) :
    total (plane B8) C ≤ cap 8 C.card :=
  bills_upto s 8 [6,6,3,3,3,3,2,2,1,1,1,1] size (by decide +kernel)

theorem D8_bound (C : Cloud) (s : Apart (plane D8) C) (size : 8+C.card ≤ 16) :
    total (plane D8) C ≤ cap 8 C.card :=
  bills_upto s 8 [6,5,5,4,2,2,2,2,1,1,1,1] size (by decide +kernel)

theorem N9_bound (C : Cloud) (s : Apart (plane N9) C) (size : 9+C.card ≤ 16) :
    total (plane N9) C ≤ cap 9 C.card :=
  bills_upto s 9 [6,6,6,6,2,2,2,2,2,2,2,2] size (by decide +kernel)

theorem L7_eight (C : Cloud) (s : Apart (plane L7) C) (k : C.card = 8) :
    total (plane L7) C ≤ 36 := by
  apply (bill_bound s 1).trans
  rw [k]
  decide +kernel

#print axioms P7_bound
#print axioms L7_bound
#print axioms B8_bound
#print axioms D8_bound
#print axioms N9_bound
end Triangles16.Hand
