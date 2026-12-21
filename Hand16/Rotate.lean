import Hand16.HitsRotate
import Hand16.GridCentres

/-! Equation (6) in the parity proof. -/
namespace Triangles16.Hand
open Finset

theorem mixed_three (U V C : Finset Point) (le : U.card ≤ V.card)
    (hv : 7 ≤ V.card) (hc : C.card = 3) :
    mixed U V C + 10 ≤ 3 * (U.card + V.card) := by
  have bound := three_centres V C (fun a => U.card + V.card - weight U V a)
    hv hc (fun _ _ _ _ ne => pair_deficit U V ne)
  have total := deficit_total U V C le
  rw [hc] at total
  exact (Nat.add_le_add_left bound _).trans_eq total

theorem mixed_four (U V C : Finset Point) (le : U.card ≤ V.card)
    (hv : 6 ≤ V.card) (hc : C.card = 4) :
    mixed U V C + 14 ≤ 4 * (U.card + V.card) := by
  have bound := four_centres V C (fun a => U.card + V.card - weight U V a)
    hv hc (fun _ _ _ _ ne => pair_deficit U V ne)
  have total := deficit_total U V C le
  rw [hc] at total
  exact (Nat.add_le_add_left bound _).trans_eq total

#print axioms mixed_three
#print axioms mixed_four
end Triangles16.Hand
