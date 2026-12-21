import Parity16.Rows
import Parity16.Midpoint
import Parity16.Overlap
import Parity16.Gaussian

/-! Sections 7–8. Use the bounds on all choices of centres, the
rotation-overlap calculation and the sum of the three matched pairs. -/
namespace Triangles16.Parity
open Finset Hand
variable {S A B C : Cloud}

private theorem first_six : Prior 7 := by
  intro n k p b size
  exact small n k p (by omega) size

/-- The seventh chosen position of P5 is its last positive one. -/
theorem five_union (fit : Fits A P5) (s : Apart A B) (size : B.card = 7)
    (hi : 18 ≤ total A B) : Fits (A ∪ B) M12 := by
  have t : bill P5 1 7 ≤ 18 := by decide +kernel
  exact force_union fit s size (by decide : 0 < 1) (t.trans hi)
    ⟨1,0,0,0,false,2⟩ (by decide +kernel)

theorem six_union (fit : Fits A P6) (s : Apart A B) (size : B.card = 6)
    (hi : 26 ≤ total A B) : Fits (A ∪ B) N12 := by
  have t : bill P6 2 6 ≤ 26 := by decide +kernel
  exact force_union fit s size (by decide : 0 < 2) (t.trans hi)
    ⟨1,0,0,0,false,2⟩ (by decide +kernel)

theorem exclude_twelve (fits : Fits S M12 ∨ Fits S N12) (s : Side S C)
    (sz : C.card = 4) (a : total C S ≤ 12) (hi : 97 ≤ total C S + total S C) : False := by
  rcases fits with m | n
  · have := M12_bound m s.apart sz
    omega
  have ub := N12_bound n s.apart sz
  have low := N12_tight n s.apart sz (by omega)
  have notSquare : ¬ Fits C Q := by
    intro fit
    rw [fit.score_eq] at low
    exact (by decide : ¬ inside Q ≤ 3) low
  have t := nonsquare_all (s.symm (card_pos.mp (by omega))) sz notSquare
  have avail : ∀ j : Fin 13, [4,6,7,8,9,9].getD j.val 10 ≤ 10 := by decide +kernel
  have u : total C S ≤ 10 := by
    by_cases h : S.card ≤ 12
    · exact t.trans (avail ⟨S.card,by omega⟩)
    rw [show S.card = S.card-6+6 by omega] at t
    exact t
  omega

theorem three_thirteen (s : Side S C) (n : S.card = 13)
    (k : C.card = 3) : total S C ≤ 91 := by
  by_contra! high
  obtain ⟨A,B,h,g⟩ := s.decompose (by omega)
  have r := via_split h g (by omega)
  rw [k] at r
  obtain ⟨a,b⟩ := thirteen_split (h.size.trans n) (card_pos.mpr h.left) h.le
    (show 92 ≤ _ from high.trans_le r)
  obtain ⟨p,q⟩ := part h (by omega)
  rw [a,b] at p q
  change total A B ≤ 27 at p
  change total B A ≤ 35 at q
  have t := eq6_three h b.ge
  have w := mixed_le_X A B C
  rw [k] at w
  rw [n] at t
  rw [total,h.score_eq,g] at high
  omega

theorem four_twelve (s : Side S C) (n : S.card = 12)
    (k : C.card = 4) (u : total C S ≤ 12) (high : 97 ≤ total C S + total S C) :
    False := by
  obtain ⟨A,B,h,g⟩ := s.decompose (by omega)
  have r := via_split h g (by omega)
  rw [k] at r
  have t := eq6_four h (by have := h.size; have := h.le; omega)
  have w := mixed_le_X A B C
  rw [k] at w
  have low : 51 ≤ total A B + total B A := by
    rw [n] at t
    rw [show total S C = score S + gain S C from rfl,h.score_eq,g] at high
    omega
  obtain ⟨p,q⟩ := part h (by omega)
  refine exclude_twelve ?_ s k u high
  rcases twelve_split (h.size.trans n) (card_pos.mpr h.left) h.le (by omega)
      with ⟨a,b⟩ | ⟨a,b⟩
  · rw [b,a] at q
    change total B A ≤ 33 at q
    have full : 18 ≤ total A B := by omega
    rw [← h.union]
    exact .inl (five_union (five_seven h.side_left a b full) h.apart_left b full)
  · rw [← h.union]
    right
    by_cases full : 26 ≤ total A B
    · exact six_union (six_six h.side_left a b full) h.apart_left b full
    have more : 26 ≤ total B A := by omega
    rw [union_comm]
    exact six_union (six_six h.side_right b a more) h.apart_right a more

theorem one_fifteen (s : Side S C) (n : S.card = 15)
    (k : C.card = 1) (high : 97 ≤ total S C) : Fits (C ∪ S) diamond := by
  obtain ⟨A,B,h,g⟩ := s.decompose (by omega)
  have r := via_split h g (by omega)
  rw [k] at r
  obtain ⟨a,b⟩ := fifteen_split (h.size.trans n) (card_pos.mpr h.left) h.le
    (high.trans r)
  obtain ⟨p,q⟩ := part h (by omega)
  rw [a,b] at p q
  change total A B ≤ 37 at p
  change total B A ≤ 46 at q
  have t := mixed_le_centers A B C
  rw [k,a] at t
  rw [total,h.score_eq,g] at high
  have fit := seven_eight_from first_six h.side_left a b (by omega)
  have dc : Disjoint (A ∪ B) C := by rw [h.union]; exact s.apart.1
  rw [union_comm,← h.union]
  exact Parity.close_seven fit b k h.disj dc (by omega)


/-- The only possible primitive configuration at or above the target. -/
theorem primitive_case (P : Shape) (hp : Primitive P)
    (n : P.card = 16) (high : 97 ≤ score (plane P)) : Fits (plane P) diamond := by
  obtain ⟨C,S,h,_⟩ := primitive_split hp
  have sz : (plane P).card = 16 := (plane_card _).trans n
  obtain ⟨l,r⟩ := part h sz.le
  have num := high.trans (split_bound h sz.le)
  rw [h.score_eq] at high
  rcases last_split (h.size.trans sz) (card_pos.mpr h.left) h.le num
      with ⟨k,m⟩|⟨k,m⟩|⟨k,m⟩
  · rw [singleton_side k,zero_add] at high
    rw [← h.union]
    exact one_fifteen h.side_right m k high
  · rw [k,m] at l
    change total C S ≤ 5 at l
    have := three_thirteen h.side_right m k
    omega
  · rw [k,m] at l
    exact (four_twelve h.side_right m k l high).elim

theorem lattice_case (P : Shape) (n : P.card = 16) (high : 97 ≤ score (plane P)) :
    Fits (plane P) diamond := by
  obtain ⟨L,p,e,rep⟩ := normalize P (by omega)
  have t := congrArg Finset.card rep
  rw [card_map,plane_card,plane_card,n] at t
  rw [← score_map e,rep] at high
  rw [← fits_map e,rep]
  exact primitive_case L p t.symm high

#print axioms three_thirteen
#print axioms four_twelve
#print axioms one_fifteen
#print axioms lattice_case
end Triangles16.Parity
