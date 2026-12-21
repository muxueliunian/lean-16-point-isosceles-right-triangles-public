import Parity16.Rows
import Parity16.Profiles
import Parity16.Overlap
import Parity16.Gaussian

/-! Individual calculations in the manuscript. These can be checked
separately from the deductions used to prove the final inequality. -/
namespace Triangles16.Parity
open Hand Finset
open scoped Classical

/-- After doubling, a candidate centre has two odd coordinates. Dividing
back puts it in (1-i)/2 + Z[i]. The second endpoint gives the opposite
colour in that coset. -/
theorem coset {x y : Z} (h : digit x ≠ digit y) :
    ∃ a b : Z, mid x y = (1+2*a.1,-1+2*a.2) ∧
      mid y x = (1+2*b.1,-1+2*b.2) ∧ digit a ≠ digit b := by
  let label (z : Z) : Z := ((z.1-1)/2,(z.2+1)/2)
  refine ⟨label (mid x y),label (mid y x),?_⟩
  simp only [digit,label,mid,Prod.mk.injEq] at *
  omega

/-- The displacement from the midpoint in (1), in doubled coordinates. -/
theorem half_difference (x y : Z) :
    mid x y - (x+y) = (x.2-y.2,y.1-x.1) ∧
    mid y x - (x+y) = (y.2-x.2,x.1-y.1) := by
  simp only [mid,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  omega

/-- The three doubled positions in the worked example. -/
theorem triple_example :
    let A : Shape := {(0,0)}
    let B : Shape := {(1,0),(0,1)}
    Profiles.positions A B = {(1,1),(1,-1),(-1,1)} ∧
      Profiles.multiplicity A B (1,1) = 2 ∧
      Profiles.multiplicity A B (1,-1) = 1 ∧
      Profiles.multiplicity A B (-1,1) = 1 ∧ inside tri = 1 ∧
      mid (1,1) (1,-1) = (4,0) ∧ mid (1,-1) (1,1) = (0,0) ∧
      mid (1,1) (-1,1) = (0,0) ∧ mid (-1,1) (1,1) = (0,4) := by
  decide +kernel

/-- The example in Section 5 tallies the numerators before division by 1+i. -/
def numeratorWeight (a : Z) : ℕ :=
  Profiles.multiplicity (Profiles.left P7 none) (Profiles.right P7 none)
    (a.1+a.2,a.2-a.1)

theorem seven_example :
    Profiles.right P7 none = Q ∧ Profiles.left P7 none = {(0,0),(1,1),(1,-1)} ∧
    [(1,0),(0,1),(-1,0),(0,-1)].map numeratorWeight = [5,5,3,3] ∧
    ([5,5,3,3,2,2,1,1] : List ℕ).sum = 22 ∧ inside P7 + 22 = 37 := by
  decide +kernel

/-- The shift in Section 8 has even parity and a shifted quarter-turn
exchanges colours. -/
theorem shift_parity {x y : Z} (h : digit x ≠ digit y) :
    digit (Overlap.shift (mid x y)) = 0 ∧
    ∀ z : Z, digit (Overlap.moved (Overlap.shift (mid x y)) z) ≠ digit z := by
  simp only [digit,Overlap.shift,Overlap.moved,mid] at *
  constructor
  · omega
  intro z
  omega

/-- Rows are indexed by the landing point in M ∩ R(M). -/
def overlapRow (y : ℤ) : ℕ :=
  (M12.filter fun p => (Overlap.moved (0,0) p).2 = y ∧ Overlap.moved (0,0) p ∈ M12).card

theorem twelve_example :
    [-1,0,1,2].map overlapRow = [2,4,3,1] ∧
    inside M12 = 51 ∧ inside N12 = 52 ∧
    Overlap.overlap M12 (0,0) = 2+4+3+1 ∧
    10+8+7+6 = 31 ∧ 12+7+7+7 = 33 := by
  decide +kernel

/-- Equality in a strictly increasing column fills every slot. -/
theorem filled {S U V : Cloud} (h : Split S U V) {k : ℕ} (n : S.card ≤ 15)
    (size : S.card + k ≤ 16) (strict : ∀ j < k, cap S.card j < cap S.card k)
    (top : cap S.card k ≤ score S + X U V k) :
    ∃ C, Side S C ∧ C.card = k ∧ cap S.card k ≤ total S C := by
  obtain ⟨C,sub,sz,val⟩ := X_sharp U V k
  have s := selected_side h sub
  rw [val,← selected_gain h sub] at top
  have full : C.card = k := by
    by_contra! z
    have low := contribution s (card_pos.mpr (h.left.mono h.sub_left)) n (by omega)
    exact (strict _ (by omega)).not_ge (top.trans low)
  exact ⟨C,s,full,top⟩

theorem free_five {S U V : Cloud} (h : Split S U V) (n : S.card = 5)
    (hi : 18 ≤ score S + X U V 7) : Fits S P5 := by
  have tab : ∀ j : Fin 7, cap 5 j.val < cap 5 7 := by decide +kernel
  obtain ⟨C,s,k,t⟩ := filled h (by omega) (k := 7) (by omega)
    (fun j hj => by rw [n]; exact tab ⟨j,hj⟩) (by rw [n]; exact hi)
  rw [n] at t
  exact five_seven s n k t

theorem free_six {S U V : Cloud} (h : Split S U V) (n : S.card = 6)
    (hi : 26 ≤ score S + X U V 6) : Fits S P6 := by
  have tab : ∀ j : Fin 6, cap 6 j.val < cap 6 6 := by decide +kernel
  obtain ⟨C,s,k,t⟩ := filled h (by omega) (k := 6) (by omega)
    (fun j hj => by rw [n]; exact tab ⟨j,hj⟩) (by rw [n]; exact hi)
  rw [n] at t
  exact six_six s n k t

theorem free_seven {S U V : Cloud} (h : Split S U V) (n : S.card = 7)
    (hi : 37 ≤ score S + X U V 8) : Fits S P7 := by
  have tab : ∀ j : Fin 8, cap 7 j.val < cap 7 8 := by decide +kernel
  obtain ⟨C,s,k,t⟩ := filled h (by omega) (k := 8) (by omega)
    (fun j hj => by rw [n]; exact tab ⟨j,hj⟩) (by rw [n]; exact hi)
  rw [n] at t
  exact seven_eight_from (fun i j a b c => small i j a (by omega) c) s n k t

theorem free_cross {S U V : Cloud} (h : Split S U V) (n : S.card = 5)
    (hi : 16 ≤ score S + X U V 4) : Fits S cross5 := by
  have tab : ∀ j : Fin 4, cap 5 j.val < cap 5 4 := by decide +kernel
  obtain ⟨C,s,k,t⟩ := filled h (by omega) (k := 4) (by omega)
    (fun j hj => by rw [n]; exact tab ⟨j,hj⟩) (by rw [n]; exact hi)
  rw [n] at t
  exact five_four s n k t

/-- The k = 7 equality in the six-point row is stated in the paper
although only k = 6 is needed in the twelve-point branch. -/
theorem free_six_seven {S U V : Cloud} (h : Split S U V) (n : S.card = 6)
    (hi : 27 ≤ score S + X U V 7) : Fits S P6 := by
  have tab : ∀ j : Fin 7, cap 6 j.val < cap 6 7 := by decide +kernel
  obtain ⟨C,s,k,t⟩ := filled h (by omega) (k := 7) (by omega)
    (fun j hj => by rw [n]; exact tab ⟨j,hj⟩) (by rw [n]; exact hi)
  rw [n] at t
  change 27 ≤ total S C at t
  have split := h.size
  have pos := card_pos.mpr h.left
  have order := h.le
  have g := eq3 h 7
  rcases (show U.card = 1 ∨ U.card = 2 ∨ U.card = 3 by omega) with u|u|u
  · have a := split_bound h (by omega)
    rw [u,show V.card = 5 by omega] at a g
    change score S ≤ 0 + 10 at a
    omega
  · have v : V.card = 4 := by omega
    rw [u,v] at g
    have high : 10 ≤ score S := by omega
    obtain ⟨e,r⟩ := SixSquare.classify h u v high
    have a := s.apart.map e
    rw [r] at a
    have b := bill_bound a 1
    rw [card_map,k,← r,total_map] at b
    exact ((by decide +kernel : ¬ 27 ≤ bill Q6 1 7) (t.trans b)).elim
  have v : V.card = 3 := by omega
  rw [u,v] at g
  have high : 9 ≤ score S := by omega
  rw [h.score_eq] at high
  rw [← h.union]
  by_cases big : 5 ≤ total U V
  · exact SmallTriangle.three h.side_left u v big
  rw [union_comm]
  exact SmallTriangle.three h.side_right v u (by omega)

#print axioms free_six_seven
#print axioms coset
#print axioms triple_example
#print axioms seven_example
#print axioms shift_parity
#print axioms twelve_example
#print axioms free_seven
end Triangles16.Parity
