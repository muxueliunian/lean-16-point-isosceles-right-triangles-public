import Parity16.Centres
import Hand16.Six
import Parity16.Eight
import Hand16.Nine

/-! Sections 5–7. Reuse the proved shape classifications, then pass from
bounds on pairs of colour classes to the free maxima in the paper.
The last three tables are checked against all their displayed entries. -/
namespace Triangles16.Parity
open Hand Finset

private theorem through_six : Prior 7 := by
  intro n k p b size
  by_cases lo : n ≤ 4
  · exact tiny n k p lo size
  rcases (show n = 5 ∨ n = 6 by omega) with rfl|rfl
  · exact five k size
  · exact six k size

private theorem through_seven : Prior 8 := by
  intro n k p b size
  by_cases lo : n < 7
  · exact through_six n k p lo size
  have e : n = 7 := by omega
  subst n
  exact seven_from through_six k size

private theorem through_eight (n k : ℕ) (p : 1 ≤ n) (b : n ≤ 8) (size : n+k ≤ 16) :
    Bound n k := by
  by_cases lo : n < 8
  · exact through_seven n k p lo size
  have e : n = 8 := by omega
  subst n
  exact eight through_seven k size

theorem small : Small := by
  intro n k p b size
  by_cases lo : n ≤ 8
  · exact through_eight n k p lo size
  have e : n = 9 := by omega
  subst n
  exact ninth through_eight (fun h n c t => five_four h n c t) k size

/-- The table of bounds for the manuscript's k largest weights. -/
theorem free_bounds {S U V : Cloud} (h : Split S U V) (k : ℕ)
    (n : S.card ≤ 15) (size : S.card + k ≤ 16) :
    score S + X U V k ≤ cap S.card k :=
  score_add_X small h k n size

/-- Apply the top-k bound to the actual centres in the opposite class.
For a single point the count and every weight are zero. -/
theorem contribution {S C : Cloud} (s : Side S C)
    (pos : 1 ≤ S.card) (n : S.card ≤ 15) (size : S.card + C.card ≤ 16) :
    total S C ≤ cap S.card C.card := by
  by_cases a : S.card = 1
  · rw [singleton_side a]
    exact Nat.zero_le _
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  rw [total,g]
  exact (Nat.add_le_add_left (mixed_le_X U V C) _).trans (free_bounds h _ n size)

theorem part {P U V : Cloud} (h : Split P U V) (n : P.card ≤ 16) :
    total U V ≤ cap U.card V.card ∧ total V U ≤ cap V.card U.card := by
  have u := card_pos.mpr h.left
  have v := card_pos.mpr h.right
  have s := h.size
  exact ⟨contribution h.side_left u (by omega) (by omega),
    contribution h.side_right v (by omega) (by omega)⟩

theorem split_bound {P U V : Cloud} (h : Split P U V) (n : P.card ≤ 16) :
    score P ≤ cap U.card V.card + cap V.card U.card := by
  rw [h.score_eq]
  exact Nat.add_le_add (part h n).1 (part h n).2

theorem via_split {S A B C : Cloud} (h : Split S A B)
    (g : gain S C = mixed A B C) (n : S.card ≤ 16) :
    total S C ≤ stepCap A.card B.card C.card := by
  rw [total,g]
  exact Nat.add_le_add (split_bound h n) (h.cost_bound C n)

/-- The entries here are values of the recurrence, not assertions that
every intermediate extremal bound is attained. -/
def terms (n k : ℕ) : List ℕ :=
  (List.range (n/2)).map fun i => stepCap (i+1) (n-(i+1)) k

set_option maxHeartbeats 4000000 in
theorem recurrence (n k : ℕ) (lo : 10 ≤ n) (hi : n ≤ 15) (size : n+k ≤ 16) :
    cap n k = (terms n k).foldl max 0 := by
  have tab : ∀ i : Fin 16, ∀ j : Fin 7, 10 ≤ i.val → i.val+j.val ≤ 16 →
      cap i.val j.val = (terms i.val j.val).foldl max 0 := by decide +kernel
  exact tab ⟨n,by omega⟩ ⟨k,by omega⟩ lo size

theorem last_columns :
    terms 10 6 = [48,58,64,68,66] ∧
    terms 11 5 = [53,63,72,77,78] ∧
    terms 12 4 = [60,68,76,84,85,86] ∧
    terms 13 3 = [70,73,80,88,90,92] ∧
    terms 14 2 = [78,81,84,91,92,94,94] ∧
    terms 15 1 = [88,88,91,96,93,96,97] ∧
    terms 16 0 = [97,96,97,98,96,96,96,96] := by
  decide +kernel

/-- All entries printed in Sections 5 and 7, with constant tails expanded. -/
def row (n : ℕ) : List ℕ := (List.range (17-n)).map (cap n)

theorem displayed_rows :
    row 1 = List.replicate 16 0 ∧
    row 2 = [0,1] ++ List.replicate 13 2 ∧
    row 3 = [1,3,4] ++ List.replicate 11 5 ∧
    row 4 = [4,8,9,10,11] ++ List.replicate 8 12 ∧
    row 5 = [8,10,12,14,16,16,17] ++ List.replicate 5 18 ∧
    row 6 = [11,15,18,22,23,25,26,27,28,28,28] ∧
    row 7 = [15,21,25,29,31,33,35,36,37,38] ∧
    row 8 = [21,26,32,37,40,42,44,46,48] ∧
    row 9 = [28,36,41,47,52,54,56,58] ∧
    row 10 = [36,43,50,57,63,65,68] ∧
    row 11 = [43,52,59,67,76,78] ∧
    row 12 = [52,64,71,80,86] ∧
    row 13 = [64,74,82,92] ∧
    row 14 = [75,86,94] ∧
    row 15 = [88,97] := by
  decide +kernel

#print axioms free_bounds
#print axioms part
#print axioms recurrence
#print axioms last_columns
#print axioms displayed_rows
end Triangles16.Parity
