import Hand16.TinyCases
import Hand16.Profiles

/-! Bounds for one through four points and the equality mechanism used
at the seven-, eight- and nine-point splits. -/
namespace Triangles16.Hand
open Finset

private theorem little_rows (k : ℕ) :
    [4,6,7,8].getD k 9 ≤ [4,6,7,8,9,9].getD k 10 ∧
    [4,6,7,8,8,9].getD k 10 ≤ [4,6,7,8,9,9].getD k 10 ∧
    [4,6,7,8,9,9].getD k 10 ≤ cap 4 k := by
  by_cases h : k ≤ 5
  · have tab : ∀ i : Fin 6,
        [4,6,7,8].getD i.val 9 ≤ [4,6,7,8,9,9].getD i.val 10 ∧
        [4,6,7,8,8,9].getD i.val 10 ≤ [4,6,7,8,9,9].getD i.val 10 ∧
        [4,6,7,8,9,9].getD i.val 10 ≤ cap 4 i.val := by decide +kernel
    exact tab ⟨k,by omega⟩
  rw [show k = k-6+6 by omega]
  exact (by decide : 9 ≤ 10 ∧ 10 ≤ 10 ∧ 10 ≤ 12)

/-- The extra unit in the last column allows all six positions for the zigzag. -/
theorem nonsquare_all {S C : Cloud} (s : Side S C) (n : S.card = 4) (no : ¬ Fits S Q) :
    total S C ≤ [4,6,7,8,9,9].getD C.card 10 := by
  obtain ⟨l,r,_⟩ := little_rows C.card
  rcases nonsquare_cases s n no with ⟨e,eq⟩|⟨e,eq⟩|h
  · have a := s.apart.map e
    rw [eq] at a
    have h := tee_bound _ a
    rw [← eq,total_map,card_map] at h
    exact h.trans l
  · have a := s.apart.map e
    rw [eq] at a
    have h := zig_bound _ a
    rw [← eq,total_map,card_map] at h
    exact h.trans r
  exact h.1.trans l

theorem nonsquare {S C : Cloud} (s : Side S C) (n : S.card = 4) (no : ¬ Fits S Q)
    (small : C.card ≤ 5) : total S C ≤ [4,6,7,8].getD C.card 9 := by
  have tab : ∀ i : Fin 6, [4,6,7,8,9,9].getD i.val 10 ≤ [4,6,7,8].getD i.val 9 :=
    by decide +kernel
  exact (nonsquare_all s n no).trans (tab ⟨C.card,by omega⟩)

theorem tee_forced {S C : Cloud} (s : Side S C) (n : S.card = 4) (k : C.card = 4)
    (no : ¬ Fits S Q) (high : 9 ≤ total S C) : Fits C Q := by
  rcases nonsquare_cases s n no with ⟨e,eq⟩|⟨e,eq⟩|h
  · have a := s.apart.map e
    rw [eq] at a
    exact (fits_map e C Q).mp (tee_eq _ a (by rw [card_map,k])
      (by rw [← eq,total_map]; exact high))
  · have a := s.apart.map e
    rw [eq] at a
    have h := zig_four _ a (by rw [card_map,k])
    rw [← eq,total_map] at h
    omega
  have := h.2 k
  omega

theorem tiny (n k : ℕ) (pos : 1 ≤ n) (hi : n ≤ 4) (size : n+k ≤ 16) : Bound n k := by
  by_cases low : n ≤ 3
  · exact tiny_three n k pos low size
  have ne : n = 4 := by omega
  subst n
  intro S C s sn ck
  rw [← ck]
  by_cases sq : Fits S Q
  · obtain ⟨e,eq⟩ := sq
    have a := s.apart.map e
    rw [eq] at a
    have h := Q_bound _ a
    rw [← eq,total_map,card_map] at h
    exact h
  exact (nonsquare_all s sn sq).trans (little_rows _).2.2

#print axioms tiny
#print axioms nonsquare
#print axioms tee_forced
end Triangles16.Hand
