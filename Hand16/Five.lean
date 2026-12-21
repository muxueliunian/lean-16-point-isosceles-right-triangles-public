import Hand16.FivePair
import Hand16.Tiny
import Hand16.Examples
import Hand16.Force

/-! The fifth row of the parity proof. High internal scores force a
cross or a square with one adjoining point. -/
namespace Triangles16.Hand
open Finset
variable {S C U V : Cloud}

private theorem five_single (h : Split S U V) (u : U.card = 1) (v : V.card = 4)
    (high : 8 ≤ score S) : Fits S cross5 := by
  rw [h.score_eq,singleton_side u,zero_add] at high
  have sq : Fits V Q := by
    by_contra no
    have cap := nonsquare h.side_right v no (by omega)
    rw [u] at cap
    exact (by decide : ¬ 8 ≤ [4,6,7,8].getD 1 9) (high.trans cap)
  rw [← h.union,union_comm]
  exact force_union sq h.apart_right u (r := 4) (by decide)
    ((by decide +kernel : bill Q 4 1 ≤ 8).trans high)
    ⟨1,0,0,0,false,2⟩ (by decide +kernel)

private theorem five_cases (s : Side S C) (n : S.card = 5) :
    Fits S cross5 ∨ Fits S P5 ∨
    total S C ≤ max (7 + basic 1 4 C.card) (4 + basic 2 3 C.card) := by
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  have sz := h.size
  have pos := card_pos.mpr h.left
  have le := h.le
  have b := h.basic_bound C
  have split : (U.card = 1 ∧ V.card = 4) ∨ (U.card = 2 ∧ V.card = 3) := by omega
  rcases split with ⟨u,v⟩|⟨u,v⟩
  · by_cases high : 8 ≤ score S
    · exact .inl (five_single h u v high)
    rw [u,v] at b
    rw [total,g]
    exact .inr (.inr (le_max_of_le_left (Nat.add_le_add (by omega) b)))
  · by_cases high : 5 ≤ score S
    · exact .inr (.inl (SmallPair.five_pair h u v high))
    rw [u,v] at b
    rw [total,g]
    exact .inr (.inr (le_max_of_le_right (Nat.add_le_add (by omega) b)))

theorem five (k : ℕ) (size : 5+k ≤ 16) : Bound 5 k := by
  intro S C s n ck
  rcases five_cases s n with ⟨e,r⟩|⟨e,r⟩|low
  · have a := s.apart.map e
    rw [r] at a
    have cap := cross5_bound _ a
    rw [← r,total_map,card_map,ck] at cap
    exact cap
  · have a := s.apart.map e
    rw [r] at a
    have cap := P5_bound _ a
    rw [← r,total_map,card_map,ck] at cap
    exact cap
  · have tab : ∀ i : Fin 12, max (7 + basic 1 4 i.val) (4 + basic 2 3 i.val) ≤
        cap 5 i.val := by decide +kernel
    rw [ck] at low
    exact low.trans (tab ⟨k,by omega⟩)

theorem five_seven (s : Side S C) (n : S.card = 5) (k : C.card = 7)
    (high : 18 ≤ total S C) : Fits S P5 := by
  rcases five_cases s n with ⟨e,r⟩|got|low
  · have a := s.apart.map e
    rw [r] at a
    have cap := cross5_seven _ a (by rwa [card_map])
    rw [← r,total_map] at cap
    omega
  · exact got
  · rw [k] at low
    exact ((by decide : ¬18 ≤ max (7 + basic 1 4 7) (4 + basic 2 3 7))
      (high.trans low)).elim

theorem five_four (s : Side S C) (n : S.card = 5) (k : C.card = 4)
    (high : 16 ≤ total S C) : Fits S cross5 := by
  rcases five_cases s n with got|⟨e,r⟩|low
  · exact got
  · have a := s.apart.map e
    rw [r] at a
    have cap := P5_four _ a (by rwa [card_map])
    rw [← r,total_map] at cap
    omega
  · rw [k] at low
    exact ((by decide : ¬16 ≤ max (7 + basic 1 4 4) (4 + basic 2 3 4))
      (high.trans low)).elim

#print axioms five
#print axioms five_seven
#print axioms five_four
end Triangles16.Hand
