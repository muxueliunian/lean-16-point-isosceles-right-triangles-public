import Hand16.SixSquare
import Hand16.Support

/-! The sixth row of the parity proof. The exception at three plus
three is forced by a triangle and all three of its external centres. -/
namespace Triangles16.Hand
open Finset
variable {S C U V : Cloud}

private theorem six_triples (h : Split S U V) (u : U.card = 3) (v : V.card = 3)
    (high : 9 ≤ score S) : Fits S P6 := by
  rw [h.score_eq] at high
  rw [← h.union]
  by_cases big : 5 ≤ total U V
  · exact SmallTriangle.three h.side_left u v big
  rw [union_comm]
  exact SmallTriangle.three h.side_right v u (by omega)

private def low_six (k : ℕ) : ℕ :=
  max (10 + basic 1 5 k) (max (9 + basic 2 4 k) (8 + min (basic 3 3 k) (18 - (7-k))))

private theorem six_cases (s : Side S C) (n : S.card = 6) :
    Fits S Q6 ∨ Fits S P6 ∨ total S C ≤ low_six C.card := by
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  have sz := h.size
  have a := card_pos.mpr h.left
  have l := h.le
  have b := h.basic_bound C
  have split : (U.card = 1 ∧ V.card = 5) ∨ (U.card = 2 ∧ V.card = 4) ∨
      (U.card = 3 ∧ V.card = 3) := by omega
  rcases split with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · have right : total V U ≤ 10 := five 1 (by decide) _ _ h.side_right v u
    rw [u,v] at b
    rw [total,h.score_eq,singleton_side u,zero_add,g]
    exact .inr (.inr (le_max_of_le_left (Nat.add_le_add right b)))
  · by_cases hi : 10 ≤ score S
    · exact .inl (SixSquare.classify h u v hi)
    rw [u,v] at b
    rw [total,g]
    exact .inr (.inr (le_max_of_le_right (le_max_of_le_left (Nat.add_le_add (by omega) b))))
  · by_cases hi : 9 ≤ score S
    · exact .inr (.inl (six_triples h u v hi))
    have support := support_three_three u v
    have loss := mixed_le_support U V C
    rw [u,v] at b loss
    have gain_bound : mixed U V C ≤ min (basic 3 3 C.card) (18 - (7-C.card)) :=
      le_min b (by omega)
    rw [total,g]
    exact .inr (.inr (le_max_of_le_right
      (le_max_of_le_right (Nat.add_le_add (by omega) gain_bound))))

theorem six (k : ℕ) (size : 6+k ≤ 16) : Bound 6 k := by
  intro S C s n ck
  rcases six_cases s n with ⟨e,r⟩|⟨e,r⟩|low
  · have a := s.apart.map e
    rw [r] at a
    have b := Q6_bound _ a
    rw [← r,total_map,card_map,ck] at b
    exact b
  · have a := s.apart.map e
    rw [r] at a
    have b := P6_bound _ a
    rw [← r,total_map,card_map,ck] at b
    exact b
  · have tab : ∀ i : Fin 11, low_six i.val ≤ cap 6 i.val := by decide +kernel
    rw [ck] at low
    exact low.trans (tab ⟨k,by omega⟩)

theorem six_six (s : Side S C) (n : S.card = 6) (k : C.card = 6)
    (high : 26 ≤ total S C) : Fits S P6 := by
  rcases six_cases s n with ⟨e,r⟩|got|low
  · have a := s.apart.map e
    rw [r] at a
    have b := Q6_six _ a (by rwa [card_map])
    rw [← r,total_map] at b
    omega
  · exact got
  · rw [k] at low
    exact ((by decide : ¬26 ≤ low_six 6) (high.trans low)).elim

#print axioms six
#print axioms six_six
end Triangles16.Hand
