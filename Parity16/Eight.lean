import Parity16.Square
import Parity16.Estimates
import Hand16.EightSquare
import Hand16.Seven

/-! Section 6. The eight-point row using the equality case of the
nine-point sumset bound, and inequalities for the free maximum X. -/
namespace Triangles16.Parity
open Hand Finset
variable {S C U V : Cloud}

private theorem ten_positions (h : Split S U V) (u : U.card = 4) (v : V.card = 4)
    (high : 17 ≤ score S) : 10 ≤ (candidates U V).card := by
  by_cases sq : Fits V Q
  · exact Parity.support44 h.disj u v sq
  have left : 9 ≤ total U V ∨ 9 ≤ total V U := by rw [h.score_eq] at high; omega
  have other : Fits U Q := by
    rcases left with a|b
    · by_contra no
      exact sq (tee_forced h.side_left u v no a)
    exact tee_forced h.side_right v u sq b
  rw [show candidates U V = candidates V U from union_comm _ _]
  exact Parity.support44 h.disj.symm v u other

private theorem balanced (h : Split S U V) (g : gain S C = mixed U V C)
    (u : U.card = 4) (v : V.card = 4) (s : Side S C) (size : 8+C.card ≤ 16) :
    total S C ≤ cap 8 C.card := by
  by_cases hi : 19 ≤ score S
  · rcases MidSquare.eight_shapes h u v hi with p|p
    · exact profile_transfer B8_bound p s size
    exact profile_transfer D8_bound p s size
  have two : C.card = 2 → X U V C.card ≤ 12 := by
    intro k
    have t := eq5 h k.ge (by omega)
    have sz := h.size
    rw [k,v] at t
    change X U V 2 + 4 ≤ 2 * S.card at t
    rw [k]
    omega
  have final : score S + X U V C.card ≤ cap 8 C.card := by
    have tab : ∀ i : Fin 9,
        16 + basic 4 4 i.val ≤ cap 8 i.val ∧
        18 + min (basic 4 4 i.val) (32-(10-i.val)) ≤ cap 8 i.val ∨ i.val = 2 := by
      decide +kernel
    have b := eq3 h C.card
    rw [u,v] at b
    rcases tab ⟨C.card,by omega⟩ with ⟨a,c⟩|e
    · by_cases high : 17 ≤ score S
      · have pos := ten_positions h u v high
        have cut := omitted U V C.card
        rw [u,v] at cut
        exact (Nat.add_le_add (show score S ≤ 18 by omega) (le_min b (show X U V C.card ≤ 32-(10-C.card) by omega))).trans c
      exact (Nat.add_le_add (show score S ≤ 16 by omega) b).trans a
    change C.card = 2 at e
    have := two e
    rw [e] at this ⊢
    change score S + X U V 2 ≤ 32
    omega
  rw [total,g]
  exact (Nat.add_le_add_left (mixed_le_X U V C) _).trans final

theorem eight (prev : Prior 8) (k : ℕ) (size : 8+k ≤ 16) : Bound 8 k := by
  intro S C s n ck
  subst k
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  have sz := h.size
  have pos := card_pos.mpr h.left
  have pos' := card_pos.mpr h.right
  have le := h.le
  by_cases four : U.card = 4
  · exact balanced h g four (by omega) s size
  have tl := prev U.card V.card pos (by omega) (by omega) U V h.side_left rfl rfl
  have tr := prev V.card U.card pos' (by omega) (by omega) V U h.side_right rfl rfl
  have t := Nat.add_le_add tl tr
  rw [← h.score_eq] at t
  have x := eq3 h C.card
  rw [total,g]
  apply le_trans (Nat.add_le_add_left (mixed_le_X U V C) (score S))
  by_cases three : U.card = 3
  · have five : V.card = 5 := by omega
    have sup := support_three_five three five
    have count := omitted U V C.card
    rw [three,five] at x count t
    have tab : ∀ i : Fin 9,
        19 + min (basic 3 5 i.val) (30-(9-i.val)) ≤ cap 8 i.val := by decide +kernel
    exact (Nat.add_le_add t (le_min x (show X U V C.card ≤ 30-(9-C.card) by omega))).trans (tab ⟨C.card,by omega⟩)
  have tab : ∀ i : Fin 9, 21 + basic 1 7 i.val ≤ cap 8 i.val ∧
      20 + basic 2 6 i.val ≤ cap 8 i.val := by decide +kernel
  obtain ⟨a,b⟩ := tab ⟨C.card,by omega⟩
  by_cases one : U.card = 1
  · rw [one,show V.card = 7 by omega] at x t
    exact (Nat.add_le_add t x).trans a
  rw [show U.card = 2 by omega,show V.card = 6 by omega] at x t
  exact (Nat.add_le_add t x).trans b

#print axioms eight
end Triangles16.Parity
