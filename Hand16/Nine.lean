import Hand16.LaterExamples
import Hand16.Force
import Hand16.Tiny

/-! Nine points. The only close split is four plus five. Either cut
at weight one on the square, or at weight two on the five-point cross. -/
namespace Triangles16.Hand
open Finset
variable {S C U V : Cloud}

theorem nine_square (sq : Fits U Q) (s : Apart U V) (v : V.card = 5)
    (h : 12 ≤ total U V) : Fits (U ∪ V) N9 := by
  have eq : bill Q 1 5 ≤ 12 := by decide +kernel
  exact force_union sq s v (by decide : 0 < 1) (eq.trans h)
    ⟨1,0,0,0,false,2⟩ (by decide +kernel)

theorem nine_cross (cross : Fits V cross5) (s : Apart V U) (u : U.card = 4)
    (h : 16 ≤ total V U) : Fits (U ∪ V) N9 := by
  have eq : bill cross5 2 4 ≤ 16 := by decide +kernel
  rw [union_comm]
  exact force_union cross s u (by decide : 0 < 2) (eq.trans h)
    ⟨1,1,0,0,false,2⟩ (by decide +kernel)

def CrossCase : Prop := ∀ {S C : Cloud}, Side S C → S.card = 5 → C.card = 4 →
  16 ≤ total S C → Fits S cross5

private theorem classify45 (cross : CrossCase) (h : Split S U V)
    (u : U.card = 4) (v : V.card = 5) (high : 27 ≤ score S)
    (five : Bound 5 4) : Fits S N9 := by
  rw [h.score_eq] at high
  have b := five _ _ h.side_right v u
  change total V U ≤ 16 at b
  rw [← h.union]
  by_cases a : 12 ≤ total U V
  · apply nine_square _ h.apart_left v a
    by_contra nope
    have t := nonsquare h.side_left u nope v.le
    rw [v] at t
    change total U V ≤ 9 at t
    omega
  have t : 16 ≤ total V U := by omega
  exact nine_cross (cross h.side_right v u t) h.apart_right u t

theorem ninth (earlier : ∀ n k, 1 ≤ n → n ≤ 8 → n+k ≤ 16 → Bound n k)
    (cross : CrossCase) (k : ℕ) (size : 9+k ≤ 16) : Bound 9 k := by
  intro S C s n c
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  have us := card_pos.mpr h.left
  have sz := h.size
  have ord := h.le
  have v : V.card = 9-U.card := by omega
  by_cases crit : U.card = 4 ∧ 27 ≤ score S
  · obtain ⟨e,eq⟩ := classify45 cross h crit.1 (by omega) crit.2
      (earlier 5 4 (by decide) (by decide) (by decide))
    have a := s.apart.map e
    rw [eq] at a
    have b := N9_bound _ a (by rw [card_map,c]; exact size)
    rwa [← eq,total_map,card_map,c] at b
  have hp : score S ≤ (if U.card = 4 then 26 else cap U.card V.card + cap V.card U.card) := by
    split
    · omega
    rw [h.score_eq]
    exact Nat.add_le_add
      (earlier _ _ us (by omega) (by omega) _ _ h.side_left rfl rfl)
      (earlier _ _ (by omega) (by omega) (by omega) _ _ h.side_right rfl rfl)
  have b := h.cost_bound C (by omega)
  rw [total,g]
  apply (Nat.add_le_add hp b).trans
  rw [c,v]
  have t : ∀ i : Fin 5, ∀ j : Fin 8, 1 ≤ i.val →
      (if i.val = 4 then 26 else cap i.val (9-i.val) + cap (9-i.val) i.val) +
        cost i.val (9-i.val) j.val ≤ cap 9 j.val := by decide +kernel
  exact t ⟨U.card,by omega⟩ ⟨k,by omega⟩ us

#print axioms ninth
end Triangles16.Hand
