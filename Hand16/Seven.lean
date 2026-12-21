import Hand16.SevenSquare

/-! Section 6. The seven-point row and the equality case at eight
outside centres. The only inputs are the bounds at smaller sizes. -/
namespace Triangles16.Hand
open Finset
variable {S C U V : Cloud}

def Prior (m : ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → n < m → n+k ≤ 16 → Bound n k

theorem profile_transfer {n : ℕ} {L : Shape}
    (cost : ∀ D : Cloud, Apart (plane L) D → n + D.card ≤ 16 →
      total (plane L) D ≤ cap n D.card)
    (fit : Fits S L) (s : Side S C) (size : n + C.card ≤ 16) :
    total S C ≤ cap n C.card := by
  obtain ⟨e,q⟩ := fit
  have a := s.apart.map e
  rw [q] at a
  have h := cost _ a (by rwa [card_map])
  rw [← q,total_map,card_map] at h
  exact h

private theorem seven_sparse (h : Split S U V) (g : gain S C = mixed U V C)
    (u : U.card = 3) (v : V.card = 4) (t : score S ≤ 13) :
    total S C ≤ 13 + min (cost 3 4 C.card) (24 - (9-C.card)) := by
  have b := h.cost_bound C (by have := h.size; omega)
  rw [u,v] at b
  have count := mixed_le_support U V C
  have supp := support_three_four u v
  rw [u,v] at count
  rw [total,g]
  omega

private theorem seven_main (prev : Prior 7) (s : Side S C) (n : S.card = 7)
    (size : 7 + C.card ≤ 16) :
    total S C ≤ cap 7 C.card ∧ (C.card = 8 → 37 ≤ total S C → Fits S P7) := by
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  have sz := h.size
  have pos := card_pos.mpr h.left
  have pos' := card_pos.mpr h.right
  have le := h.le
  have gen := h.parent_bound C g (by omega) (prev _ _ pos (by omega) (by omega))
    (prev _ _ pos' (by omega) (by omega))
  by_cases form : U.card = 3
  · have v : V.card = 4 := by omega
    by_cases tall : 14 ≤ score S
    · rcases MidSquare.seven_shapes h form v tall with p|p
      · exact ⟨profile_transfer P7_bound p s size,fun _ _ => p⟩
      refine ⟨profile_transfer L7_bound p s size, ?_⟩
      intro eq high
      obtain ⟨e,rep⟩ := p
      have ap := s.apart.map e
      rw [rep] at ap
      have b := L7_eight _ ap (by rwa [card_map])
      rw [← rep,total_map] at b
      omega
    have b := seven_sparse h g form v (by omega)
    have tab : ∀ i : Fin 10,
        13 + min (cost 3 4 i.val) (24 - (9-i.val)) ≤ cap 7 i.val := by decide +kernel
    refine ⟨b.trans (tab ⟨C.card,by omega⟩),?_⟩
    intro eq high
    rw [eq] at b
    exact (show ¬ 37 ≤ 13 + min (cost 3 4 8) (24 - (9-8)) by decide) (high.trans b) |>.elim
  have tab : ∀ i : Fin 10,
      max (stepCap 1 6 i.val) (stepCap 2 5 i.val) ≤ cap 7 i.val := by decide +kernel
  have small : total S C ≤ max (stepCap 1 6 C.card) (stepCap 2 5 C.card) := by
    by_cases a : U.card = 1
    · rw [a,show V.card = 6 by omega] at gen
      exact gen.trans (le_max_left _ _)
    rw [show U.card = 2 by omega,show V.card = 5 by omega] at gen
    exact gen.trans (le_max_right _ _)
  refine ⟨small.trans (tab ⟨C.card,by omega⟩),?_⟩
  intro k high
  rw [k] at small
  exact (show ¬ 37 ≤ max (stepCap 1 6 8) (stepCap 2 5 8) by decide) (high.trans small) |>.elim

theorem seven_from (prev : Prior 7) (k : ℕ) (size : 7+k ≤ 16) : Bound 7 k := by
  intro S C s n eq
  subst k
  exact (seven_main prev s n size).1

theorem seven_eight_from (prev : Prior 7) {S C : Cloud} (s : Side S C)
    (n : S.card = 7) (k : C.card = 8) (high : 37 ≤ total S C) : Fits S P7 :=
  (seven_main prev s n (by omega)).2 k high

#print axioms seven_from
#print axioms seven_eight_from
end Triangles16.Hand
