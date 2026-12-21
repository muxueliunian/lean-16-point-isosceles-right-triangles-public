import Hand16.TinyPairs
import Hand16.Hits22

/-! The two splits of a four-point set that is not a square. -/
namespace Triangles16.Hand
open Finset

private theorem low_total (t g k : ℕ) (low :
    (t ≤ 2 ∧ g ≤ basic 1 3 k) ∨ (t ≤ 1 ∧ g ≤ basic 2 2 k ∧ g+(5-k) ≤ 8)) :
    t+g ≤ [4,6,7,8].getD k 9 ∧ (k = 4 → t+g ≤ 8) := by
  have big : t+g ≤ 9 := by unfold basic at low; omega
  by_cases high : 5 ≤ k
  · have hk : k = k-5+5 := by omega
    have eq : [4,6,7,8].getD k 9 = 9 := by rw [hk]; rfl
    rw [eq]
    exact ⟨big,by omega⟩
  have b : t+g ≤ max (2 + basic 1 3 k) (1 + min (basic 2 2 k) (8-(5-k))) := by omega
  have tab : ∀ i : Fin 5,
      max (2 + basic 1 3 i.val) (1 + min (basic 2 2 i.val) (8-(5-i.val))) ≤
        [4,6,7,8,8].getD i.val 9 := by decide +kernel
  have bd := b.trans (tab ⟨k,by omega⟩)
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact ⟨bd,by omega⟩
  · exact ⟨bd,by omega⟩
  · exact ⟨bd,by omega⟩
  · exact ⟨bd,by omega⟩
  · exact ⟨bd.trans (by decide : 8 ≤ 9),fun _ => bd⟩

theorem nonsquare_cases {S C : Cloud} (s : Side S C) (n : S.card = 4) (no : ¬ Fits S Q) :
    Fits S tee ∨ Fits S zig ∨
      (total S C ≤ [4,6,7,8].getD C.card 9 ∧ (C.card = 4 → total S C ≤ 8)) := by
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  have sz := h.size
  have pos := card_pos.mpr h.left
  have le := h.le
  have bd := h.basic_bound C
  have cases : (U.card = 1 ∧ V.card = 3) ∨ (U.card = 2 ∧ V.card = 2) := by omega
  rcases cases with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v] at bd
    have eq := h.score_eq
    rw [singleton_side u,total] at eq
    obtain ⟨a,rfl⟩ := card_eq_one.mp u
    by_cases tall : 2 ≤ gain V {a}
    · left
      rw [← h.union,singleton_union]
      exact tee_at v tall
    have inside := score_at_most_triples V
    rw [v] at inside
    change score V ≤ 1 at inside
    exact .inr (.inr (low_total _ _ _ (.inl ⟨by omega,g.le.trans bd⟩)))
  · by_cases two : 2 ≤ score S
    · exact .inr (.inl (split_pairs h u v no two))
    have support := support22 h.disj u v
    have lose := mixed_le_support U V C
    rw [u,v] at bd lose
    exact .inr (.inr (low_total _ _ _ (.inr ⟨by omega,g.le.trans bd,by omega⟩)))

#print axioms nonsquare_cases
end Triangles16.Hand
