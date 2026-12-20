import Triangles16.ElevenData

/-!
分类至少 43 分的十一点集。八点删到七点时，只有每个点的度数都等于 6
才可能只剩 10 分。这时利用最大生成核改变删点顺序。
-/
namespace Triangles16
open Finset Cert

namespace Cert.Eleven

private def Ready (n t : ℕ) (cuts : List ℕ) : Prop :=
  ∀ P : Finset Point, P.card = n → Reduced P (triangles P) →
    t ≤ (triangles P).card → Trail.Valid Classified cuts P

private theorem next {n t b k gate : ℕ} {cuts : List ℕ}
    (prev : Ready (n-1) b (gate :: cuts)) (upper : Upper (n-2) k)
    (numbers : 0 < n ∧ gate ≤ t ∧ k + 2 < t ∧ n * (b-1) < (n-3) * t) :
    Ready n t cuts := by
  intro P hn red ht
  obtain ⟨positive,cut,room,avg⟩ := numbers
  obtain ⟨v,hv,hm,hd⟩ := exists_drop (mem_triangles P) (by omega)
  rw [hn,erase_triangles] at hd
  have high : b ≤ (triangles (P.erase v)).card := by
    by_contra! small
    have up := Nat.mul_le_mul_left n (show (triangles (P.erase v)).card ≤ b - 1 by omega)
    exact (avg.trans_le ((Nat.mul_le_mul_left _ ht).trans (hd.trans up))).false
  have safe := reduced_drop (mem_triangles P) hv hm
    (fun _ hw ne => twin_bound (mem_triangles P) hv hw ne)
    (Or.inr ⟨show Upper (P.card-2) k by rw [hn]; exact upper,room.trans_le ht⟩)
  rw [erase_triangles] at safe
  have h := prev _ (by rw [card_erase_of_mem hv,hn]) safe high
  rw [Trail.Valid] at h
  exact h P v hv rfl (red v hv) (cut.trans ht)

private theorem generated_small {P : Finset Point} (g : Generated P) (size : P.card ≤ 6) :
    Trail.Valid Classified (List.replicate (6-P.card) 0 ++ [10,16,23,32,43]) P := by
  induction g with
  | triangle ht =>
    rw [ht.1]
    exact initial ht
  | @grow P v old fresh pair ih =>
    rw [card_insert_of_notMem fresh] at size ⊢
    have prev := ih (by omega)
    rw [show 6 - P.card = 6 - (P.card + 1) + 1 by omega,
        List.replicate_succ,List.cons_append,Trail.Valid] at prev
    exact prev _ v (mem_insert_self _ _) (erase_insert fresh)
      ((old.grow fresh pair).reduced v (mem_insert_self _ _)) (Nat.zero_le _)

private theorem reached_small {P : Finset Point} {F : Family}
    (path : Reached P F) (small : P.card ≤ 5) : Generated P := by
  induction path with
  | @triangle P F hn hf score =>
    obtain ⟨T,hT⟩ := card_pos.mp score
    obtain ⟨sub,tri⟩ := (hf T).mp hT
    have eq := eq_of_subset_of_card_le sub (by rw [hn,tri.1])
    exact Generated.triangle (eq ▸ tri)
  | nine hn _ _ _ => omega
  | @grow P F v _ hv _ pair _ _ ih =>
    have old := ih (by rw [card_erase_of_mem hv]; omega)
    simpa only [insert_erase hv] using old.grow (notMem_erase _ _) pair

private theorem seven : Ready 7 11 [16,23,32,43] := by
  have five : Ready 5 4 [0,10,16,23,32,43] := by
    intro P hn red ht
    have coverage : Covers 5 4 := Coverage.descend Coverage.at_four Coverage.upper_three
      (by decide) (by decide) (by decide) (by decide)
    have g := reached_small (coverage P _ (mem_triangles P) hn red ht) hn.le
    have h := generated_small g (by omega)
    rw [hn] at h
    exact h
  have six : Ready 6 7 [10,16,23,32,43] := next five upper_four_to_eight.1 (by decide)
  exact next six upper_four_to_eight.2.1 (by decide)

private theorem regular {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 16 ≤ (triangles P).card)
    (tight : ∀ v ∈ P, (triangles (P.erase v)).card ≤ 10) :
    Trail.Valid Classified [23,32,43] P := by
  obtain ⟨v,hv,_,avg⟩ := exists_drop (mem_triangles P) (by omega)
  rw [size,erase_triangles] at avg
  have total : (triangles P).card = 16 := by have := tight v hv; omega
  have low (w) (hw : w ∈ P) : 6 ≤ degree (triangles P) w := by
    have := tight w hw
    have e := drop_card (triangles P) w
    rw [erase_triangles] at e
    omega
  have eq : (∑ _w ∈ P, (6 : ℕ)) = ∑ w ∈ P, degree (triangles P) w := by
    rw [sum_const,smul_eq_mul,total_degree (mem_triangles P),size,total]
  have any (w) (hw : w ∈ P) : 10 ≤ (triangles (P.erase w)).card := by
    have := (sum_eq_sum_iff_of_le low).mp eq w hw
    have e := drop_card (triangles P) w
    rw [erase_triangles] at e
    omega
  have sevenGen : ∃ x ∈ P, Generated (P.erase x) := by
    cases generated_sixteen_eight size red score with
    | triangle ht => have := ht.1; omega
    | @grow Q x old fresh _ => exact ⟨x,mem_insert_self _ _,by rwa [erase_insert fresh]⟩
  obtain ⟨x,hx,g⟩ := sevenGen
  have s7 : (P.erase x).card = 7 := by rw [card_erase_of_mem hx,size]
  have sixGen : ∃ y ∈ P.erase x, Generated ((P.erase x).erase y) := by
    generalize P.erase x = S at s7 g ⊢
    cases g with
    | triangle ht => have := ht.1; omega
    | @grow Q y old fresh _ => exact ⟨y,mem_insert_self _ _,by rwa [erase_insert fresh]⟩
  obtain ⟨y,hy,g6⟩ := sixGen
  have s6 : ((P.erase x).erase y).card = 6 := by rw [card_erase_of_mem hy,s7]
  have base := generated_small g6 s6.le
  rw [s6] at base
  change Trail.Valid Classified (10 :: [16,23,32,43]) _ at base
  rw [Trail.Valid] at base
  have mid := base _ y hy rfl (g.reduced y hy) (any x hx)
  rw [Trail.Valid] at mid
  exact mid P x hx rfl (red x hx) score

private theorem eight : Ready 8 16 [23,32,43] := by
  intro P hn red ht
  obtain ⟨v,hv,hm,_⟩ := exists_drop (mem_triangles P) (by omega)
  by_cases good : 11 ≤ (triangles (P.erase v)).card
  · have safe := reduced_drop (mem_triangles P) hv hm
      (fun _ hw ne => twin_bound (mem_triangles P) hv hw ne)
      (Or.inr ⟨show Upper (P.card-2) 11 by rw [hn]; exact upper_four_to_eight.2.2.1,by omega⟩)
    rw [erase_triangles] at safe
    have mid := seven _ (by rw [card_erase_of_mem hv,hn]) safe good
    rw [Trail.Valid] at mid
    exact mid P v hv rfl (red v hv) ht
  apply regular hn red ht
  intro w hw
  have ev := drop_card (triangles P) v
  have ew := drop_card (triangles P) w
  rw [erase_triangles] at ev ew
  have := hm w hw
  omega

private theorem last : Ready 11 43 [] := by
  have nine : Ready 9 23 [32,43] := next eight upper_seven (by decide)
  have ten : Ready 10 32 [43] := next nine upper_eight (by decide)
  exact next ten upper_nine (by decide)

theorem classify {P : Finset Point} (hn : P.card = 11) (high : 43 ≤ (triangles P).card) :
    Classified P := by
  have red := reduced_of_upper (mem_triangles P)
    (show Upper (P.card - 1) 35 by rw [hn]; exact upper_ten) (by omega)
  have got := last P hn red high
  rwa [Trail.Valid] at got

end Cert.Eleven

/-- 十一个互异实平面点达到 43 分时，构型在相似变换下唯一。 -/
theorem classify_eleven {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (size : P.card = 11) (high : 43 ≤ F.card) :
    F.card = 43 ∧ ∃ e : SimMap, P.map e.emb = plane Eleven.sample11 := by
  rw [family_eq hf] at high ⊢
  exact Eleven.classify size high

theorem upper_eleven : Upper 11 43 := by
  intro P F hf hn
  by_contra! big
  exact big.ne (classify_eleven hf hn big.le).1.symm

theorem maximum_eleven :
    IsGreatest {n : ℕ | ∃ P : Finset Point, P.card = 11 ∧ (triangles P).card = n} 43 := by
  refine ⟨⟨_,Eleven.sample11_size,Eleven.sample11_score⟩,?_⟩
  rintro n ⟨P,hn,rfl⟩
  exact upper_eleven _ _ (mem_triangles P) hn

#print axioms classify_eleven
#print axioms upper_eleven
#print axioms maximum_eleven
end Triangles16
