import Triangles16.Coloring
import Triangles16.Mixed
import Triangles16.Completions
import Triangles16.Orbit
import Triangles16.Pairing

/-! 排除 12 个点、每点度数 10、每对共度至多 2 的实平面构型。 -/
namespace Triangles16
open Finset
noncomputable section
namespace Regular

variable {P : Finset Point} {F : Family} {f g : Point → Bool}

private theorem pick_side (s t : Bool → ℕ) :
    ∃ i : Bool, s i ≤ s (!i) ∧ (s i = s (!i) → t i ≤ t (!i)) := by
  by_cases lt : s false < s true
  · exact ⟨false, lt.le, fun he => (lt.ne he).elim⟩
  by_cases gt : s true < s false
  · exact ⟨true, gt.le, fun he => (gt.ne he).elim⟩
  rcases le_total (t false) (t true) with e|e
  · exact ⟨false, le_of_not_gt gt, fun _ => e⟩
  · exact ⟨true, le_of_not_gt lt, fun _ => e⟩

private theorem one_bound (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hp : SmallPairs F) (hc : ColorRule P f g) (i : Bool) :
    (layer F (part P f i) 1).card ≤ (part P f i).card * (2 * (part P f (!i)).card / 3) := by
  obtain ⟨hd,hu⟩ := split_part P f i
  have sub (j) : part P f j ⊆ P := filter_subset _ _
  have tri : ∀ T ∈ F, T ⊆ P ∧ T.card = 3 :=
    fun T hT => ⟨((hf T).mp hT).1, ((hf T).mp hT).2.1⟩
  rw [swap_layer tri hd hu 1 2 rfl]
  apply single_side_bound hd
  · intro a ha b hb c hcv hbc d hD e he hde
    exact ban_three hf hp (sub _ hb) (sub _ hcv) hbc (sub _ ha) (sub _ hD) (sub _ he)
      (disjoint_iff_ne.mp hd _ ha _ hD) (disjoint_iff_ne.mp hd _ ha _ he) hde
  · intro T hT
    obtain ⟨a,ha,b,hb,c,hc',eq,ap,_⟩ := mixed_shape hf hc (!i) T hT
    rw [Bool.not_not] at ha
    exact ⟨a,ha,b,hb,c,hc',eq,ap⟩

private theorem impossible_full (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hp : SmallPairs F) (hc : ColorRule P f g) (i j : Bool)
    (ha : (part P f i).card = 6) (hb : (part P f (!i)).card = 6)
    (hl : (part (part P f i) g j).card = 2 ∨ (part (part P f i) g j).card = 3)
    (hy : (layer F (part P f i) 2).card =
      2 * (part (part P f i) g j).card * ((part P f i).card - (part (part P f i) g j).card)) :
    False := by
  let A := part P f i
  let B := part P f (!i)
  let L := part A g j
  let R := part A g (!j)
  let Y := layer F A 2
  have l : L ⊆ A := filter_subset _ _
  have r : R ⊆ A := filter_subset _ _
  have a : A ⊆ P := filter_subset _ _
  have b : B ⊆ P := filter_subset _ _
  have hd : Disjoint A B := (split_part P f i).1
  obtain ⟨hlr,hu⟩ := split_part A g j
  have sz : L.card + R.card = A.card := (card_union_of_disjoint hlr).symm.trans (congrArg card hu)
  have hr : R.card = A.card - L.card := by omega
  have hr6 : R.card = 6 - L.card := hr.trans (congrArg (fun n => n - L.card) ha)
  have hrb : Disjoint R B := hd.mono_left r
  apply no_pairing L R B hl hr6 hb hlr (hd.mono_left l) hrb
  · intro v hv z hz w hw w' hw' ne d hd'
    exact ban_three hf hp (a (l hv)) (b hz) (disjoint_iff_ne.mp hd _ (l hv) _ hz)
      (a (r hw)) (a (r hw')) (b hd') ne (disjoint_iff_ne.mp hrb _ hw _ hd')
      (disjoint_iff_ne.mp hrb _ hw' _ hd')
  · have eq : ∑ T ∈ Y, hits L T * hits R T = 2 * L.card * R.card := by
      calc
        _ = ∑ _T ∈ Y, (1 : ℕ) := by
          refine sum_congr rfl fun T hT => ?_
          have he : hits L T = 1 ∧ hits R T = 1 := mixed_children hf hc i j T hT
          rw [he.1,he.2]
        _ = Y.card := by simp
        _ = _ := by rw [hr]; exact hy
    have full := cross_full (small_subset hp (show Y ⊆ F from filter_subset _ _)) hlr eq
    intro v hv w hw
    exact two_completions (full v hv w hw)
      (mixed_apex hf hc i (l hv) (r hw) (disjoint_iff_ne.mp hlr _ hv _ hw))

end Regular

open Regular in
/-- 只要求 12 个实平面点的每个点恰好属于 10 个等腰直角三角形。
总数 40、所有划分、跨组计数与饱和均由这些假设导出。 -/
theorem no_regular_twelve {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hn : P.card = 12) (hd : ∀ v ∈ P, degree F v = 10) (hp : SmallPairs F) : False := by
  have total := total_degree hf
  rw [sum_eq_card_nsmul hd, smul_eq_mul, hn] at total
  have h40 : F.card = 40 := by omega
  obtain ⟨f,g,ne,hc⟩ := exists_coloring P (by omega)
  obtain ⟨i,hm,htie⟩ := pick_side (fun i => (part P f i).card)
    (fun i => (layer F (part P f i) 3).card)
  let A := part P f i
  let B := part P f (!i)
  obtain ⟨j,hj,_⟩ := pick_side (fun j => (part A g j).card) (fun _ => 0)
  obtain ⟨hab,habu⟩ := split_part P f i
  obtain ⟨hlr,hlru⟩ := split_part A g j
  have h12 : A.card + B.card = 12 := by
    rw [← card_union_of_disjoint hab, habu, hn]
  have hsize : (part A g j).card + (part A g (!j)).card = A.card := by
    rw [← card_union_of_disjoint hlr, hlru]
  have hi : 2 * (part A g j).card ≤ A.card := by omega
  have tri : ∀ T ∈ F, T ⊆ P ∧ T.card = 3 :=
    fun T hT => ⟨((hf T).mp hT).1, ((hf T).mp hT).2.1⟩
  have ht : ∀ T ∈ F, T.card = 3 := fun T hT => (tri T hT).2
  obtain ⟨ct,deg⟩ := census ht A
  rw [h40, swap_layer tri hab habu 0 3 rfl] at ct
  have da : ∀ v ∈ A, degree F v = 10 := fun v hv => hd v (mem_filter.mp hv).1
  rw [sum_eq_card_nsmul da, smul_eq_mul, Nat.mul_comm A.card] at deg
  obtain ⟨p,inside,cross⟩ := child_bound hp ht hlr hlru (mixed_children hf hc i j)
  obtain ⟨ha,hb,hl,_,hy⟩ := Parity.saturation h12 (both_nonempty ne i) hm hi htie ct deg
    (one_bound hf hp hc i) inside cross
  exact impossible_full hf hp hc i j ha hb hl hy

#print axioms no_regular_twelve

end
end Triangles16
