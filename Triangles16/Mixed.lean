import Triangles16.Incidence
import Triangles16.Rotation

/-! 直角顶点与两种混色三角形的对应。标色只用于划分，三元组仍为原平面点。 -/
namespace Triangles16.Regular
open Finset
noncomputable section

def part (P : Finset Point) (f : Point → Bool) (i : Bool) :=
  P.filter fun v => f v = i

def ColorRule (P : Finset Point) (f g : Point → Bool) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Apex a b c →
    f b = f c ∧ (f a ≠ f b → g b ≠ g c)

variable {P A B L R T : Finset Point} {F : Family} {f g : Point → Bool} {i j : Bool}

theorem split_part (P : Finset Point) (f : Point → Bool) (i : Bool) :
    Disjoint (part P f i) (part P f (!i)) ∧ part P f i ∪ part P f (!i) = P := by
  constructor
  · refine disjoint_left.mpr fun v hv hv' => ?_
    have e := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2
    cases i <;> contradiction
  · ext v
    simp only [part, mem_union, mem_filter]
    cases i <;> cases f v <;> simp

theorem both_nonempty (h : ∃ u ∈ P, ∃ v ∈ P, f u ≠ f v) (i : Bool) :
    0 < (part P f i).card := by
  obtain ⟨u,hu,v,hv,ne⟩ := h
  apply card_pos.mpr
  have e : f u = i ∨ f v = i := by
    cases i <;> cases a : f u <;> cases b : f v <;> simp_all
  rcases e with e|e
  · exact ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
  · exact ⟨v,mem_filter.mpr ⟨hv,e⟩⟩

theorem swap_layer (hf : ∀ T ∈ F, T ⊆ P ∧ T.card = 3)
    (hd : Disjoint A B) (hu : A ∪ B = P) (k l : ℕ) (he : k + l = 3) :
    layer F A k = layer F B l := by
  apply filter_congr
  intro T hT
  have e := hits_add hd hu T
  rw [hits_full _ _ (hf T hT).1, (hf T hT).2] at e
  omega

private theorem hits_three (A : Finset Point) {a b c : Point}
    (h : ({a,b,c} : Finset Point).card = 3) :
    hits A {a,b,c} = (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) +
      (if c ∈ A then 1 else 0) := by
  obtain ⟨ab,ac,bc⟩ := card_triple_eq_three_iff.mp h
  rw [hits, inter_comm, ← filter_mem_eq_inter, card_filter, sum_insert (by simp [ab,ac]),
    sum_insert (by simp [bc]), sum_singleton, Nat.add_assoc]

/-- 第一层出现两个同侧点时，它们是两个锐角点，且第二层颜色相反。 -/
theorem mixed_shape (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hc : ColorRule P f g) (i : Bool) (T : Finset Point) (hT : T ∈ layer F (part P f i) 2) :
    ∃ a ∈ part P f (!i), ∃ b ∈ part P f i, ∃ c ∈ part P f i,
      T = {a,b,c} ∧ Apex a b c ∧ g b ≠ g c := by
  obtain ⟨hT,hk⟩ := mem_filter.mp hT
  obtain ⟨sub,sz,a,b,c,rfl,ap⟩ := (hf T).mp hT
  have ha := sub (show a ∈ ({a,b,c} : Finset Point) by simp)
  have hb := sub (show b ∈ ({a,b,c} : Finset Point) by simp)
  have hd := sub (show c ∈ ({a,b,c} : Finset Point) by simp)
  obtain ⟨eq,diff⟩ := hc a ha b hb c hd ap
  rw [hits_three _ sz] at hk
  simp only [part, mem_filter, ha, hb, hd, true_and, ← eq] at hk
  have e : f a ≠ i ∧ f b = i := by split_ifs at hk <;> simp_all
  have ea : f a = !i := by cases i <;> cases h : f a <;> simp_all
  exact ⟨a,mem_filter.mpr ⟨ha,ea⟩,b,mem_filter.mpr ⟨hb,e.2⟩,
    c,mem_filter.mpr ⟨hd,eq.symm.trans e.2⟩,rfl,ap,diff (fun h => e.1 (h.trans e.2))⟩

theorem mixed_children (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hc : ColorRule P f g) (i j : Bool) (T : Finset Point)
    (hT : T ∈ layer F (part P f i) 2) :
    hits (part (part P f i) g j) T = 1 ∧ hits (part (part P f i) g (!j)) T = 1 := by
  have sz := ((hf T).mp (mem_filter.mp hT).1).2.1
  obtain ⟨a,ha,b,hb,c,hd,rfl,_,diff⟩ := mixed_shape hf hc i T hT
  have na := disjoint_left.mp (split_part P f i).1.symm ha
  have aux (k : Bool) : hits (part (part P f i) g k) {a,b,c} = 1 := by
    rw [hits_three _ sz]
    change (if a ∈ (part P f i).filter _ then 1 else 0) +
      (if b ∈ (part P f i).filter _ then 1 else 0) +
      (if c ∈ (part P f i).filter _ then 1 else 0) = 1
    simp only [mem_filter, na,hb,hd, false_and, true_and, ite_false, zero_add]
    revert diff
    cases k <;> cases g b <;> cases g c <;> decide
  exact ⟨aux j,aux (!j)⟩

private theorem apex_swap {a b c : Point} (h : Apex a b c) : Apex a c b :=
  ⟨h.2.1 ▸ h.1, h.2.1.symm, by rw [mul_comm, mul_comm (c.2-a.2)]; exact h.2.2⟩

theorem mixed_apex (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hc : ColorRule P f g) (i : Bool) {v w : Point}
    (hv : v ∈ part P f i) (hw : w ∈ part P f i) (hne : v ≠ w)
    (T : Finset Point) (hT : T ∈ layer F (part P f i) 2) (hvT : v ∈ T) (hwT : w ∈ T) :
    ∃ z ∈ part P f (!i), T = {z,v,w} ∧ Apex z v w := by
  obtain ⟨a,ha,b,_,c,_,rfl,ap,_⟩ := mixed_shape hf hc i T hT
  have va := disjoint_iff_ne.mp (split_part P f i).1 _ hv _ ha
  have wa := disjoint_iff_ne.mp (split_part P f i).1 _ hw _ ha
  simp only [mem_insert, mem_singleton, va, wa, false_or] at hvT hwT
  refine ⟨a,ha,?_⟩
  rcases hvT with rfl|rfl <;> rcases hwT with rfl|rfl
  · contradiction
  · exact ⟨rfl,ap⟩
  · exact ⟨by rw [pair_comm],apex_swap ap⟩
  · contradiction

end
end Triangles16.Regular
