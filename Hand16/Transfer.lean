import Hand16.Shapes
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Transfer the internal count and all external right angles through a
plane similarity. A reflection swaps the two directed hypotenuses. -/
namespace Triangles16.Hand
open Finset
noncomputable section
open scoped Classical

/-- The two legs at a vertex in S cannot end in different colour classes. -/
def Apart (S C : Cloud) : Prop :=
  Disjoint S C ∧ ∀ a ∈ S, ∀ x ∈ S, ∀ z ∈ C, ¬Apex a x z

theorem Apart.map {S C : Cloud} (h : Apart S C) (e : SimMap) :
    Apart (S.map e.emb) (C.map e.emb) := by
  constructor
  · apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    exact disjoint_left.mp h.1 hx ((mem_map' e.emb).mp hq)
  · intro a ha x hx z hz
    obtain ⟨a',ma,rfl⟩ := mem_map.mp ha
    obtain ⟨x',mx,rfl⟩ := mem_map.mp hx
    obtain ⟨z',mz,rfl⟩ := mem_map.mp hz
    exact fun t => h.2 _ ma _ mx _ mz ((e.apex _ _ _).mp t)

theorem mapped_centers (e : SimMap) {x y : Point} (xy : x ≠ y) :
    (e.emb (center x y) = center (e.emb x) (e.emb y) ∧
     e.emb (center y x) = center (e.emb y) (e.emb x)) ∨
    (e.emb (center x y) = center (e.emb y) (e.emb x) ∧
     e.emb (center y x) = center (e.emb x) (e.emb y)) := by
  have either {a b : Point} (ab : a ≠ b) :
      e.emb (center a b) = center (e.emb a) (e.emb b) ∨
      e.emb (center a b) = center (e.emb b) (e.emb a) := by
    rcases apex_quarter ((e.apex _ _ _).mpr (center_apex ab)) with p|q
    · exact .inl (center_eq_iff.mpr p).symm
    · exact .inr (center_eq_iff.mpr q).symm
  have ne := e.emb.injective.ne (center_ne_swap xy)
  rcases either xy with p | p <;> rcases either xy.symm with q | q
  · exact .inl ⟨p,q⟩
  · exact (ne (p.trans q.symm)).elim
  · exact (ne (p.trans q.symm)).elim
  · exact .inr ⟨p,q⟩

private def hit (C : Cloud) (x y : Point) : ℕ :=
  if x ≠ y ∧ center x y ∈ C then 1 else 0

private theorem both_orders (S C : Cloud) :
    gain S C + gain S C = ∑ x ∈ S, ∑ y ∈ S, (hit C x y + hit C y x) := by
  have s : gain S C = ∑ x ∈ S, ∑ y ∈ S, hit C x y := by
    rw [gain,edges,card_filter,sum_product]
    rfl
  rw [s]
  simp only [sum_add_distrib]
  exact congrArg (fun v => (∑ x ∈ S, ∑ y ∈ S, hit C x y) + v) sum_comm

theorem gain_map (e : SimMap) (S C : Cloud) :
    gain (S.map e.emb) (C.map e.emb) = gain S C := by
  have eq : gain (S.map e.emb) (C.map e.emb) + gain (S.map e.emb) (C.map e.emb) =
      gain S C + gain S C := by
    rw [both_orders,both_orders,sum_map]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_map]
    refine sum_congr rfl fun y _ => ?_
    by_cases xy : x = y
    · simp [hit,xy]
    have xy : x ≠ y := xy
    have ne := e.emb.injective.ne xy
    rcases mapped_centers e xy with ⟨p,q⟩ | ⟨p,q⟩
    · simp [hit,← p,← q,xy,xy.symm,ne,ne.symm]
    · rw [Nat.add_comm]
      simp [hit,← p,← q,xy,xy.symm,ne,ne.symm]
  omega

theorem total_map (e : SimMap) (S C : Cloud) :
    total (S.map e.emb) (C.map e.emb) = total S C := by
  rw [total,total,score_map,gain_map]

theorem fits_map (e : SimMap) (S : Cloud) (L : Shape) :
    Fits (S.map e.emb) L ↔ Fits S L := by
  constructor
  · rintro ⟨f,h⟩
    rw [map_map] at h
    exact ⟨e.thenMap f,h⟩
  rintro ⟨f,h⟩
  obtain ⟨g,left,_⟩ := e.exists_inverse
  have back : (S.map e.emb).map g.emb = S := by
    rw [map_map]
    ext p
    simp [mem_map,Function.Embedding.trans_apply,show ∀ x, g.emb (e.emb x) = x from left]
  refine ⟨g.thenMap f,?_⟩
  change (S.map e.emb).map (g.emb.trans f.emb) = _
  rw [← map_map,back,h]

#print axioms Apart.map
#print axioms gain_map
#print axioms total_map
#print axioms fits_map
end
end Triangles16.Hand
