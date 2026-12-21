import Hand16.Hits
import Triangles16.Inverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count by directed hypotenuses. The direction records which of the two
possible centres occurs. This section works on the original real plane. -/
namespace Triangles16.Hand
open Finset
noncomputable section
open scoped Classical

abbrev Cloud := Finset Point

def edges (S C : Cloud) : Finset (Point × Point) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ center p.1 p.2 ∈ C

def gain (S C : Cloud) : ℕ := (edges S C).card
def score (S : Cloud) : ℕ := gain S S
def total (S C : Cloud) : ℕ := score S + gain S C

def faces (P : Cloud) := (P.powersetCard 3).filter IsRightIsosceles

theorem mem_faces {P T : Cloud} :
    T ∈ faces P ↔ T ⊆ P ∧ IsRightIsosceles T := by
  rw [faces,mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

theorem mem_edges {x y : Point} {S C : Cloud} :
    (x,y) ∈ edges S C ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ center x y ∈ C := by
  simp only [edges,mem_filter,mem_product,and_assoc]

theorem center_apex {x y : Point} (ne : x ≠ y) : Apex (center x y) x y := by
  have pos : 0 < squaredDist x y := by
    by_contra! h
    unfold squaredDist at h
    apply ne
    have a : (x.1-y.1)^2 = 0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
    have b : (x.2-y.2)^2 = 0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp a)) (sub_eq_zero.mp (sq_eq_zero_iff.mp b))
  have eq : squaredDist (center x y) x = squaredDist x y / 2 := by
    simp only [squaredDist,center]; ring
  refine ⟨by rw [eq]; exact half_pos pos,?_,?_⟩ <;> simp only [center,squaredDist] <;> ring

theorem apex_ne {a b c : Point} (h : Apex a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨pos,eq,ort⟩ := h
  refine ⟨?_,?_,?_⟩
  · rintro rfl; simp [squaredDist] at pos
  · rintro rfl; rw [eq] at pos; simp [squaredDist] at pos
  · rintro rfl; unfold squaredDist at pos; linarith

def faceOf (p : Point × Point) : Cloud := {center p.1 p.2,p.1,p.2}

theorem self_face {x y : Point} (ne : x ≠ y) : IsRightIsosceles (faceOf (x,y)) := by
  have h := center_apex ne
  exact ⟨card_triple_eq_three_iff.mpr (apex_ne h),_,_,_,rfl,h⟩

private theorem apex_unique {a b c d e f : Point} (h : Apex a b c) (h' : Apex d e f)
    (eq : ({a,b,c} : Cloud) = {d,e,f}) : a = d := by
  have ⟨ab,ac,bc⟩ := apex_ne h
  have ⟨de,df,ef⟩ := apex_ne h'
  have md : d ∈ ({a,b,c} : Cloud) := eq.symm ▸ (by simp : d ∈ ({d,e,f} : Cloud))
  have me : e ∈ ({a,b,c} : Cloud) := by rw [eq]; simp
  have mf : f ∈ ({a,b,c} : Cloud) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at md me mf
  obtain ⟨pos,le,rt⟩ := h
  obtain ⟨pos',le',rt'⟩ := h'
  unfold squaredDist at *
  rcases md with rfl|rfl|rfl
  · rfl
  all_goals rcases me with rfl|rfl|rfl <;> rcases mf with rfl|rfl|rfl <;>
    first | contradiction | exfalso; linarith

theorem score_eq (P : Cloud) : score P = (faces P).card := by
  have im : (edges P P).image faceOf = faces P := by
    ext T
    rw [mem_image,mem_faces]
    constructor
    · rintro ⟨⟨x,y⟩,p,rfl⟩
      obtain ⟨hx,hy,ne,h⟩ := mem_edges.mp p
      exact ⟨by simp [faceOf,insert_subset_iff,hx,hy,h],self_face ne⟩
    rintro ⟨s,_,a,b,c,rfl,t⟩
    have ⟨_,_,bc⟩ := apex_ne (show Apex a b c from t)
    have ha := s (mem_insert_self _ _)
    have hb := s (show b ∈ ({a,b,c} : Cloud) by simp)
    have hc := s (show c ∈ ({a,b,c} : Cloud) by simp)
    rcases apex_quarter (show Apex a b c from t) with h|h
    · have eq := center_eq_iff.mpr h
      exact ⟨(b,c),mem_edges.mpr ⟨hb,hc,bc,eq.symm ▸ ha⟩,by simp [faceOf,eq]⟩
    · have eq := center_eq_iff.mpr h
      exact ⟨(c,b),mem_edges.mpr ⟨hc,hb,bc.symm,eq.symm ▸ ha⟩,
        by simp only [faceOf,eq,pair_comm c b]⟩
  have inj : Set.InjOn faceOf ↑(edges P P) := by
    rintro ⟨x,y⟩ h ⟨u,v⟩ g eq
    have ne := (mem_edges.mp h).2.2.1
    have ne' := (mem_edges.mp g).2.2.1
    have t := center_apex ne
    have t' := center_apex ne'
    have same := apex_unique t t' eq
    have a : x ∈ faceOf (u,v) := by rw [← eq]; simp [faceOf]
    have b : y ∈ faceOf (u,v) := by rw [← eq]; simp [faceOf]
    simp only [faceOf,mem_insert,mem_singleton,← same] at a b
    have ⟨cx,cy,_⟩ := apex_ne t
    replace a := a.resolve_left cx.symm
    replace b := b.resolve_left cy.symm
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
      first | contradiction | rfl | exact (center_ne_swap ne same).elim
  rw [← im,card_image_of_injOn inj]
  rfl

theorem score_map (e : SimMap) (P : Cloud) : score (P.map e.emb) = score P := by
  rw [score_eq,score_eq,faces,powersetCard_map,filter_map,card_map]
  unfold faces
  congr 1
  exact filter_congr fun T _ => e.triangle T

theorem split_count {P U V : Cloud} (hd : Disjoint U V) (hu : U ∪ V = P)
    (same : ∀ a ∈ P, ∀ x ∈ P, ∀ y ∈ P, Apex a x y →
      (x ∈ U ∧ y ∈ U) ∨ (x ∈ V ∧ y ∈ V)) :
    score P = total U V + total V U := by
  have un : edges P P = edges U P ∪ edges V P := by
    ext ⟨x,y⟩
    rw [mem_union,mem_edges,mem_edges,mem_edges]
    constructor
    · rintro ⟨hx,hy,ne,hc⟩
      rcases same _ hc _ hx _ hy (center_apex ne) with h|h
      · exact Or.inl ⟨h.1,h.2,ne,hc⟩
      · exact Or.inr ⟨h.1,h.2,ne,hc⟩
    rw [← hu]
    simp only [mem_union]
    tauto
  have dis : Disjoint (edges U P) (edges V P) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h g
    exact disjoint_left.mp hd (mem_edges.mp h).1 (mem_edges.mp g).1
  have combine {B C : Cloud} (d : Disjoint B C) (e : B ∪ C = P) :
      (edges B P).card = total B C := by
    have add : edges B P = edges B B ∪ edges B C := by
      ext ⟨x,y⟩
      rw [mem_union,mem_edges,mem_edges,mem_edges,← e,mem_union]
      tauto
    have sep : Disjoint (edges B B) (edges B C) := by
      apply disjoint_left.mpr
      rintro ⟨x,y⟩ h g
      exact disjoint_left.mp d (mem_edges.mp h).2.2.2 (mem_edges.mp g).2.2.2
    rw [add,card_union_of_disjoint sep]
    rfl
  change (edges P P).card = _
  rw [un,card_union_of_disjoint dis,combine hd hu,combine hd.symm ((union_comm _ _).trans hu)]

#print axioms score_eq
#print axioms split_count
end
end Triangles16.Hand
