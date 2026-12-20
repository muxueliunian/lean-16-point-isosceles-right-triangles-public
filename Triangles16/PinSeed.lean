import Triangles16.CoreCases
import Triangles16.CommonAnchor
import Triangles16.Frames

/-! 两类例外都能用一对定位点和至多三轮六补点固定。 -/
namespace Triangles16.Frame
open Finset
open scoped Classical

noncomputable section
variable {P B C : Finset Point} {a u v b : Point}

/-- 已生成核心 B 之外抓住一对 u,v。反解只用两个已知点 a,b。
第二个点 b 也可以是能够从 B 生成的第九点。 -/
def Pinned (P B : Finset Point) : Prop :=
  ∃ a ∈ B, ∃ b ∈ step B, a ≠ b ∧
    ∃ u ∈ P \ B, ∃ v ∈ P \ B, u ≠ v ∧ v ∈ sixThirds a u ∧ b ∈ reach {a,u} 3

private theorem reorder (t : IsRightIsosceles {v,a,u}) : v ∈ sixThirds a u := by
  obtain ⟨va,vu,au⟩ := card_triple_eq_three_iff.mp t.1
  obtain ⟨w,hw,h⟩ := pair_completion t (show a ∈ ({v,a,u} : Finset Point) by simp)
    (by simp) au
  have m : v ∈ ({w,a,u} : Finset Point) := by rw [← h]; simp
  exact ((mem_insert.mp m).resolve_right (by simp [va,vu])).symm ▸ hw

theorem double_pin (h : DoubleAnchor P B) : Pinned P B := by
  obtain ⟨_,_,_,_,u,hu,v,hv,uv,a,ha,b,hb,ne,x,y⟩ := h
  have t := completion_triangle uv x
  rw [insert_comm a u, pair_comm a v, insert_comm u v, pair_comm u a] at t
  have loc := reorder t
  have h0 : a ∈ ({a,u} : Finset Point) := by simp
  have h1 : u ∈ ({a,u} : Finset Point) := by simp
  exact ⟨a,ha,b,keep hb,ne,u,hu,v,hv,uv,loc,keep (add (keep h1) (add h0 h1 loc) y)⟩

theorem full_four (size : C.card = 3) (out : a ∉ C)
    (full : (triangles (insert a C)).card = 4)
    (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) :
    v ∈ sixThirds a u := by
  have cap : ((insert a C).powersetCard 3).card = 4 := by
    rw [card_powersetCard,card_insert_of_notMem out,size]
    decide
  have all : triangles (insert a C) = (insert a C).powersetCard 3 :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [full,cap])
  have m : ({v,a,u} : Finset Point) ∈ triangles (insert a C) := by
    rw [all]
    refine mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hu,hv],
      card_triple_eq_three_iff.mpr ⟨?_,ne.symm,?_⟩⟩
    · exact fun h => out (h ▸ hv)
    · exact fun h => out (h.symm ▸ hu)
  exact reorder ((mem_triangles _ _).mp m).2

theorem block_pin (size : P.card = 8) (h : CommonAnchor P B)
    (ext : TwoSteps P) : ∃ a ∈ B, (triangles (insert a (P \ B))).card = 4 ∧
      ∃ b ∈ step B, a ≠ b ∧ ∃ u ∈ P \ B, b ∈ reach {a,u} 3 ∧
        (b ∈ B ∨ b ∈ reach {a,u} 2) := by
  obtain ⟨sub,_,_,five,core,score,a,ha,block⟩ := h
  obtain ⟨y,fresh,⟨u,hu,v,hv,ne,loc⟩,b,hb,ba,q,hq,bq,yq⟩ :=
    common_anchor size score sub five core ha block ext
  have rest : (P \ B).card = 3 := by rw [card_sdiff_of_subset sub,size,five]
  have out : a ∉ P \ B := fun x => (mem_sdiff.mp x).2 ha
  have vu := full_four rest out block hu hv ne
  have m0 : a ∈ ({a,u} : Finset Point) := by simp
  have m1 : u ∈ ({a,u} : Finset Point) := by simp
  have yy : y ∈ reach {a,u} 2 := add (keep m1) (add m0 m1 vu) loc
  by_cases qb : q ∈ B
  · exact ⟨a,ha,block,y,add hb qb yq,fun eq => fresh (eq ▸ sub ha),u,hu,keep yy,Or.inr yy⟩
  have q1 : q ∈ step {a,u} := by
    by_cases e : u = q
    · subst q; exact keep m1
    exact add m0 m1 (full_four rest out block hu (mem_sdiff.mpr ⟨hq,qb⟩) e)
  have t := completion_triangle bq yq
  rw [insert_comm y b] at t
  exact ⟨a,ha,block,b,keep hb,ba.symm,u,hu,add yy (keep q1) (reorder t),Or.inl hb⟩

theorem common_pin (size : P.card = 8) (h : CommonAnchor P B)
    (ext : TwoSteps P) : Pinned P B := by
  obtain ⟨a,ha,four,b,hb,ab,u,hu,loc,_⟩ := block_pin size h ext
  have rest : (P \ B).card = 3 := by rw [card_sdiff_of_subset h.1,size,h.2.2.2.1]
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((P \ B).erase u).card by
    rw [card_erase_of_mem hu,rest]; decide)
  obtain ⟨vu,vc⟩ := mem_erase.mp hv
  exact ⟨a,ha,b,hb,ab,u,hu,v,vc,vu.symm,
    full_four rest (fun e => (mem_sdiff.mp e).2 ha) four hu vc vu.symm,loc⟩

theorem seed_cases (size : P.card = 8) (red : Reduced P (triangles P))
    (score : 12 ≤ (triangles P).card) (grow : CanGrow P) (ext : TwoSteps P) :
    Generated P ∨ ∃ B ⊆ P, Generated B ∧
      ((B.card = 5 ∧ 5 ≤ (triangles B).card) ∨
       (B.card = 6 ∧ 10 ≤ (triangles B).card)) ∧ Pinned P B := by
  rcases core_cases size red score grow with g | ⟨B,h⟩ | ⟨B,h⟩
  · exact Or.inl g
  · exact Or.inr ⟨B,h.1,h.2.1,h.2.2.2.1,double_pin h⟩
  · exact Or.inr ⟨B,h.1,h.2.1,Or.inl ⟨h.2.2.2.1,by rw [h.2.2.2.2.1]; decide⟩,
      common_pin size h ext⟩

#print axioms seed_cases
end
end Triangles16.Frame
