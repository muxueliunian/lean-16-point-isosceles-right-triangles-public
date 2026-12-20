import Triangles16

/-!
用三边长度和全平面双射复述并核对题意。命题的定义不引用项目里的几何谓词、
相似映射结构、代表表或分数门槛。证明部分调用主定理。
-/
namespace Verify16
open scoped Classical

abbrev Plane := ℝ × ℝ

noncomputable def d2 (a b : Plane) : ℝ :=
  (a.1-b.1)^2 + (a.2-b.2)^2

def bySides (T : Finset Plane) : Prop :=
  ∃ a b c : Plane, T = {a,b,c} ∧
    ∃ d : ℝ, 0 < d ∧ d2 a b = d ∧ d2 a c = d ∧ d2 b c = 2*d

noncomputable def count (P : Finset Plane) : ℕ :=
  ((P.powersetCard 3).filter bySides).card

private theorem sameTriangle {T : Finset Plane} (size : T.card = 3) :
    bySides T ↔ Triangles16.IsRightIsosceles T := by
  constructor
  · rintro ⟨a,b,c,h,d,pos,u,v,w⟩
    refine ⟨size,a,b,c,h,show 0 < d2 a b from u.symm ▸ pos,u.trans v.symm,?_⟩
    unfold d2 at u v w
    linarith only [u,v,w]
  · rintro ⟨_,a,b,c,h,pos,eq,orth⟩
    refine ⟨a,b,c,h,d2 a b,pos,rfl,eq.symm,?_⟩
    unfold Triangles16.squaredDist at eq
    unfold d2
    linarith only [eq,orth]

private theorem sameCount (P : Finset Plane) : count P = (Triangles16.triangles P).card := by
  unfold count Triangles16.triangles
  exact congrArg Finset.card (Finset.filter_congr fun _ m =>
    sameTriangle (Finset.mem_powersetCard.mp m).2)

/-- 有解、没有更高分、任意两组满分点之间有全平面双射，且所有距离平方同比缩放。 -/
theorem result :
    (∃ P : Finset Plane, P.card = 16 ∧ count P = 97) ∧
    (∀ P : Finset Plane, P.card = 16 → count P ≤ 97) ∧
    (∀ P Q : Finset Plane, P.card = 16 → Q.card = 16 → count P = 97 → count Q = 97 →
      ∃ f : Plane → Plane, Function.Bijective f ∧ ∃ k : ℝ, 0 < k ∧
        (∀ x y, d2 (f x) (f y) = k * d2 x y) ∧
        (∀ y, y ∈ Q ↔ ∃ x ∈ P, f x = y)) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨P,F,hp,hf,s⟩ := Triangles16.attainable_97
    rw [Triangles16.Cert.family_eq hf] at s
    exact ⟨P,hp,(sameCount P).trans s⟩
  · intro P hp
    rw [sameCount]
    exact Triangles16.upper_sixteen P hp
  · intro P Q hp hq sp sq
    rw [sameCount] at sp sq
    obtain ⟨e,eq⟩ := Triangles16.similar_extremizers hp hq sp sq
    obtain ⟨g,_,right⟩ := e.exists_inverse
    refine ⟨e.emb,⟨e.emb.injective,fun p => ⟨g.emb p,right p⟩⟩,e.scale,e.pos,e.dist,?_⟩
    intro y
    rw [← eq,Finset.mem_map]

end Verify16

#check Verify16.result
#print axioms Verify16.result
