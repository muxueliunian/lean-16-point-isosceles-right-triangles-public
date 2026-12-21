import Hand16.Transfer

/-! Frames for normalizing explicit configurations. An ordered segment
determines a direct similarity, or a reflected one if the orientation
is to be reversed. -/
namespace Triangles16.Hand
open Finset
noncomputable section

private def linear (p x : Point) : Point :=
  (p.1*x.1 - p.2*x.2, p.2*x.1 + p.1*x.2)

private theorem dist_positive {x y : Point} (h : x ≠ y) : 0 < squaredDist x y := by
  by_contra! z
  unfold squaredDist at z
  have hx : (x.1-y.1)^2 = 0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  have hy : (x.2-y.2)^2 = 0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)))

private theorem from_axis {a b : Point} (ab : a ≠ b) :
    ∃ e : SimMap, e.emb (0,0) = a ∧ e.emb (1,0) = b ∧
      ∀ x y, e.emb (quarter x y) = quarter (e.emb x) (e.emb y) := by
  let f (x : Point) := a + linear (b-a) x
  have dist (x y : Point) : squaredDist (f x) (f y) = squaredDist a b * squaredDist x y := by
    simp only [squaredDist,f,linear,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    ring
  have inj : Function.Injective f := by
    intro x y e
    by_contra xy
    have h := mul_pos (dist_positive ab) (dist_positive xy)
    rw [← dist,e] at h
    simp [squaredDist] at h
  refine ⟨⟨⟨f,inj⟩,_,dist_positive ab,dist⟩,?_,?_,?_⟩
  · change f (0,0) = a
    ext <;> simp [f,linear]
  · change f (1,0) = b
    ext <;> simp [f,linear]
  · intro x y
    change f (quarter x y) = quarter (f x) (f y)
    ext <;> simp only [quarter,f,linear,Prod.fst_add,Prod.snd_add] <;> ring

/-- Normalize any ordered segment to another one, preserving orientation. -/
theorem pair_frame {a b c d : Point} (ab : a ≠ b) (cd : c ≠ d) :
    ∃ e : SimMap, e.emb a = c ∧ e.emb b = d ∧
      ∀ x y, e.emb (quarter x y) = quarter (e.emb x) (e.emb y) := by
  obtain ⟨f,fa,fb,rot⟩ := from_axis ab
  obtain ⟨g,left,right⟩ := f.exists_inverse
  obtain ⟨t,tc,td,turn⟩ := from_axis cd
  have back (x y : Point) : g.emb (quarter x y) = quarter (g.emb x) (g.emb y) := by
    apply f.emb.injective
    rw [right _,rot,right _,right _]
  refine ⟨g.thenMap t,?_,?_,?_⟩
  · change t.emb (g.emb a) = c
    rw [← fa,left _,tc]
  · change t.emb (g.emb b) = d
    rw [← fb,left _,td]
  · intro x y
    change t.emb (g.emb (quarter x y)) = quarter (t.emb (g.emb x)) (t.emb (g.emb y))
    rw [back,turn]

private def reflect : SimMap where
  emb := ⟨fun p => (p.1,-p.2),by
    intro p q e
    simp only [Prod.mk.injEq,neg_inj] at e
    exact Prod.ext e.1 e.2⟩
  scale := 1
  pos := zero_lt_one
  dist a b := by
    change squaredDist (a.1,-a.2) (b.1,-b.2) = 1 * squaredDist a b
    simp only [squaredDist]
    ring

/-- Match the same ordered endpoints while reversing the two orientations. -/
theorem pair_reflected {a b c d : Point} (ab : a ≠ b) (cd : c ≠ d) :
    ∃ e : SimMap, e.emb a = c ∧ e.emb b = d ∧
      ∀ x y, quarter (e.emb x) (e.emb (quarter x y)) = e.emb y := by
  obtain ⟨f,hx,hy,rot⟩ := pair_frame (reflect.emb.injective.ne ab) cd
  refine ⟨reflect.thenMap f,hx,hy,?_⟩
  intro x y
  change quarter (f.emb (reflect.emb x)) (f.emb (reflect.emb (quarter x y))) = f.emb (reflect.emb y)
  rw [← rot]
  apply congrArg f.emb
  change quarter (x.1,-x.2) ((quarter x y).1,-(quarter x y).2) = (y.1,-y.2)
  ext <;> simp only [quarter] <;> ring

theorem plane_tri : plane tri = {(0,0),(1,0),(0,1)} := by
  simp [plane,tri,emb_apply]

theorem fits_tri {S : Cloud} (t : IsRightIsosceles S) : Fits S tri := by
  have direct (a b : Point) (ne : a ≠ b) : Fits {a,b,quarter a b} tri := by
    obtain ⟨e,p,q,rot⟩ := pair_frame ne (by norm_num : ((0,0) : Point) ≠ (1,0))
    refine ⟨e,?_⟩
    rw [map_insert,map_insert,map_singleton,rot,p,q,plane_tri]
    norm_num [quarter]
  obtain ⟨_,a,b,c,rfl,ap⟩ := t
  have h : Apex a b c := ap
  obtain ⟨ab,ac,_⟩ := apex_ne h
  rcases apex_quarter h with p|q
  · rw [← p]
    exact direct _ _ ab
  · rw [pair_comm b c,← q]
    exact direct _ _ ac

#print axioms pair_frame
#print axioms pair_reflected
#print axioms fits_tri
end
end Triangles16.Hand
