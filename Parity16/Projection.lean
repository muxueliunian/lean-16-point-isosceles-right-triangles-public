import Parity16.Power
import Hand16.Colour
import Hand16.Witness

/-! Section 1. Separate a finite set by a rational linear functional on
the real coordinates, and clear denominators simultaneously. Injectivity
is needed also on the possible copies of the extremizer. -/
namespace Triangles16.Parity
open Finset Triangles16.Hand
open scoped Classical
noncomputable section

/-- The point a + (b-a)p in complex coordinates. -/
def place (a b p : Point) : Point :=
  (a.1 + (b.1-a.1)*p.1 - (b.2-a.2)*p.2, a.2 + (b.2-a.2)*p.1 + (b.1-a.1)*p.2)

def expanded (P : Cloud) : Cloud :=
  P ∪ ((P ×ˢ P) ×ˢ diamond).image (fun t => place t.1.1 t.1.2 (emb t.2))

namespace Projection

private theorem clear (S : Finset ℚ) :
    ∃ (n : ℕ) (z : ℚ → ℤ), 0 < n ∧ ∀ q ∈ S, (z q : ℚ) = (n : ℚ) * q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, by decide, by simp⟩
  | @insert q S _ ih =>
    obtain ⟨n, z, hn, hz⟩ := ih
    refine ⟨n * q.den, fun r => if r = q then (n : ℤ) * q.num else (q.den : ℤ) * z r,
      Nat.mul_pos hn q.den_pos, ?_⟩
    intro r hr
    by_cases eq : r = q
    · subst r
      simp only [ite_true, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
        mul_assoc, Rat.den_mul_eq_num]
    · simp only [if_neg eq, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
        hz r ((Finset.mem_insert.mp hr).resolve_left eq)]
      ring

private theorem separate (T : Finset ℝ) :
    ∃ (L : ℝ →ₗ[ℚ] ℚ) (z : ℝ → ℤ), Set.InjOn L ↑T ∧ ∀ x ∈ T, L x = z x := by
  obtain ⟨F,hF⟩ := avoid_by_powers ((T ×ˢ T).image fun t => t.1 - t.2)
  obtain ⟨n,z,hn,hz⟩ := clear (T.image F)
  refine ⟨(n : ℚ) • F,fun x => z (F x),?_,fun x hx => (hz _ (mem_image_of_mem _ hx)).symm⟩
  intro x hx y hy e
  have h : F x = F y := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℚ) ≠ 0) e
  exact sub_eq_zero.mp (hF (x-y) (mem_image.mpr ⟨(x,y),mk_mem_product hx hy,rfl⟩)
    (by rw [map_sub,h,sub_self]))

private theorem times_int (L : ℝ →ₗ[ℚ] ℚ) (x : ℝ) (m : ℤ) :
    L (x * m) = L x * m := by
  simpa only [zsmul_eq_mul, mul_comm] using map_zsmul L m x

end Projection

/-- The two coordinate functions come from the same rational linear form.
Thus the map also commutes with multiplication by Gaussian integers. -/
theorem integer_projection (E : Cloud) :
    ∃ (f : Point → Point) (z : Point → Z), Set.InjOn f ↑E ∧
      (∀ p ∈ E, f p = emb (z p)) ∧
      (∀ a b, f (quarter a b) = quarter (f a) (f b)) ∧
      (∀ a b w, f (place a b (emb w)) = place (f a) (f b) (emb w)) := by
  obtain ⟨L,z,inj,hz⟩ := Projection.separate (E.image Prod.fst ∪ E.image Prod.snd)
  let f (p : Point) : Point := ((L p.1 : ℝ),(L p.2 : ℝ))
  refine ⟨f,fun p => (z p.1,z p.2),?_,?_,?_,?_⟩
  · intro p hp q hq e
    simp only [f,Prod.mk.injEq,Rat.cast_inj] at e
    exact Prod.ext (inj (mem_union_left _ (mem_image_of_mem _ hp))
      (mem_union_left _ (mem_image_of_mem _ hq)) e.1)
      (inj (mem_union_right _ (mem_image_of_mem _ hp))
        (mem_union_right _ (mem_image_of_mem _ hq)) e.2)
  · intro p hp
    simp [f,emb_apply,hz _ (mem_union_left _ (mem_image_of_mem Prod.fst hp)),
      hz _ (mem_union_right _ (mem_image_of_mem Prod.snd hp))]
  · intro a b
    simp [f,quarter]
  · intro a b w
    simp [f,place,emb_apply,Projection.times_int]

theorem score_projection {P : Cloud} {f : Point → Point} (inj : Set.InjOn f ↑P)
    (rot : ∀ a b, f (quarter a b) = quarter (f a) (f b)) :
    score P ≤ score (P.image f) := by
  change (edges P P).card ≤ (edges (P.image f) (P.image f)).card
  refine card_le_card_of_injOn (fun t => (f t.1,f t.2)) ?_ ?_
  · rintro ⟨x,y⟩ h
    have ⟨hx,hy,ne,hc⟩ := mem_edges.mp h
    have eq : center (f x) (f y) = f (center x y) := by
      apply center_eq_iff.mpr
      rw [← rot,quarter_center_left]
    exact mem_edges.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,
      fun e => ne (inj hx hy e),eq.symm ▸ mem_image_of_mem _ hc⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ g e
    exact Prod.ext (inj (mem_edges.mp h).1 (mem_edges.mp g).1 (congrArg Prod.fst e))
      (inj (mem_edges.mp h).2.1 (mem_edges.mp g).2.1 (congrArg Prod.snd e))

namespace Projection

private def mirror : SimMap where
  emb := ⟨fun p => (-p.1,p.2),by
    intro p q e
    simp only [Prod.mk.injEq,neg_inj] at e
    exact Prod.ext e.1 e.2⟩
  scale := 1
  pos := zero_lt_one
  dist a b := by
    change squaredDist (-a.1,a.2) (-b.1,b.2) = 1 * squaredDist a b
    unfold squaredDist
    ring

private theorem mirror_W : W.map mirror.emb = W := by
  have closed (p : Point) (hp : p ∈ W) : mirror.emb p ∈ W := by
    obtain ⟨x,y,rfl,n,e⟩ := (W_formula p).mp hp
    apply (W_formula _).mpr
    refine ⟨-x,y,?_,by rw [abs_neg]; exact n,?_⟩
    · change (-(x : ℝ),(y : ℝ)) = _
      rw [Int.cast_neg]
    · simpa using e
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact closed x hx
  intro h
  refine mem_map.mpr ⟨mirror.emb p,closed p h,?_⟩
  change (- -p.1,p.2) = p
  rw [neg_neg]

/-- Reflect the model, if necessary, to put the upward unit vector
on the positive quarter-turn side of the chosen horizontal axis. -/
private theorem aligned {Q : Cloud} (fit : Fits Q diamond) :
    ∃ a ∈ Q, ∃ b ∈ Q, ∃ e : SimMap, Q.map e.emb = W ∧
      e.emb a = (0,0) ∧ e.emb b = (1,0) ∧ e.emb (quarter a b) = (0,1) := by
  obtain ⟨e,he⟩ := fit
  change Q.map e.emb = W at he
  have axis (z : Z) (hz : z ∈ diamond) : emb z ∈ Q.map e.emb := by
    rw [he]; exact emb_mem.mpr hz
  obtain ⟨a,ha,A⟩ := mem_map.mp (axis (0,0) (by decide +kernel))
  obtain ⟨b,hb,B⟩ := mem_map.mp (axis (1,0) (by decide +kernel))
  obtain ⟨d,hd,D⟩ := mem_map.mp (axis (-1,0) (by decide +kernel))
  obtain ⟨c,_,C⟩ := mem_map.mp (axis (0,1) (by decide +kernel))
  norm_num [emb_apply] at A B C D
  have ab : Apex a b c := (e.apex a b c).mp (by rw [A,B,C]; norm_num [Apex,squaredDist])
  have ad : Apex a d c := (e.apex a d c).mp (by rw [A,D,C]; norm_num [Apex,squaredDist])
  rcases apex_quarter ab with hb'|hb'
  · exact ⟨a,ha,b,hb,e,he,A,B,by rw [hb',C]⟩
  rcases apex_quarter ad with hd'|hd'
  · refine ⟨a,ha,d,hd,e.thenMap mirror,?_,?_,?_,?_⟩
    · change Q.map (e.emb.trans mirror.emb) = W
      rw [← map_map,he,mirror_W]
    · change (-(e.emb a).1,(e.emb a).2) = _
      simp [A]
    · change (-(e.emb d).1,(e.emb d).2) = _
      simp [D]
    · change (-(e.emb (quarter a d)).1,(e.emb (quarter a d)).2) = _
      simp [hd',C]
  have bad := congrArg e.emb (hb'.symm.trans hd')
  rw [B,D] at bad
  norm_num at bad

private theorem place_dist (a b p q : Point) :
    squaredDist (place a b p) (place a b q) = squaredDist a b * squaredDist p q := by
  simp only [place,squaredDist]
  ring

private theorem aligned_place {a b : Point} {e : SimMap} (A : e.emb a = (0,0))
    (B : e.emb b = (1,0)) (C : e.emb (quarter a b) = (0,1)) (p : Point) :
    e.emb (place a b p) = p := by
  have scale : e.scale * squaredDist a b = 1 := by
    rw [← e.dist,A,B]; norm_num [squaredDist]
  have dist (q : Point) :
      squaredDist (e.emb (place a b p)) (e.emb (place a b q)) = squaredDist p q := by
    rw [e.dist,place_dist,← mul_assoc,scale,one_mul]
  have o := dist (0,0)
  have x := dist (1,0)
  have y := dist (0,1)
  rw [show place a b (0,0) = a by ext <;> simp [place],A] at o
  rw [show place a b (1,0) = b by ext <;> simp [place],B] at x
  rw [show place a b (0,1) = quarter a b by ext <;> simp [place,quarter],C] at y
  simp only [squaredDist] at o x y
  apply Prod.ext <;> linarith only [o,x,y]

private theorem positive {a b : Point} (h : a ≠ b) : 0 < squaredDist a b := by
  by_contra! low
  unfold squaredDist at low
  have hx : (a.1-b.1)^2 = 0 := by linarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  have hy : (a.2-b.2)^2 = 0 := by linarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)))

private def similarity (a b : Point) (h : a ≠ b) : SimMap where
  emb := ⟨place a b,by
    intro p q eq
    by_contra ne
    have t := mul_pos (positive h) (positive ne)
    rw [← place_dist,eq] at t
    simp [squaredDist] at t⟩
  scale := squaredDist a b
  pos := positive h
  dist := place_dist a b

end Projection

/-- Equality reflects back through the projection because the whole
candidate copy and the original set were separated simultaneously. -/
theorem lift_diamond {P : Cloud} {f : Point → Point} (n : P.card = 16)
    (inj : Set.InjOn f ↑(expanded P))
    (lin : ∀ a b w, f (place a b (emb w)) = place (f a) (f b) (emb w))
    (fit : Fits (P.image f) diamond) : Fits P diamond := by
  obtain ⟨u,hu,v,hv,e,he,A,B,C⟩ := Projection.aligned fit
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  have ne : a ≠ b := by
    intro eq
    rw [eq,B] at A
    norm_num at A
  let g := Projection.similarity a b ne
  have sub : W.map g.emb ⊆ P := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hp
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    have m : emb w ∈ (P.image f).map e.emb := by rw [he]; exact emb_mem.mpr hw
    obtain ⟨x,hx,eq⟩ := mem_map.mp m
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    have hit : f (place a b (emb w)) = f q := by
      rw [lin]
      exact e.emb.injective ((Projection.aligned_place A B C (emb w)).trans eq.symm)
    have mem : place a b (emb w) ∈ expanded P :=
      mem_union_right _ (mem_image.mpr ⟨((a,b),w),mk_mem_product (mk_mem_product ha hb) hw,rfl⟩)
    have back : place a b (emb w) = q := inj mem (mem_union_left _ hq) hit
    change place a b (emb w) ∈ P
    rw [back]
    exact hq
  have eq : W.map g.emb = P := eq_of_subset_of_card_le sub (by rw [card_map,n,W_card])
  obtain ⟨t,left,_⟩ := g.exists_inverse
  refine ⟨t,?_⟩
  change P.map t.emb = W
  rw [← eq,map_map]
  ext p
  simp [mem_map,Function.Embedding.trans_apply,show ∀ x, t.emb (g.emb x) = x from left]

/-- It suffices to force the prescribed similarity class for integer sets
whose count is at least 97. The projection may create extra triangles. -/
theorem reduce_to_lattice
    (lattice : ∀ S : Shape, S.card = 16 → 97 ≤ score (plane S) → Fits (plane S) diamond)
    (P : Cloud) (n : P.card = 16) (hi : 97 ≤ score P) : Fits P diamond := by
  obtain ⟨f,z,inj,grid,rot,lin⟩ := integer_projection (expanded P)
  have sub : P ⊆ expanded P := fun _ h => mem_union_left _ h
  have mono : Set.InjOn f ↑P := fun _ hx _ hy => inj (sub hx) (sub hy)
  have im : plane (P.image z) = P.image f := by
    ext q
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_map.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨p,hp,grid p (sub hp)⟩
    intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [grid p (sub hp)]
    exact emb_mem.mpr (mem_image_of_mem _ hp)
  apply lift_diamond n inj lin
  rw [← im]
  apply lattice
  · rw [← plane_card,im,card_image_of_injOn mono,n]
  · rw [im]
    exact hi.trans (score_projection mono rot)

#print axioms integer_projection
#print axioms score_projection
#print axioms lift_diamond
#print axioms reduce_to_lattice
end
end Triangles16.Parity
