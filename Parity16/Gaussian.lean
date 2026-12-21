import Parity16.Intrinsic

/-! Sections 1 and 2. Normalize an actual set of Gaussian integers by
translation and division by 1+i. The induction measure is the squared
distance of any one chosen pair. -/
namespace Triangles16.Parity
open Hand Finset
open scoped Classical
noncomputable section

export Intrinsic (digit Primitive)

def normSq (p q : Z) := (p.1-q.1)^2 + (p.2-q.2)^2

theorem norm_cast (p q : Z) :
    (normSq p q : ℝ) = squaredDist (emb p) (emb q) := by
  simp [squaredDist,emb_apply,normSq]

private def half (a : Z) (p : Point) : Point :=
  ((p.1-a.1+(p.2-a.2))/2,(p.2-a.2-(p.1-a.1))/2)

private def shrink (a : Z) : SimMap where
  emb := ⟨half a,by
    intro p q h
    obtain ⟨x,y⟩ := Prod.mk.inj (show half a p = half a q from h)
    apply Prod.ext <;> linarith⟩
  scale := 1/2
  pos := by norm_num
  dist p q := by
    change squaredDist (half a p) (half a q) = _ * squaredDist p q
    simp only [squaredDist,half]
    ring

private def quotient (a z : Z) : Z :=
  ((z.1-a.1+(z.2-a.2))/2,(z.2-a.2-(z.1-a.1))/2)

private theorem divides {a z : Z} (h : digit a = digit z) :
    (shrink a).emb (emb z) = emb (quotient a z) := by
  unfold digit at h
  change half a (emb z) = _
  simp only [half,emb_apply,quotient,Prod.mk.injEq]
  constructor <;> rw [div_eq_iff (by norm_num)] <;> exact_mod_cast (by omega)

theorem normalize (P : Shape) (size : 2 ≤ P.card) :
    ∃ L : Shape, Primitive L ∧ Fits (plane P) L := by
  have aux (n : ℕ) : ∀ (S : Shape) (a b : Z), a ∈ S → b ∈ S → a ≠ b →
      normSq a b = (n : ℤ) → ∃ L, Primitive L ∧ Fits (plane S) L := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S a b ha hb ne eq
      by_cases p : Primitive S
      · let idSim : SimMap := ⟨Function.Embedding.refl _,1,by norm_num,fun _ _ => by simp⟩
        exact ⟨S,p,idSim,by ext x; simp [idSim]⟩
      have mono (z) (hz : z ∈ S) : digit a = digit z :=
        by_contra fun e => p ⟨a,ha,z,hz,e⟩
      let L := S.image (quotient a)
      have mapL : (plane S).map (shrink a).emb = plane L := by
        ext x
        simp only [plane,L,mem_map,mem_image]
        constructor
        · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
          exact ⟨_,⟨z,hz,rfl⟩,(divides (mono z hz)).symm⟩
        rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        exact ⟨_,⟨z,hz,rfl⟩,divides (mono z hz)⟩
      have diff : quotient a a ≠ quotient a b := by
        intro h
        apply ne
        apply emb.injective
        apply (shrink a).emb.injective
        rw [divides (mono a ha),divides (mono b hb),h]
      have dist := (shrink a).dist (emb a) (emb b)
      rw [divides (mono a ha),divides (mono b hb),← norm_cast,← norm_cast] at dist
      change (_ : ℝ) = (1/2:ℝ) * _ at dist
      have less : 2 * normSq (quotient a a) (quotient a b) = normSq a b := by
        have t : (2:ℝ) * normSq (quotient a a) (quotient a b) = normSq a b := by
          linarith only [dist]
        exact_mod_cast t
      have pos : 0 < normSq a b := by
        unfold normSq
        by_cases h : a.1 = b.1
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun y => ne (Prod.ext h y))))
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
      obtain ⟨R,pr,fit⟩ := ih (normSq (quotient a a) (quotient a b)).toNat
        (by omega) L _ _ (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) diff (by omega)
      exact ⟨R,pr,(fits_map (shrink a) _ R).mp (mapL.symm ▸ fit)⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have nn : 0 ≤ normSq x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact aux (normSq x y).toNat P x y hx hy ne (by omega)

/-- A rational coordinate functional which is the identity on integer labels. -/
private theorem retract : ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ n : ℤ, L n = (n : ℚ) := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have ex : ∃ i, B.coord i 1 ≠ 0 := by
    by_contra! h
    apply one_ne_zero (α := ℝ)
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext h
  obtain ⟨i,d⟩ := ex
  let f := B.coord i
  let L := (f 1)⁻¹ • f
  have t : L 1 = 1 := by
    change (f 1)⁻¹ * f 1 = 1
    exact inv_mul_cancel₀ d
  refine ⟨L,fun n => ?_⟩
  simpa [t] using L.map_smul (n : ℚ) (1 : ℝ)

theorem lattice_chart (P : Shape) :
    ∃ g : Colour.Chart (plane P), ∀ x ∈ P, g.col (emb x) = decide (digit x = 0) := by
  obtain ⟨f,hf⟩ := retract
  let r := Function.invFun emb
  have a (x : Z) : r (emb x) = x := Function.leftInverse_invFun emb.injective x
  let g : Colour.Chart (plane P) := {
    X := fun p => f p.1
    Y := fun p => f p.2
    x := fun p => (r p).1
    y := fun p => (r p).2
    rot := fun x y => by simp [quarter]
    fx := by
      intro p hp
      obtain ⟨x,_,rfl⟩ := mem_map.mp hp
      rw [a]
      exact hf x.1
    fy := by
      intro p hp
      obtain ⟨x,_,rfl⟩ := mem_map.mp hp
      rw [a]
      exact hf x.2 }
  refine ⟨g,fun x _ => ?_⟩
  rw [Colour.Chart.col,decide_eq_decide]
  simp only [g,a,digit]

theorem primitive_split {P : Shape} (p : Primitive P) :
    ∃ U V, Split (plane P) U V ∧ ∀ x ∈ P, ∀ y ∈ P,
      (emb x ∈ U ↔ emb y ∈ U) ↔ digit x = digit y := by
  obtain ⟨g,t⟩ := lattice_chart P
  obtain ⟨x,hx,y,hy,d⟩ := p
  let A := (plane P).filter fun z => g.col z = g.col (emb x)
  let B := (plane P).filter fun z => g.col z ≠ g.col (emb x)
  have ha : A.Nonempty := ⟨emb x,mem_filter.mpr ⟨emb_mem.mpr hx,rfl⟩⟩
  have hb : B.Nonempty := by
    refine ⟨emb y,mem_filter.mpr ⟨emb_mem.mpr hy,?_⟩⟩
    rw [t _ hx,t _ hy,ne_eq,decide_eq_decide]
    unfold digit at *
    omega
  have dj : Disjoint A B := disjoint_left.mpr fun _ h k => (mem_filter.mp k).2 (mem_filter.mp h).2
  have all : A ∪ B = plane P := by
    ext z
    by_cases e : g.col z = g.col (emb x) <;> simp [A,B,e]
  have diff (a) (i : a ∈ A) (b) (j : b ∈ B) : g.col a ≠ g.col b :=
    fun e => (mem_filter.mp j).2 (e.symm.trans (mem_filter.mp i).2)
  rcases le_total A.card B.card with l|l
  · refine ⟨A,B,⟨dj,all,ha,hb,l,g,diff⟩,?_⟩
    intro a i b j
    simp only [A,mem_filter,emb_mem,i,j,true_and,t _ i,t _ j,t _ hx,decide_eq_decide]
    unfold digit
    omega
  refine ⟨B,A,⟨dj.symm,(union_comm _ _).trans all,hb,ha,l,g,
    fun a i b j => (diff b j a i).symm⟩,?_⟩
  intro a i b j
  simp only [B,mem_filter,emb_mem,i,j,true_and,t _ i,t _ j,t _ hx,ne_eq,decide_eq_decide]
  unfold digit
  omega

#print axioms normalize
#print axioms primitive_split
end
end Triangles16.Parity
