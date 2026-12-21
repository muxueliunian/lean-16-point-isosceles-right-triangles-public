import Hand16.Transfer

/-! Direct comparisons of the explicit shapes in the hand proof. -/
namespace Triangles16.Hand
open Finset

structure Motion where
  a : ℤ
  b : ℤ
  x : ℤ
  y : ℤ
  flip : Bool
  den : ℤ

def Motion.act (t : Motion) (p : Z) : Z :=
  let w := if t.flip then -p.2 else p.2
  (t.a*p.1 - t.b*w + t.x, t.b*p.1 + t.a*w + t.y)

def Motion.matchesShape (t : Motion) (L R : Shape) : Bool :=
  decide ((t.a ≠ 0 ∨ t.b ≠ 0) ∧ 0 < t.den ∧
    L.image t.act = R.image (fun p => (t.den*p.1,t.den*p.2)))

theorem Motion.sound {t : Motion} {L R : Shape} (ok : t.matchesShape L R = true) :
    Fits (plane L) R := by
  obtain ⟨ab,d,eq⟩ := of_decide_eq_true ok
  let f (p : Point) : Point :=
    let w := if t.flip then -p.2 else p.2
    (((t.a:ℝ)*p.1 - t.b*w + t.x) / t.den,(t.b*p.1 + t.a*w + t.y) / t.den)
  let k : ℝ := ((t.a:ℝ)^2 + (t.b:ℝ)^2) / (t.den:ℝ)^2
  have pd : (0:ℝ) < t.den := by exact_mod_cast d
  have pos : 0 < k := by
    apply div_pos _ (pow_pos pd _)
    rcases ab with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast h))
  have scalar (p q : Point) : squaredDist (f p) (f q) = k * squaredDist p q := by
    cases h : t.flip <;> simp only [k,f,h,squaredDist,Bool.false_eq_true,if_true,if_false] <;>
      simp only [div_eq_mul_inv] <;> ring
  have inj : Function.Injective f := by
    intro p q e
    have h := scalar p q
    rw [e] at h
    have z : squaredDist p q = 0 := (mul_eq_zero.mp
      (show k * squaredDist p q = 0 by rw [← h]; simp [squaredDist])).resolve_left pos.ne'
    unfold squaredDist at z
    apply Prod.ext
    · have : (p.1-q.1)^2 = 0 := by linarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    · have : (p.2-q.2)^2 = 0 := by linarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  let e : SimMap := ⟨⟨f,inj⟩,k,pos,scalar⟩
  have hit (p q : Z) (h : t.act p = (t.den*q.1,t.den*q.2)) : e.emb (emb p) = emb q := by
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    change f (emb p) = emb q
    apply Prod.ext
    · simp only [f,emb_apply]
      rw [div_eq_iff pd.ne',mul_comm (q.1 : ℝ)]
      cases b : t.flip <;> simp [act,b] at hf ⊢ <;> exact_mod_cast hf
    · simp only [f,emb_apply]
      rw [div_eq_iff pd.ne',mul_comm (q.2 : ℝ)]
      cases b : t.flip <;> simp [act,b] at hs ⊢ <;> exact_mod_cast hs
  refine ⟨e,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    obtain ⟨q,hq,g⟩ := mem_image.mp (eq ▸ mem_image_of_mem t.act hp :
      t.act p ∈ R.image fun q => (t.den*q.1,t.den*q.2))
    rw [hit p q g.symm]
    exact emb_mem.mpr hq
  intro hz
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hz
  have m := mem_image_of_mem (fun p : Z => (t.den*p.1,t.den*p.2)) hq
  rw [← eq] at m
  obtain ⟨p,hp,g⟩ := mem_image.mp m
  exact mem_map.mpr ⟨emb p,emb_mem.mpr hp,hit p q g⟩

theorem Fits.by_motion {S : Cloud} {L R : Shape} {e : SimMap}
    (rep : S.map e.emb = plane L) (t : Motion) (ok : t.matchesShape L R = true) :
    Fits S R := by
  rw [← fits_map e S R,rep]
  exact Motion.sound ok

#print axioms Motion.sound
end Triangles16.Hand
