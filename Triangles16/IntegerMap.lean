import Triangles16.Catalogue

/-! 代表表的相似变换证书。计算只用整数，正确性定理再给出实平面上的相似映射。 -/
namespace Triangles16.Cert
open Witness

/-- 可选地将 y 变号，复乘 a + b i，加 c + d i，最后整体除以 den。 -/
structure Transform where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  mirror : Bool
  den : ℕ

namespace Transform

private def numerator (s : Transform) (p : ZPoint) : ZPoint :=
  let y := if s.mirror then -p.2 else p.2
  (s.a * p.1 - s.b * y + s.c, s.b * p.1 + s.a * y + s.d)

private def scaled (s : Transform) (q : ZPoint) : ZPoint :=
  (q.1 * s.den, q.2 * s.den)

/-- 对照分子和目标坐标乘分母的结果。源点互异，单射及等长条件保证目标也互异。 -/
def check (s : Transform) (P Q : List ZPoint) : Bool :=
  decide (0 < s.den ∧ 0 < s.a^2 + s.b^2 ∧ P.length = Q.length ∧ P.Nodup) &&
    P.all (fun p => (Q.map s.scaled).contains (s.numerator p))

noncomputable section

private def act (s : Transform) (p : Point) : Point :=
  let y := if s.mirror then -p.2 else p.2
  ((s.a * p.1 - s.b * y + s.c) / (s.den : ℝ),
   (s.b * p.1 + s.a * y + s.d) / (s.den : ℝ))

private theorem acts_on_integer {s : Transform} {p q : ZPoint} (hd : 0 < (s.den : ℝ))
    (h : s.scaled q = s.numerator p) : s.act (embed p) = embed q := by
  have fst (r : ZPoint) : (embed r).1 = (r.1 : ℝ) := rfl
  have snd (r : ZPoint) : (embed r).2 = (r.2 : ℝ) := rfl
  calc
    s.act (embed p) =
        ((s.numerator p).1 / (s.den : ℝ), (s.numerator p).2 / (s.den : ℝ)) := by
      cases hm : s.mirror <;> simp [act, numerator, fst, snd, hm]
    _ = embed q := by
      rw [← h]
      apply Prod.ext <;> simp [scaled, fst, snd, hd.ne']

private def ratio (s : Transform) : ℝ :=
  ((s.a : ℝ)^2 + (s.b : ℝ)^2) * (s.den : ℝ)⁻¹ ^ 2

private theorem distances (s : Transform) (p q : Point) :
    squaredDist (s.act p) (s.act q) = s.ratio * squaredDist p q := by
  cases hm : s.mirror <;> simp [act, hm, ratio, squaredDist, div_eq_mul_inv] <;> ring

private theorem injective {s : Transform} (hk : 0 < s.ratio) : Function.Injective s.act := by
  intro p q eq
  have hz : s.ratio * squaredDist p q = 0 := by
    rw [← distances, eq]
    simp [squaredDist]
  have h := (mul_eq_zero.mp hz).resolve_left hk.ne'
  unfold squaredDist at h
  have hx : (p.1 - q.1)^2 = 0 := by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hy : (p.2 - q.2)^2 = 0 := by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy))

/-- 通过整数检查的证书给出实平面相似变换，源点集的像恰为目标点集。 -/
theorem sound {s : Transform} {P Q : List ZPoint} (h : s.check P Q = true) :
    ∃ e : SimMap, (P.toFinset.map embed).map e.emb = Q.toFinset.map embed := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨den, coeff, len, nodup⟩, covers⟩ := h
  have hd : 0 < (s.den : ℝ) := Nat.cast_pos.mpr den
  have hp : 0 < (s.a : ℝ)^2 + (s.b : ℝ)^2 := by exact_mod_cast coeff
  have hk : 0 < s.ratio := mul_pos hp (pow_pos (inv_pos.mpr hd) 2)
  let e : SimMap := ⟨⟨s.act, injective hk⟩, s.ratio, hk, s.distances⟩
  refine ⟨e, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨q, hq, eq⟩ := covers p (List.mem_toFinset.mp hp)
    exact Finset.mem_map.mpr ⟨q, List.mem_toFinset.mpr hq, (acts_on_integer hd eq).symm⟩
  · rw [Finset.card_map, Finset.card_map, Finset.card_map, List.toFinset_card_of_nodup nodup, len]
    exact List.toFinset_card_le Q

end
end Transform
end Triangles16.Cert
