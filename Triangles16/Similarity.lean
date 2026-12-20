import Triangles16.Rotation

/-! 相似变换允许镜像。这里的比例因子作用于距离的平方。 -/
namespace Triangles16

noncomputable section

structure SimMap where
  emb : Point ↪ Point
  scale : ℝ
  pos : 0 < scale
  dist : ∀ a b, squaredDist (emb a) (emb b) = scale * squaredDist a b

namespace SimMap

/-- 先作 e，再作 f。 -/
def thenMap (e f : SimMap) : SimMap where
  emb := e.emb.trans f.emb
  scale := f.scale * e.scale
  pos := mul_pos f.pos e.pos
  dist a b := by
    simp only [Function.Embedding.trans_apply, f.dist, e.dist, mul_assoc]

private theorem apex_dist (a b c : Point) :
    Apex a b c ↔ 0 < squaredDist a b ∧ squaredDist a b = squaredDist a c ∧
      squaredDist b c = squaredDist a b + squaredDist a c := by
  unfold Apex squaredDist
  constructor <;> rintro ⟨hp, he, ho⟩ <;> exact ⟨hp, he, by linarith only [ho]⟩

/-- 三边平方同比缩放，保留指定顶点的等腰直角条件。 -/
theorem apex (e : SimMap) (a b c : Point) :
    Apex (e.emb a) (e.emb b) (e.emb c) ↔ Apex a b c := by
  simp only [apex_dist, e.dist, ← mul_add, mul_pos_iff_of_pos_left e.pos, mul_right_inj' e.pos.ne']

theorem triangle (e : SimMap) (T : Finset Point) :
    IsRightIsosceles (T.map e.emb) ↔ IsRightIsosceles T := by
  constructor
  · rintro ⟨card, a, b, c, eq, h⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (show a ∈ T.map e.emb by rw [eq]; simp)
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (show b ∈ T.map e.emb by rw [eq]; simp)
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp (show c ∈ T.map e.emb by rw [eq]; simp)
    rw [Finset.card_map] at card
    refine ⟨card, x, y, z, Finset.map_injective e.emb ?_, (e.apex x y z).mp h⟩
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]
    exact eq
  · rintro ⟨card, a, b, c, eq, h⟩
    refine ⟨by rw [Finset.card_map, card], e.emb a, e.emb b, e.emb c, ?_, (e.apex a b c).mpr h⟩
    rw [eq, Finset.map_insert, Finset.map_insert, Finset.map_singleton]

end SimMap

/-- 三点枚举层使用的代表，直角在 (1,-1)。 -/
def initialTriangle : Finset Point := {(0,0), (1,-1), (2,0)}

-- 先用向量 b-a 的点积、行列式作坐标，再把两坐标轴送到所需的直角边上。
private def projectLeg (a b p : Point) : Point :=
  ((b.1 - a.1) * (p.1 - a.1) + (b.2 - a.2) * (p.2 - a.2),
   (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1))

private def placeLeg (d : ℝ) (p : Point) : Point :=
  (1 + (p.1 - p.2) / d, -1 + (p.1 + p.2) / d)

private theorem oriented_frame {a b : Point} (hd : 0 < squaredDist a b) :
    ∃ e : SimMap, ({a, b, quarter a b} : Finset Point).map e.emb = initialTriangle := by
  let d := squaredDist a b
  let g (p : Point) := placeLeg d (projectLeg a b p)
  let k := 2 * d⁻¹ ^ 2 * d
  have hk : 0 < k := mul_pos (mul_pos (by norm_num) (pow_pos (inv_pos.mpr hd) 2)) hd
  have hd₁ (p q : Point) :
      squaredDist (projectLeg a b p) (projectLeg a b q) = d * squaredDist p q := by
    simp only [projectLeg, d, squaredDist]
    ring
  have hd₂ (p q : Point) :
      squaredDist (placeLeg d p) (placeLeg d q) = 2 * d⁻¹ ^ 2 * squaredDist p q := by
    simp only [placeLeg, squaredDist, div_eq_mul_inv]
    ring
  have dist (p q : Point) : squaredDist (g p) (g q) = k * squaredDist p q := by
    simp only [g, k, hd₂, hd₁, mul_assoc]
  have inj : Function.Injective g := by
    intro p q eq
    have hz : k * squaredDist p q = 0 := by rw [← dist, eq]; simp [squaredDist]
    have h := (mul_eq_zero.mp hz).resolve_left hk.ne'
    unfold squaredDist at h
    have hx : (p.1 - q.1)^2 = 0 := by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hy : (p.2 - q.2)^2 = 0 := by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy))
  let e : SimMap := ⟨⟨g, inj⟩, k, hk, dist⟩
  have hb : projectLeg a b b = (d, 0) := by
    apply Prod.ext <;> simp only [projectLeg, d, squaredDist] <;> ring
  have hc : projectLeg a b (quarter a b) = (0, d) := by
    apply Prod.ext <;> simp only [projectLeg, quarter, d, squaredDist] <;> ring
  have dn : d ≠ 0 := hd.ne'
  have fa : e.emb a = (1,-1) := by
    change placeLeg d (projectLeg a b a) = _
    simp [projectLeg, placeLeg]
  have fb : e.emb b = (2,0) := by
    change placeLeg d (projectLeg a b b) = _
    norm_num [hb, placeLeg, dn]
  have fc : e.emb (quarter a b) = (0,0) := by
    change placeLeg d (projectLeg a b (quarter a b)) = _
    norm_num [hc, placeLeg, dn]
  refine ⟨e, ?_⟩
  simp only [Finset.map_insert, Finset.map_singleton, fa, fb, fc, initialTriangle]
  rw [Finset.pair_comm (2,0) (0,0), Finset.insert_comm (1,-1) (0,0)]

/-- 任意实坐标的合格三角形都能作为逆向补点的起始构型。 -/
theorem triangle_frame {P : Finset Point} (h : IsRightIsosceles P) :
    ∃ e : SimMap, P.map e.emb = initialTriangle := by
  obtain ⟨_, a, b, c, rfl, hp, he, ho⟩ := h
  rcases apex_quarter (show Apex a b c from ⟨hp, he, ho⟩) with hq | hq
  · rw [← hq]
    exact oriented_frame hp
  · rw [Finset.pair_comm b c, ← hq]
    exact oriented_frame (he ▸ hp)

end
end Triangles16
