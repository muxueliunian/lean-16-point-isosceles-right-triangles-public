import Triangles16.Similarity

/-! 保持所有距离比例的平面嵌入必有全平面相似逆映射。 -/
namespace Triangles16.SimMap
noncomputable section

private def dot (o a p : Point) : ℝ :=
  (p.1 - o.1) * (a.1 - o.1) + (p.2 - o.2) * (a.2 - o.2)

private theorem dot_map (e : SimMap) (o a p : Point) :
    dot (e.emb o) (e.emb a) (e.emb p) = e.scale * dot o a p := by
  have d₁ := e.dist o a
  have d₂ := e.dist o p
  have d₃ := e.dist a p
  unfold squaredDist at d₁ d₂ d₃
  unfold dot
  linarith only [d₁,d₂,d₃]

-- 对一对等长正交向量取内积，两个分量的平方和只多出一个长度平方因子。
private theorem axes_dist {o a b : Point} (h : Apex o a b) (p q : Point) :
    (dot o a p - dot o a q)^2 + (dot o b p - dot o b q)^2 =
      squaredDist o a * squaredDist p q := by
  rcases apex_quarter h with rfl | rfl <;> unfold dot squaredDist quarter <;> ring

/-- 取两条坐标轴的像作基，用点积还原坐标。两种定向同时适用。 -/
theorem exists_inverse (e : SimMap) :
    ∃ g : SimMap, Function.LeftInverse g.emb e.emb ∧ Function.RightInverse g.emb e.emb := by
  let o : Point := (0,0)
  let a : Point := (1,0)
  let b : Point := (0,1)
  let f (p : Point) : Point :=
    (dot (e.emb o) (e.emb a) p / e.scale, dot (e.emb o) (e.emb b) p / e.scale)
  have left : Function.LeftInverse f e.emb := by
    intro p
    apply Prod.ext <;> simp only [f,dot_map,mul_div_cancel_left₀ _ e.pos.ne'] <;>
      simp [o,a,b,dot]
  have h : Apex (e.emb o) (e.emb a) (e.emb b) := by
    apply (e.apex o a b).mpr
    norm_num [o,a,b,Apex,squaredDist]
  have len : squaredDist (e.emb o) (e.emb a) = e.scale := by
    rw [e.dist]
    norm_num [o,a,squaredDist]
  have dist (p q : Point) : squaredDist (f p) (f q) = e.scale⁻¹ * squaredDist p q := by
    have id := axes_dist h p q
    rw [len] at id
    change (_ / e.scale - _ / e.scale)^2 + (_ / e.scale - _ / e.scale)^2 = _
    rw [← sub_div,← sub_div,div_pow,div_pow,← add_div,id]
    rw [sq, mul_div_mul_left _ _ e.pos.ne', div_eq_inv_mul]
  have inj : Function.Injective f := by
    intro p q eq
    have z : e.scale⁻¹ * squaredDist p q = 0 := by rw [← dist,eq]; simp [squaredDist]
    have d := (mul_eq_zero.mp z).resolve_left (inv_ne_zero e.pos.ne')
    unfold squaredDist at d
    have dx : (p.1-q.1)^2 = 0 := by linarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
    have dy : (p.2-q.2)^2 = 0 := by linarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp dx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp dy))
  exact ⟨⟨⟨f,inj⟩,e.scale⁻¹,inv_pos.mpr e.pos,dist⟩,left,fun p => inj (left (f p))⟩

/-- 分别能映到同一集合的两个构型之间有相似映射。 -/
theorem of_common_image {P Q : Finset Point} (e f : SimMap)
    (h : P.map e.emb = Q.map f.emb) : ∃ g : SimMap, P.map g.emb = Q := by
  obtain ⟨g,left,_⟩ := f.exists_inverse
  refine ⟨e.thenMap g, ?_⟩
  change P.map (e.emb.trans g.emb) = Q
  rw [← Finset.map_map,h,Finset.map_map]
  ext p
  simp [Finset.mem_map,Function.Embedding.trans_apply,show ∀ x, g.emb (f.emb x) = x from left]

end
end Triangles16.SimMap
