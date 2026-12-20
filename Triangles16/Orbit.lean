import Triangles16.Rotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! 共度至多二时，绕固定直角顶点旋转，至多命中给定点集的三分之二。 -/
namespace Triangles16

noncomputable section

theorem quarter_injective (a : Point) : Function.Injective (quarter a) := by
  intro b c h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [quarter] at hx hy
  apply Prod.ext <;> linarith

private theorem quarter_moves {a b : Point} (h : a ≠ b) : b ≠ quarter a b := by
  intro e
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  simp only [quarter] at hx hy
  apply h
  apply Prod.ext <;> linarith

theorem quarter_triangle {a b : Point} (h : a ≠ b) :
    IsRightIsosceles {a, b, quarter a b} := by
  have ha : a ≠ quarter a b := by
    intro e
    apply h
    apply quarter_injective a
    simpa [quarter] using e
  have hb := quarter_moves h
  refine ⟨?_, a, b, quarter a b, rfl, ?_, ?_, ?_⟩
  · simp [h, ha, hb]
  · unfold squaredDist
    by_contra! bad
    have hx : (a.1 - b.1)^2 = 0 := by linarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    have hy : (a.2 - b.2)^2 = 0 := by linarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)))
  · simp only [squaredDist, quarter]
    ring
  · simp only [quarter]
    ring

/-- 四个外点齐全时，一对相邻外点与中心及另外两个外点分别形成三角形。 -/
theorem no_full_orbit (a : Point) (B : Finset Point) (ha : a ∉ B)
    (h : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ∀ d ∈ B, ∀ e ∈ B, d ≠ e →
      IsRightIsosceles {a,b,c} → IsRightIsosceles {d,b,c} →
      IsRightIsosceles {e,b,c} → False) :
    ∀ b ∈ B, quarter a b ∈ B → quarter a (quarter a b) ∈ B →
      quarter a (quarter a (quarter a b)) ∉ B := by
  intro b hb hc hd he
  let c := quarter a b
  let d := quarter a c
  let e := quarter a d
  have hab : a ≠ b := fun eq => ha (eq ▸ hb)
  have hbc : b ≠ c := quarter_moves hab
  have hcd : c ≠ d := fun eq => hbc (quarter_injective a eq)
  have hde : d ≠ e := fun eq => hcd (quarter_injective a eq)
  refine h b hb c hc hbc d hd e he hde (quarter_triangle hab) ?_ ?_
  · have eq : quarter c d = b := by
      apply Prod.ext <;> simp only [c, d, quarter] <;> ring
    have ht := quarter_triangle hcd
    rw [eq, Finset.insert_comm c d, Finset.pair_comm c b] at ht
    exact ht
  · have eq : quarter b c = e := by
      apply Prod.ext <;> simp only [c, d, e, quarter] <;> ring
    have ht := quarter_triangle hbc
    rw [Finset.insert_comm e b, Finset.pair_comm e c, ← eq]
    exact ht

/-- 起点集 C 和终点集 D 都包含在 B 中。把交集再旋转一次即落在 B 的 C 外。 -/
theorem rotation_bound (a : Point) (B : Finset Point) (_ha : a ∉ B)
    (h : ∀ b ∈ B, quarter a b ∈ B → quarter a (quarter a b) ∈ B →
      quarter a (quarter a (quarter a b)) ∉ B) :
    (B.filter (fun b => quarter a b ∈ B)).card ≤ 2 * B.card / 3 := by
  let C := B.filter (fun b => quarter a b ∈ B)
  let D := C.image (quarter a)
  have hC : C ⊆ B := Finset.filter_subset _ _
  have hD : D ⊆ B := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hu).2
  have hnext : (C ∩ D).image (quarter a) ⊆ B \ C := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hvC, hvD⟩ := Finset.mem_inter.mp hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvD
    have next := (Finset.mem_filter.mp hvC).2
    exact Finset.mem_sdiff.mpr ⟨next, fun bad =>
      h u (hC hu) (hC hvC) next (Finset.mem_filter.mp bad).2⟩
  have h₁ := Finset.card_le_card (Finset.union_subset hC hD)
  have h₂ := Finset.card_le_card hnext
  rw [Finset.card_image_of_injective _ (quarter_injective a),
      Finset.card_sdiff_of_subset hC] at h₂
  have h₃ := Finset.card_union_add_card_inter C D
  have h₄ : D.card = C.card := Finset.card_image_of_injective _ (quarter_injective a)
  have h₅ := Finset.card_le_card hC
  change C.card ≤ 2 * B.card / 3
  omega

/-- 当每个三角形以 A 中一点为直角顶点、另两点属于 B 时，逐个直角顶点计数。 -/
theorem single_side_bound {A B : Finset Point} {X : Finset (Finset Point)}
    (hd : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ∀ d ∈ B, ∀ e ∈ B, d ≠ e →
      IsRightIsosceles {a,b,c} → IsRightIsosceles {d,b,c} →
      IsRightIsosceles {e,b,c} → False)
    (hx : ∀ T ∈ X, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ B, T = {a,b,c} ∧ Apex a b c) :
    X.card ≤ A.card * (2 * B.card / 3) := by
  let cover (a : Point) : Finset (Finset Point) :=
    (B.filter (fun b => quarter a b ∈ B)).image (fun b => {a, b, quarter a b})
  have contains : X ⊆ A.biUnion cover := by
    intro T hT
    obtain ⟨a, ha, b, hb, c, hc, rfl, hap⟩ := hx T hT
    refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ?_⟩
    rcases apex_quarter hap with eq | eq
    · exact ⟨b, Finset.mem_filter.mpr ⟨hb, eq.symm ▸ hc⟩, by rw [eq]⟩
    · exact ⟨c, Finset.mem_filter.mpr ⟨hc, eq.symm ▸ hb⟩, by rw [eq, Finset.pair_comm c b]⟩
  have bound : ∀ a ∈ A, (cover a).card ≤ 2 * B.card / 3 := by
    intro a ha
    have outside : a ∉ B := Finset.disjoint_left.mp hd ha
    exact Finset.card_image_le.trans
      (rotation_bound a B outside (no_full_orbit a B outside (h a ha)))
  calc
    X.card ≤ (A.biUnion cover).card := Finset.card_le_card contains
    _ ≤ ∑ a ∈ A, (cover a).card := Finset.card_biUnion_le
    _ ≤ A.card * (2 * B.card / 3) := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using
        Finset.sum_le_card_nsmul A (fun a => (cover a).card) (2 * B.card / 3) bound

end
end Triangles16
