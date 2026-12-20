import Triangles16.Statement
import Triangles16.Parity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Prod

/-! 对角线端点对的占用和求和。尚需从三角形的共度界构造下述单射。 -/
namespace Triangles16.Parity

private theorem sum_diagonals (v : Point) (w : Fin 3 → Point) (b : Fin 6 → Point)
    (e : Fin 3 × Fin 2 ↪ Fin 6)
    (h : ∀ j, b (e (j, 0)) + b (e (j, 1)) = v + w j) :
    (∑ k, b k) = 3 • v + ∑ j, w j := by
  have bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by simp⟩
  let f := Equiv.ofBijective e bij
  calc
    ∑ k, b k = ∑ jk, b (e jk) := (Equiv.sum_comp f b).symm
    _ = ∑ j, (v + w j) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun j _ => by rw [Fin.sum_univ_two]; exact h j)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- 若两侧分别有 i 和 6-i 个点，其中 i=2 或 3，给每个跨对配两个对角点。
固定左端点时，右侧各对角点不能复用。这样的分配与中点条件不相容。 -/
theorem no_diagonals {i : ℕ} (hi : i = 2 ∨ i = 3)
    (a : Fin i ↪ Point) (w : Fin (6-i) → Point) (b : Fin 6 → Point)
    (e : Fin i → (Fin (6-i) × Fin 2 ↪ Fin 6))
    (h : ∀ l j, b (e l (j, 0)) + b (e l (j, 1)) = a l + w j) : False := by
  rcases hi with rfl | rfl
  · have tooMany := Fintype.card_le_of_injective _ (e 0).injective
    simp at tooMany
  · have h0 := sum_diagonals (a 0) w b (e 0) (h 0)
    have h1 := sum_diagonals (a 1) w b (e 1) (h 1)
    have he := add_right_cancel (h0.symm.trans h1)
    have same : a 0 = a 1 := by
      apply Prod.ext
      · simpa [nsmul_eq_mul] using congrArg Prod.fst he
      · simpa [nsmul_eq_mul] using congrArg Prod.snd he
    exact (by decide : (0 : Fin 3) ≠ 1) (a.injective same)

end Triangles16.Parity
