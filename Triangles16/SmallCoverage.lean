import Triangles16.Catalogue

/-! 单独验收三至八点的有限扩展。这里不依赖九点分类或更大点集的上界。 -/
namespace Triangles16.Coverage

private theorem small_step {n t k : ℕ}
    (check : ∀ P F, Reached P F → P.card ≤ 8 → F.card ≤ layerLimit P.card)
    (prev : Upper (n - 1) k) (cover : Covers n t)
    (limits : n ≤ 8 ∧ t ≤ layerLimit n + 1 ∧ k ≤ layerLimit n) :
    Upper n (layerLimit n) := by
  intro P F hf hn
  by_contra! large
  have red := reduced_of_upper hf (show Upper (P.card - 1) k by rw [hn]; exact prev)
    (limits.2.2.trans_lt large)
  have reached := cover P F hf hn red (limits.2.1.trans large)
  have bound := check P F reached (hn.le.trans limits.1)
  rw [hn] at bound
  exact large.not_ge bound

/-- 在已验收的小层中排除超限构型，即可得到任意实平面点集的相应上界。 -/
theorem uppers_of_small
    (check : ∀ P F, Reached P F → P.card ≤ 8 → F.card ≤ layerLimit P.card) :
    Upper 4 4 ∧ Upper 5 8 ∧ Upper 6 11 ∧ Upper 7 15 ∧ Upper 8 20 := by
  have u4 : Upper 4 4 := small_step (n := 4) check upper_three at_four (by decide)
  have a5 : Covers 5 4 := descend at_four upper_three (by decide) (by decide) (by decide) (by decide)
  have u5 : Upper 5 8 := small_step (n := 5) check u4 a5 (by decide)
  have a6 : Covers 6 8 := descend a5 u4 (by decide) (by decide) (by decide) (by decide)
  have u6 : Upper 6 11 := small_step (n := 6) check u5 a6 (by decide)
  have a7 : Covers 7 14 := descend a6 u5 (by decide) (by decide) (by decide) (by decide)
  have u7 : Upper 7 15 := small_step (n := 7) check u6 a7 (by decide)
  have a8 : Covers 8 21 := descend a7 u6 (by decide) (by decide) (by decide) (by decide)
  exact ⟨u4, u5, u6, u7, small_step (n := 8) check u7 a8 (by decide)⟩

theorem upper_eight_of_small
    (check : ∀ P F, Reached P F → P.card ≤ 8 → F.card ≤ layerLimit P.card) :
    Upper 8 20 :=
  (uppers_of_small check).2.2.2.2

end Triangles16.Coverage
