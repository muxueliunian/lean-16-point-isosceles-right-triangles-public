import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Defs

/-! 16 点等腰直角三角形极值问题。参见 Kurz, arXiv:2112.12716v2，定理 19、表 2。 -/

namespace Triangles16

abbrev Point := ℝ × ℝ

noncomputable section

def squaredDist (a b : Point) : ℝ :=
  (a.1 - b.1)^2 + (a.2 - b.2)^2

/-- 三点无序。选取直角顶点 a，两条直角边等长且长度为正。 -/
def IsRightIsosceles (T : Finset Point) : Prop :=
  T.card = 3 ∧ ∃ a b c : Point,
    T = {a, b, c} ∧
    0 < squaredDist a b ∧
    squaredDist a b = squaredDist a c ∧
    (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) = 0

/-- F 完整收集 P 中的合格三点子集，不限制不同三角形之间的交集。 -/
def attainableCounts : Set ℕ :=
  fun n => ∃ (P : Finset Point) (F : Finset (Finset Point)),
    P.card = 16 ∧
    (∀ T : Finset Point, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) ∧
    F.card = n

/-- 待研究的猜想，包含可达性与一般上界。 -/
def Conjecture : Prop := IsGreatest attainableCounts 97

end
end Triangles16
