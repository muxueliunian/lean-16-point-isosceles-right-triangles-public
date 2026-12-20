import Std

/-!
12 点、40 个三角形的条件算术引理。这里只处理计数约束。
构造两层划分、证明几何前提和排除饱和构型是独立的步骤。
-/

namespace Triangles16.Parity

/-- 每对点至多属于两个三角形时的计数界。三个点至多给出一个无序三元组。 -/
def triBound (n : Nat) : Nat :=
  if n = 3 then 1 else n * (n - 1) / 3

/-- A 分成大小 i、r-i 两组后，完全落在同一子组内的三角形总数上界。 -/
def sameChildBound (r i : Nat) : Nat :=
  triBound i + triBound (r - i)

/-- A 内跨两个子组的点对，每对至多使用两次。 -/
def crossCapacity (r i : Nat) : Nat :=
  2 * i * (r - i)

/-- 对 r = 1 至 5 及 0 ≤ 2i ≤ r，五行最大值分别是 7、16、26、36、48。 -/
theorem smallSide_table {r i : Nat} (hr : 0 < r) (hr5 : r ≤ 5) (hi : 2 * i ≤ r) :
    r * (2 * (12 - r) / 3) + 2 * crossCapacity r i + 3 * sameChildBound r i < 10 * r := by
  have table : ∀ a : Fin 6, ∀ b : Fin 3, 0 < a.val → 2 * b.val ≤ a.val →
      a.val * (2 * (12 - a.val) / 3) + 2 * crossCapacity a.val b.val +
        3 * sameChildBound a.val b.val < 10 * a.val := by
    decide +kernel
  exact table ⟨r, by omega⟩ ⟨i, by omega⟩ hr hi

/-- 当 r = 6，i 从 0 到 3 时，容量与组内界之和依次为 10、16、20、20。 -/
theorem balanced_table {i : Nat} (hi : 2 * i ≤ 6) :
    crossCapacity 6 i + sameChildBound 6 i ≤ 20 ∧
    (20 ≤ crossCapacity 6 i + sameChildBound 6 i → i = 2 ∨ i = 3) := by
  have table : ∀ b : Fin 4, crossCapacity 6 b.val + sameChildBound 6 b.val ≤ 20 ∧
      (20 ≤ crossCapacity 6 b.val + sameChildBound 6 b.val → b.val = 2 ∨ b.val = 3) := by
    decide +kernel
  exact table ⟨i, by omega⟩

/--
第一层两组 A、B 大小为 r、s，内部三角形数为 t、u。等大时选 t 较小的一侧为 A。
混合三角形中有 x 个仅含一个 A 点，y 个含两个 A 点。
A 内部有 p 个三角形跨越其两个子组。结论中的 y 等式表示所有跨子组点对
的容量都由混合三角形占满。
-/
theorem saturation {r s i t u x y p : Nat}
    (htotal : r + s = 12) (hr : 0 < r) (hrs : r ≤ s) (hi : 2 * i ≤ r)
    (htie : r = s → t ≤ u)
    (htri : t + u + x + y = 40) (hdegree : 10 * r = x + 2 * y + 3 * t)
    (hrot : x ≤ r * (2 * s / 3))
    (hinner : t ≤ p + sameChildBound r i) (hcross : y + 2 * p ≤ crossCapacity r i) :
    r = 6 ∧ s = 6 ∧ (i = 2 ∨ i = 3) ∧ p = 0 ∧ y = 2 * i * (r - i) := by
  have hr6 : r = 6 := by
    by_cases h : r = 6
    · exact h
    have small := smallSide_table hr (by omega) hi
    have hs : s = 12 - r := by omega
    rw [hs] at hrot
    omega
  subst r
  have hs6 : s = 6 := by omega
  have htu := htie hs6.symm
  have lower : 20 ≤ y + t := by omega
  obtain ⟨upper, cases⟩ := balanced_table hi
  have eq : y = crossCapacity 6 i := by omega
  exact ⟨rfl, hs6, cases (by omega), by omega, eq⟩

#print axioms smallSide_table
#print axioms balanced_table
#print axioms saturation

end Triangles16.Parity
