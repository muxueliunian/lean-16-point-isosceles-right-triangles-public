import Triangles16.Bridge
import Triangles16.Extension
import Triangles16.Twins
import Triangles16.Reduced
import Triangles16.Witness

/-!
从实平面点集到逐点扩展的归约。Reached 以三角形和**全部**合格九点集为起点，并不预设
九点分类。本文只证明归约，不把外部分类或程序结果当作公理。
-/
namespace Triangles16
open Finset

/-- 逐层筛选阈值。十一点的 30 仅用于保留路径。 -/
def threshold : ℕ → ℕ
  | 3 => 1
  | 4 => 2
  | 5 => 4
  | 6 => 8
  | 7 => 14
  | 8 => 21
  | 9 => 17
  | 10 => 23
  | 11 => 30
  | 12 => 40
  | 13 => 51
  | 14 => 64
  | 15 => 79
  | 16 => 97
  | _ => 0

/-- 从三角形或无孤点的九点集出发，每步有两个旧点见证六个候选位置之一。
每一层的三角形均按原始实平面定义完整重计。 -/
inductive Reached : Finset Point → Family → Prop
  | triangle {P : Finset Point} {F : Family} (size : P.card = 3)
      (all : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (score : 1 ≤ F.card) :
      Reached P F
  | nine {P : Finset Point} {F : Family} (size : P.card = 9)
      (all : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
      (red : Reduced P F) (score : 17 ≤ F.card) : Reached P F
  | grow {P : Finset Point} {F : Family} {v : Point}
      (prev : Reached (P.erase v) (dropPoint F v))
      (mem : v ∈ P) (limit : P.card ≤ 16)
      (byPair : ∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c)
      (all : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
      (score : threshold P.card ≤ F.card) : Reached P F

/-- 在指定点数及分数范围内，所有无孤点构型均能由上述过程产生。 -/
def Covers (n t : ℕ) : Prop :=
  ∀ (P : Finset Point) (F : Family), (∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) →
    P.card = n → Reduced P F → t ≤ F.card → Reached P F

namespace Coverage

private theorem safe {P : Finset Point} {F : Family} {v : Point} {m : ℕ}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (hv : v ∈ P)
    (hm : ∀ w ∈ P, degree F v ≤ degree F w)
    (hu : Upper (P.card - 2) m) (h : 3 ≤ degree F v ∨ m + 2 < F.card) :
    Reduced (P.erase v) (dropPoint F v) :=
  reduced_drop hf hv hm (fun _ hw hne => twin_bound hf hv hw hne)
    (h.imp_right (fun e => ⟨hu,e⟩))

theorem at_nine : Covers 9 17 :=
  fun _ _ hf hn red ht => Reached.nine hn hf red ht

/-- 常规单删步骤。 -/
theorem descend {n t b k : ℕ} (prev : Covers (n - 1) b) (hu : Upper (n - 2) k)
    (hsize : 0 < n ∧ n ≤ 16) (gate : threshold n ≤ t)
    (room : k + 2 < t) (avg : n * (b - 1) < (n - 3) * t) : Covers n t := by
  intro P F hf hn red ht
  obtain ⟨v,hv,hm,hd⟩ := exists_drop hf (hn.symm ▸ hsize.1)
  rw [hn] at hd
  have bnd : b ≤ (dropPoint F v).card := by
    by_contra! small
    exact (Nat.not_lt.mpr (Nat.mul_le_mul_left n (show (dropPoint F v).card ≤ b - 1 by omega)))
      (avg.trans_le ((Nat.mul_le_mul_left _ ht).trans hd))
  have good := safe hf hv hm (show Upper (P.card - 2) k by rw [hn]; exact hu)
    (Or.inr (room.trans_le ht))
  exact Reached.grow (prev _ _ (drop_complete hf v) (by rw [card_erase_of_mem hv,hn]) good bnd)
    hv (hn.symm ▸ hsize.2) (recover_vertex hf (red v hv)) hf (by rw [hn]; exact gate.trans ht)

theorem at_ten (u8 : Upper 8 20) : Covers 10 23 :=
  descend at_nine u8 (by decide) (by decide) (by decide) (by decide)

/-- 单独处理十一点时须从 31 开始。 -/
theorem at_eleven (u8 : Upper 8 20) (u9 : Upper 9 28) : Covers 11 31 :=
  descend (at_ten u8) u9 (by decide) (by decide) (by decide) (by decide)

/-- 十二点跨过十一点的等号障碍。 -/
theorem at_twelve (u8 : Upper 8 20) (u9 : Upper 9 28) (u10 : Upper 10 35) :
    Covers 12 40 := by
  intro P F hf hn red ht
  obtain ⟨v,hv,hm,sc,w,hw,hwmin,wsc,extra⟩ := twelve_to_ten hf hn ht
  have h11 : (P.erase v).card = 11 := by rw [card_erase_of_mem hv,hn]
  have h10 : ((P.erase v).erase w).card = 10 := by rw [card_erase_of_mem hw,h11]
  have f11 := drop_complete hf v
  have f10 := drop_complete f11 w
  have r11 := safe hf hv hm (show Upper (P.card - 2) 35 by rw [hn]; exact u10)
    (Or.inr (by omega))
  have r10 := safe f11 hw hwmin (show Upper ((P.erase v).card - 2) 28 by rw [h11]; exact u9)
    (extra.imp_right (fun h => by omega))
  have got := at_ten u8 _ _ f10 h10 r10 wsc
  have mid := Reached.grow got hw (by omega) (recover_vertex f11 (r11 w hw)) f11
    (by rw [h11]; exact sc)
  exact Reached.grow mid hv (by omega) (recover_vertex hf (red v hv)) hf (by rw [hn]; exact ht)

theorem through_sixteen (u8 : Upper 8 20) (u9 : Upper 9 28) (u10 : Upper 10 35)
    (u11 : Upper 11 43) (u12 : Upper 12 52) (u13 : Upper 13 64) (u14 : Upper 14 74) :
    Covers 16 97 := by
  have a12 := at_twelve u8 u9 u10
  have a13 : Covers 13 51 := descend a12 u11 (by decide) (by decide) (by decide) (by decide)
  have a14 : Covers 14 64 := descend a13 u12 (by decide) (by decide) (by decide) (by decide)
  have a15 : Covers 15 79 := descend a14 u13 (by decide) (by decide) (by decide) (by decide)
  exact descend a15 u14 (by decide) (by decide) (by decide) (by decide)

end Coverage

/-- 只用八至十五点的上界，就能把原题所有至少 97 分的构型归入逐点扩展。 -/
theorem coverage_16 (u8 : Upper 8 20) (u9 : Upper 9 28) (u10 : Upper 10 35)
    (u11 : Upper 11 43) (u12 : Upper 12 52) (u13 : Upper 13 64) (u14 : Upper 14 74)
    (u15 : Upper 15 85) {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (hn : P.card = 16)
    (ht : 97 ≤ F.card) : Reached P F := by
  have r := reduced_of_upper hf (show Upper (P.card - 1) 85 by rw [hn]; exact u15) (by omega)
  exact Coverage.through_sixteen u8 u9 u10 u11 u12 u13 u14 P F hf hn r ht

/-- 这些数是给逐层验证器的目标，尚未在此证明。 -/
def layerLimit : ℕ → ℕ
  | 3 => 1
  | 4 => 4
  | 5 => 8
  | 6 => 11
  | 7 => 15
  | 8 => 20
  | 9 => 28
  | 10 => 35
  | 11 => 43
  | 12 => 52
  | 13 => 64
  | 14 => 74
  | 15 => 85
  | 16 => 97
  | _ => 0

def SearchBound : Prop :=
  ∀ P F, Reached P F → F.card ≤ layerLimit P.card

namespace Coverage

private theorem promote {n t k : ℕ} (check : SearchBound) (prev : Upper (n - 1) k)
    (covers : Covers n t) (low : t ≤ layerLimit n + 1) (old : k ≤ layerLimit n) :
    Upper n (layerLimit n) := by
  intro P F hf hn
  by_contra! large
  have red := reduced_of_upper hf (show Upper (P.card - 1) k by rw [hn]; exact prev)
    (old.trans_lt large)
  have e := check P F (covers P F hf hn red (low.trans large))
  rw [hn] at e
  exact large.not_ge e

theorem upper_three : Upper 3 1 := by
  intro P F hf hn
  have eq (T) (hT : T ∈ F) : T = P := by
    obtain ⟨hsub,ht⟩ := (hf T).mp hT
    exact eq_of_subset_of_card_le hsub (by rw [ht.1, hn])
  exact card_le_one.mpr fun T hT U hU => (eq T hT).trans (eq U hU).symm

theorem at_four : Covers 4 2 := by
  intro P F hf hn red ht
  obtain ⟨v,hv,_,avg⟩ := exists_drop hf (by omega)
  rw [hn] at avg
  have h3 : (P.erase v).card = 3 := by rw [card_erase_of_mem hv, hn]
  have base := Reached.triangle h3 (drop_complete hf v) (by omega)
  exact Reached.grow base hv (by omega) (recover_vertex hf (red v hv)) hf (by rw [hn]; exact ht)

/-- 排除 21 分的八点集只需考察阈值 1、2、4、8、14、21 的小规模扩展。 -/
theorem upper_eight (check : SearchBound) : Upper 8 20 := by
  have u4 : Upper 4 4 := promote (n := 4) check upper_three at_four (by decide) (by decide)
  have a5 : Covers 5 4 := descend at_four upper_three (by decide) (by decide) (by decide) (by decide)
  have u5 : Upper 5 8 := promote (n := 5) check u4 a5 (by decide) (by decide)
  have a6 : Covers 6 8 := descend a5 u4 (by decide) (by decide) (by decide) (by decide)
  have u6 : Upper 6 11 := promote (n := 6) check u5 a6 (by decide) (by decide)
  have a7 : Covers 7 14 := descend a6 u5 (by decide) (by decide) (by decide) (by decide)
  have u7 : Upper 7 15 := promote (n := 7) check u6 a7 (by decide) (by decide)
  have a8 : Covers 8 21 := descend a7 u6 (by decide) (by decide) (by decide) (by decide)
  exact promote (n := 8) check u7 a8 (by decide) (by decide)

/-- 若逐层上界成立，九至十五点上界也可按顺序导出。 -/
theorem upper_and_coverage (u8 : Upper 8 20) (check : SearchBound) :
    Upper 16 97 ∧ ∀ (P : Finset Point) (F : Family),
      (∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) → P.card = 16 → 97 ≤ F.card → Reached P F := by
  have u9 : Upper 9 28 := promote (n := 9) check u8 at_nine (by decide) (by decide)
  have a10 := at_ten u8
  have u10 : Upper 10 35 := promote (n := 10) check u9 a10 (by decide) (by decide)
  have u11 : Upper 11 43 := promote (n := 11) check u10 (at_eleven u8 u9) (by decide) (by decide)
  have a12 := at_twelve u8 u9 u10
  have u12 : Upper 12 52 := promote (n := 12) check u11 a12 (by decide) (by decide)
  have a13 : Covers 13 51 := descend a12 u11 (by decide) (by decide) (by decide) (by decide)
  have u13 : Upper 13 64 := promote (n := 13) check u12 a13 (by decide) (by decide)
  have a14 : Covers 14 64 := descend a13 u12 (by decide) (by decide) (by decide) (by decide)
  have u14 : Upper 14 74 := promote (n := 14) check u13 a14 (by decide) (by decide)
  have a15 : Covers 15 79 := descend a14 u13 (by decide) (by decide) (by decide) (by decide)
  have u15 : Upper 15 85 := promote (n := 15) check u14 a15 (by decide) (by decide)
  have a16 : Covers 16 97 := descend a15 u14 (by decide) (by decide) (by decide) (by decide)
  refine ⟨promote (n := 16) check u15 a16 (by decide) (by decide), ?_⟩
  intro P F hf hn ht
  have red := reduced_of_upper hf (show Upper (P.card - 1) 85 by rw [hn]; exact u15) (by omega)
  exact a16 P F hf hn red ht

end Coverage

/-- 仍需证明 SearchBound，其中包括合格九点集的覆盖和扩展后的得分上界。 -/
theorem conjecture_of_layers (check : SearchBound) : Conjecture := by
  have u8 := Coverage.upper_eight check
  refine ⟨attainable_97, ?_⟩
  rintro n ⟨P,F,hn,hf,rfl⟩
  exact (Coverage.upper_and_coverage u8 check).1 P F hf hn

#print axioms coverage_16
#print axioms conjecture_of_layers

end Triangles16
