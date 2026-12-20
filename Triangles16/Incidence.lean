import Triangles16.Statement
import Triangles16.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! 有限三元组的关联计数。每个元素是无序三点集，两个顶点可以同时属于多个三元组。 -/
namespace Triangles16
open Finset
noncomputable section

abbrev Family := Finset (Finset Point)

def degree (F : Family) (v : Point) := (F.filter (fun T => v ∈ T)).card

def codegree (F : Family) (v w : Point) :=
  (F.filter (fun T => v ∈ T ∧ w ∈ T)).card

def SmallPairs (F : Family) : Prop := ∀ v w, v ≠ w → codegree F v w ≤ 2

namespace Regular

def hits (A T : Finset Point) := (A ∩ T).card

def layer (F : Family) (A : Finset Point) (j : ℕ) :=
  F.filter (fun T => hits A T = j)

variable {F G : Family} {A B L R T : Finset Point}

theorem small_subset (h : SmallPairs F) (s : G ⊆ F) : SmallPairs G := by
  intro v w hvw
  exact le_trans (card_le_card (filter_subset_filter _ s)) (h v w hvw)

theorem hits_le (A T : Finset Point) : hits A T ≤ T.card :=
  card_le_card inter_subset_right

theorem hits_full (A T : Finset Point) (h : T ⊆ A) : hits A T = T.card := by
  rw [hits, inter_eq_right.mpr h]

theorem hits_add (h : Disjoint L R) (hu : L ∪ R = A) (T : Finset Point) :
    hits L T + hits R T = hits A T := by
  unfold hits
  rw [← card_union_of_disjoint (h.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right, hu]

theorem incidence (F : Family) (A : Finset Point) :
    ∑ v ∈ A, degree F v = ∑ T ∈ F, hits A T := by
  simp only [degree, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun T _ => by rw [← card_filter, filter_mem_eq_inter, hits]

theorem pair_mass (F : Family) (L R : Finset Point) :
    ∑ v ∈ L, ∑ w ∈ R, codegree F v w = ∑ T ∈ F, hits L T * hits R T := by
  have row (v : Point) : ∑ w ∈ R, codegree F v w =
      ∑ T ∈ F, if v ∈ T then hits R T else 0 := by
    have e : ∀ w, codegree F v w = degree (F.filter fun T => v ∈ T) w := by
      intro w
      rw [codegree, degree, filter_filter]
    simp only [e]
    rw [incidence, sum_filter]
  simp only [row]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
  rfl

theorem cross_mass (h : SmallPairs F) (hd : Disjoint L R) :
    (∑ T ∈ F, hits L T * hits R T) ≤ 2 * L.card * R.card := by
  rw [← pair_mass]
  calc
    _ ≤ ∑ _v ∈ L, ∑ _w ∈ R, (2 : ℕ) :=
      sum_le_sum fun v hv => sum_le_sum fun w hw =>
        h v w (fun e => disjoint_left.mp hd hv (e.symm ▸ hw))
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]

theorem cross_full (h : SmallPairs F) (hd : Disjoint L R)
    (he : (∑ T ∈ F, hits L T * hits R T) = 2 * L.card * R.card) :
    ∀ v ∈ L, ∀ w ∈ R, codegree F v w = 2 := by
  have hp (v) (hv : v ∈ L) (w) (hw : w ∈ R) : codegree F v w ≤ 2 :=
    h v w (fun e => disjoint_left.mp hd hv (e.symm ▸ hw))
  have eq : ∑ v ∈ L, ∑ w ∈ R, codegree F v w = ∑ _v ∈ L, ∑ _w ∈ R, (2 : ℕ) := by
    rw [pair_mass, he]
    simp [Nat.mul_comm, Nat.mul_left_comm]
  intro v hv
  exact (sum_eq_sum_iff_of_le (hp v hv)).mp
    ((sum_eq_sum_iff_of_le (fun a ha => sum_le_sum (hp a ha))).mp eq v hv)

theorem inside_bound (h : SmallPairs F) (ht : ∀ T ∈ F, T.card = 3)
    (A : Finset Point) : (layer F A 3).card ≤ Parity.triBound A.card := by
  let G := layer F A 3
  have sub : G ⊆ F := filter_subset _ _
  have hG := small_subset h sub
  have inG : ∀ T ∈ G, hits A T = 3 := fun _ hT => (mem_filter.mp hT).2
  unfold Parity.triBound
  split
  next ha =>
    have eq (T : Finset Point) (hT : T ∈ G) : A = T := by
      have h' : (A ∩ T).card = 3 := inG T hT
      exact (eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ T).card)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by rw [ht T (sub hT), h']))
    exact card_le_one.mpr fun T hT U hU => (eq T hT).symm.trans (eq U hU)
  next =>
    have row (v : Point) (hv : v ∈ A) :
        ∑ w ∈ A, codegree G v w ≤ (A.card - 1) * 2 + degree G v := by
      have he := sum_le_card_nsmul (A.erase v) (codegree G v) 2 fun w hw =>
        hG v w (mem_erase.mp hw).1.symm
      rw [card_erase_of_mem hv, smul_eq_mul] at he
      rw [← sum_erase_add A (codegree G v) hv]
      have diag : codegree G v v = degree G v := by simp [codegree, degree]
      rw [diag]
      exact Nat.add_le_add_right he _
    have e := sum_le_sum row
    rw [pair_mass, sum_add_distrib, incidence] at e
    have d := sum_eq_card_nsmul inG
    have p := sum_eq_card_nsmul (s := G) (f := fun T => hits A T * hits A T)
      (b := 9) (fun T hT => by rw [inG T hT])
    rw [p, d, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← Nat.mul_assoc] at e
    change G.card ≤ _
    omega

/-- 按三元组在 A 中的点数，把总数及 A 的度数和同时分成四项。 -/
theorem census (h : ∀ T ∈ F, T.card = 3) (A : Finset Point) :
    (layer F A 3).card + (layer F A 0).card + (layer F A 1).card +
        (layer F A 2).card = F.card ∧
    ∑ v ∈ A, degree F v = (layer F A 1).card + 2 * (layer F A 2).card +
        3 * (layer F A 3).card := by
  rw [incidence]
  simp only [layer, card_filter, mul_sum, ← sum_add_distrib]
  constructor
  · rw [← show ∑ _T ∈ F, (1 : ℕ) = F.card by simp]
    refine sum_congr rfl fun T hT => ?_
    have e := hits_le A T
    rw [h T hT] at e
    split_ifs <;> omega
  · refine sum_congr rfl fun T hT => ?_
    have e := hits_le A T
    rw [h T hT] at e
    split_ifs <;> omega

/-- 两点在 A 中的混合三角形跨越 L、R。内部跨组的每个三角形还会消耗两对。 -/
theorem child_bound (h : SmallPairs F) (ht : ∀ T ∈ F, T.card = 3)
    (hd : Disjoint L R) (hu : L ∪ R = A)
    (hy : ∀ T ∈ layer F A 2, hits L T = 1 ∧ hits R T = 1) :
    ∃ p, (layer F A 3).card ≤ p + Parity.sameChildBound A.card L.card ∧
      (layer F A 2).card + 2 * p ≤ Parity.crossCapacity A.card L.card := by
  have sz : A.card = L.card + R.card := hu ▸ card_union_of_disjoint hd
  have e : A.card - L.card = R.card := by omega
  have l := inside_bound h ht L
  have r := inside_bound h ht R
  have cap := cross_mass h hd
  have ycap : (layer F A 2).card ≤ ∑ T ∈ F, hits L T * hits R T := by
    rw [layer, card_filter]
    refine sum_le_sum fun T hT => ?_
    split
    next he =>
      obtain ⟨hl,hr⟩ := hy T (mem_filter.mpr ⟨hT,he⟩)
      rw [hl,hr]
    next => exact Nat.zero_le _
  have mass : (layer F A 2).card + 2 * (layer F A 3).card ≤
      (∑ T ∈ F, hits L T * hits R T) +
      2 * ((layer F L 3).card + (layer F R 3).card) := by
    simp only [layer, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun T hT => ?_
    have a := hits_add hd hu T
    by_cases h2 : hits A T = 2
    · obtain ⟨hl,hr⟩ := hy T (mem_filter.mpr ⟨hT,h2⟩)
      simp [h2,hl,hr]
    by_cases h3 : hits A T = 3
    · have patterns : (hits L T = 0 ∧ hits R T = 3) ∨ (hits L T = 1 ∧ hits R T = 2) ∨
          (hits L T = 2 ∧ hits R T = 1) ∨ (hits L T = 3 ∧ hits R T = 0) := by omega
      rcases patterns with ⟨hl,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> simp [hl,hr,h3]
    · simp [h2,h3]
  unfold Parity.sameChildBound Parity.crossCapacity
  rw [e]
  refine ⟨(layer F A 3).card - (Parity.triBound L.card + Parity.triBound R.card), ?_, ?_⟩ <;> omega

end Regular

theorem total_degree {F : Family} {P : Finset Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) :
    ∑ w ∈ P, degree F w = 3 * F.card := by
  have hits (T) (hT : T ∈ F) : Regular.hits P T = 3 := by
    obtain ⟨sub, ht⟩ := (hf T).mp hT
    exact (Regular.hits_full P T sub).trans ht.1
  rw [Regular.incidence, sum_eq_card_nsmul hits, smul_eq_mul, Nat.mul_comm]

end
end Triangles16
