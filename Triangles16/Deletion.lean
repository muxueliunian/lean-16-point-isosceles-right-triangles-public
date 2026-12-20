import Triangles16.Incidence
import Mathlib.Data.Finset.Max

/-! 删除一个顶点后留存的三角形数、其余点的度，以及 12 点时的等号条件。 -/
namespace Triangles16

open Finset
noncomputable section

/-- 删去所有含 v 的三角形。 -/
def dropPoint (F : Family) (v : Point) : Family :=
  F.filter (fun T => v ∉ T)

theorem drop_card (F : Family) (v : Point) :
    (dropPoint F v).card + degree F v = F.card := by
  simp only [dropPoint, degree, card_filter, ← sum_add_distrib]
  rw [← show ∑ _T ∈ F, (1 : ℕ) = F.card by simp]
  exact sum_congr rfl fun T _ => by by_cases h : v ∈ T <;> simp [h]

theorem drop_degree (F : Family) (v w : Point) :
    degree (dropPoint F v) w + codegree F v w = degree F w := by
  simp only [degree, codegree, dropPoint, filter_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun T _ => by by_cases h : v ∈ T <;> simp [h]

theorem drop_complete {F : Family} {P : Finset Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (v : Point) :
    ∀ T, T ∈ dropPoint F v ↔ T ⊆ P.erase v ∧ IsRightIsosceles T := by
  intro T
  rw [dropPoint, mem_filter, hf]
  constructor
  · rintro ⟨⟨sub, ht⟩, h⟩
    exact ⟨fun z hz => mem_erase.mpr ⟨fun e => h (e ▸ hz), sub hz⟩, ht⟩
  · rintro ⟨sub, ht⟩
    exact ⟨⟨fun _ hz => (mem_erase.mp (sub hz)).2, ht⟩,
      fun hv => (mem_erase.mp (sub hv)).1 rfl⟩

/-- 删除最低度的点，保留的三角形数至少达到所有单点删除的平均值。 -/
theorem exists_drop {F : Family} {P : Finset Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (hne : 0 < P.card) :
    ∃ v ∈ P, (∀ w ∈ P, degree F v ≤ degree F w) ∧
      (P.card - 3) * F.card ≤ P.card * (dropPoint F v).card := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image P (degree F) (card_pos.mp hne)
  refine ⟨v, hv, hmin, ?_⟩
  have bound : (∑ _w ∈ P, degree F v) ≤ ∑ w ∈ P, degree F w := sum_le_sum hmin
  rw [sum_const, smul_eq_mul, total_degree hf] at bound
  have eq := congrArg (P.card * ·) (drop_card F v)
  rw [Nat.mul_add] at eq
  rw [Nat.sub_mul]
  omega

/-- 12 点至少产生 40 个三角形时，若删除任何一个点都至多剩下 30 个，
则原集恰有 40 个三角形，且每个点都恰好参与 10 个。 -/
theorem regular_of_tight {F : Family} {P : Finset Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hn : P.card = 12) (ht : 40 ≤ F.card)
    (hd : ∀ v ∈ P, (dropPoint F v).card ≤ 30) :
    F.card = 40 ∧ ∀ v ∈ P, degree F v = 10 := by
  obtain ⟨v, hv, _, bound⟩ := exists_drop hf (by omega)
  rw [hn] at bound
  have count : F.card = 40 := by have := hd v hv; omega
  have low (w) (hw : w ∈ P) : 10 ≤ degree F w := by
    have := hd w hw
    have := drop_card F w
    omega
  have eq : (∑ _w ∈ P, (10 : ℕ)) = ∑ w ∈ P, degree F w := by
    rw [sum_const, smul_eq_mul, total_degree hf, hn, count]
  exact ⟨count, fun w hw => ((sum_eq_sum_iff_of_le low).mp eq w hw).symm⟩

#print axioms drop_card
#print axioms drop_degree
#print axioms drop_complete
#print axioms exists_drop
#print axioms regular_of_tight

end
end Triangles16
