import Triangles16.Catalogue

/-! 两次最低度删除。若第二次会产生孤点，第一次删去的三角形也不能太多。 -/
namespace Triangles16
open Finset

variable {P : Finset Point} {F : Family} {x a b : Point}

/-- 同时含 x、a 的三角形与同时含 x、b 的三角形，至多共用一个三元组。 -/
theorem degree_after_drop_pair
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hmx : ∀ w ∈ P, degree F x ≤ degree F w)
    (ha : a ∈ P.erase x) (hb : b ∈ P.erase x) (hne : a ≠ b) :
    degree F x ≤ degree (dropPoint F x) a + degree (dropPoint F x) b + 1 := by
  let C (v : Point) := F.filter (fun T => x ∈ T ∧ v ∈ T)
  have sub (v : Point) : C v ⊆ F.filter (fun T => x ∈ T) := by
    intro T hT
    obtain ⟨ht, hx, _⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨ht, hx⟩
  have total : (C a ∪ C b).card ≤ degree F x := card_le_card (union_subset (sub a) (sub b))
  have shared : (C a ∩ C b).card ≤ 1 := by
    have single (T) (hT : T ∈ C a ∩ C b) : T = {x,a,b} := by
      obtain ⟨ta, tb⟩ := mem_inter.mp hT
      obtain ⟨ht, tx, hva⟩ := mem_filter.mp ta
      have hvb := (mem_filter.mp tb).2.2
      have all : ({x,a,b} : Finset Point) ⊆ T := by
        simp [insert_subset_iff, tx, hva, hvb]
      have size := card_triple_eq_three_iff.mpr
        ⟨(mem_erase.mp ha).1.symm, (mem_erase.mp hb).1.symm, hne⟩
      exact (eq_of_subset_of_card_le all (by rw [size, ((hf T).mp ht).2.1])).symm
    exact card_le_one.mpr fun T ht U hu => (single T ht).trans (single U hu).symm
  have mass := card_union_add_card_inter (C a) (C b)
  change _ = codegree F x a + codegree F x b at mass
  have ma := hmx a (mem_erase.mp ha).2
  have mb := hmx b (mem_erase.mp hb).2
  have da := drop_degree F x a
  have db := drop_degree F x b
  omega

theorem degree_two_small {d : ℕ}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hmx : ∀ w ∈ P, degree F x ≤ degree F w)
    (ha : a ∈ P.erase x) (hb : b ∈ P.erase x) (hne : a ≠ b)
    (da : degree (dropPoint F x) a ≤ d) (db : degree (dropPoint F x) b ≤ d) :
    degree F x ≤ 2 * d + 1 := by
  have := degree_after_drop_pair hf hmx ha hb hne
  omega

/-- 在七点上界成立时，至少 23 分的十点集经两次最低度删除后仍无孤点。 -/
theorem reduced_drop_twice (u7 : Upper 7 15)
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hn : P.card = 10) (ht : 23 ≤ F.card)
    (hx : x ∈ P) (hmx : ∀ w ∈ P, degree F x ≤ degree F w)
    (ha : a ∈ P.erase x)
    (hma : ∀ w ∈ P.erase x, degree (dropPoint F x) a ≤ degree (dropPoint F x) w) :
    Reduced ((P.erase x).erase a) (dropPoint (dropPoint F x) a) := by
  let G := dropPoint F x
  have hf' := drop_complete hf x
  by_cases safe : 3 ≤ degree G a ∨ 15 + 2 < G.card
  · have upper : Upper ((P.erase x).card - 2) 15 := by
      rw [card_erase_of_mem hx, hn]
      exact u7
    exact reduced_drop hf' ha hma (fun _ hw ne => twin_bound hf' ha hw ne)
      (safe.imp_right fun h => ⟨upper, h⟩)
  -- 剩余情形下 a 度至多二，九点得分至多 17，故 x 的度至少为六。
  -- 此时其余点的度至少为三，删去 a 至多使每个点损失两次。
  have count : G.card + degree F x = F.card := drop_card F x
  intro b hb
  obtain ⟨hne, hb'⟩ := mem_erase.mp hb
  have bound : degree F x ≤ degree G a + degree G b + 1 :=
    degree_after_drop_pair hf hmx ha hb' hne.symm
  have cap : codegree G a b ≤ degree G a := by
    apply card_le_card
    intro T hT
    obtain ⟨ht, ta, _⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨ht, ta⟩
  have eq := drop_degree G a b
  change 0 < degree (dropPoint G a) b
  omega

end Triangles16
