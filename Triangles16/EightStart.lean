import Triangles16.DoubleDrop

/-! 从八点起步，只覆盖出自高分十点集的九点中间层，无需对全部九点集作分类。 -/
namespace Triangles16
open Finset

theorem erase_triangles (P : Finset Point) (v : Point) :
    dropPoint (triangles P) v = triangles (P.erase v) :=
  Finset.ext fun T =>
    (drop_complete (mem_triangles P) v T).trans (mem_triangles (P.erase v) T).symm

/-- 若能通过补一个最低度点达到下一层，每两个不同旧点的度数都必须满足此界。 -/
def CanGrow (P : Finset Point) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → threshold (P.card + 1) ≤
    (triangles P).card + degree (triangles P) a + degree (triangles P) b + 1

theorem canGrow_erase {P : Finset Point} {v : Point} (hv : v ∈ P)
    (hm : ∀ w ∈ P, degree (triangles P) v ≤ degree (triangles P) w)
    (gate : threshold P.card ≤ (triangles P).card) : CanGrow (P.erase v) := by
  intro a ha b hb ne
  have bound := degree_after_drop_pair (mem_triangles P) hm ha hb ne
  have eq := drop_card (triangles P) v
  have pos := card_pos.mpr (show P.Nonempty from ⟨v,hv⟩)
  rw [card_erase_of_mem hv, Nat.sub_add_cancel pos, ← erase_triangles]
  omega

/-- 九点中间层必须真实存在。仅考察度数不能保证任何一个位置有足够的补点重数。 -/
def HasNext (P : Finset Point) (after : Finset Point → Prop) : Prop :=
  ∃ z ∉ P, threshold (P.card+1) ≤ (triangles (insert z P)).card ∧
    0 < degree (triangles (insert z P)) z ∧
    (∀ w ∈ insert z P, degree (triangles (insert z P)) z ≤ degree (triangles (insert z P)) w) ∧
    after (insert z P)

/-- 连续两次都必须由实际存在的非孤立最低度点完成。 -/
def TwoSteps (P : Finset Point) : Prop := HasNext P (fun Q => HasNext Q (fun _ => True))

theorem hasNext_erase {P : Finset Point} {v : Point} {after : Finset Point → Prop}
    (hv : v ∈ P) (red : Reduced P (triangles P))
    (hm : ∀ w ∈ P, degree (triangles P) v ≤ degree (triangles P) w)
    (gate : threshold P.card ≤ (triangles P).card) (h : after P) :
    HasNext (P.erase v) after := by
  have pos := card_pos.mpr (show P.Nonempty from ⟨v,hv⟩)
  refine ⟨v,notMem_erase _ _,?_⟩
  rw [insert_erase hv,card_erase_of_mem hv,Nat.sub_add_cancel pos]
  exact ⟨gate,red v hv,hm,h⟩

/-- 只需覆盖有可能继续补回最低度点的八点种子。 -/
theorem ten_of_eight (u7 : Upper 7 15) (u8 : Upper 8 20) (B : Finset Point → Prop)
    (start : ∀ P : Finset Point, P.card = 8 → Reduced P (triangles P) →
      12 ≤ (triangles P).card → CanGrow P → TwoSteps P → B P)
    (step : ∀ (P : Finset Point) (v : Point), v ∈ P → 9 ≤ P.card → P.card ≤ 10 →
      threshold P.card ≤ (triangles P).card →
      (∀ w ∈ P, degree (triangles P) v ≤ degree (triangles P) w) →
      (∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c) →
      B (P.erase v) → B P)
    (P : Finset Point) (hn : P.card = 10) (red : Reduced P (triangles P))
    (ht : 23 ≤ (triangles P).card) : B P := by
  obtain ⟨x, hx, minX, avgX⟩ := exists_drop (mem_triangles P) (by omega)
  have n9 : (P.erase x).card = 9 := by rw [card_erase_of_mem hx, hn]
  rw [hn, erase_triangles] at avgX
  have score9 : 17 ≤ (triangles (P.erase x)).card := by omega
  have red9 : Reduced (P.erase x) (triangles (P.erase x)) := by
    rw [← erase_triangles]
    have upper : Upper (P.card - 2) 20 := by rw [hn]; exact u8
    exact reduced_drop (mem_triangles P) hx minX
      (fun _ hw ne => twin_bound (mem_triangles P) hx hw ne) (Or.inr ⟨upper, ht⟩)
  obtain ⟨a, ha, minA, avgA⟩ := exists_drop (mem_triangles (P.erase x)) (by omega)
  have n8 : ((P.erase x).erase a).card = 8 := by rw [card_erase_of_mem ha, n9]
  rw [n9, erase_triangles] at avgA
  have score8 : 12 ≤ (triangles ((P.erase x).erase a)).card := by omega
  have red8 := reduced_drop_twice u7 (mem_triangles P) hn ht hx minX ha
    (by rw [erase_triangles]; exact minA)
  rw [erase_triangles, erase_triangles] at red8
  have b8 := start _ n8 red8 score8 (canGrow_erase ha minA (by rw [n9]; exact score9))
    (hasNext_erase ha red9 minA (by rw [n9]; exact score9)
      (hasNext_erase hx red minX (by rw [hn]; exact ht) trivial))
  have b9 := step (P.erase x) a ha n9.ge (by omega) (by rw [n9]; exact score9) minA
    (recover_vertex (mem_triangles (P.erase x)) (red9 a ha)) b8
  exact step P x hx (by omega) hn.le (by rw [hn]; exact ht) minX
    (recover_vertex (mem_triangles P) (red x hx)) b9

end Triangles16
