import Triangles16.TenProof
import Triangles16.EightStart

/-!
从可继续扩展的八点种子出发。只允许补回一个最低度点。
若某层尚未超限，且两点度数已排除继续扩展，则无需把它保留到下一层。
-/
namespace Triangles16
open Finset

/-- 超过目标上界的构型始终保留，不能据后续扩展条件丢弃反例。 -/
def Needed (P : Finset Point) : Prop :=
  P.card = 16 ∨ layerLimit P.card < (triangles P).card ∨ CanGrow P

structure FilteredChecks (B : Finset Point → Prop) : Prop where
  seed : ∀ P : Finset Point, P.card = 8 → Reduced P (triangles P) →
    12 ≤ (triangles P).card → CanGrow P → TwoSteps P → B P
  step : ∀ (P : Finset Point) (v : Point), v ∈ P → 9 ≤ P.card → P.card ≤ 16 →
    threshold P.card ≤ (triangles P).card →
    (∀ w ∈ P, degree (triangles P) v ≤ degree (triangles P) w) →
    (∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c) →
    B (P.erase v) → Needed P → B P
  bound : ∀ P, B P → (triangles P).card ≤ layerLimit P.card

namespace FilteredChecks
variable {B : Finset Point → Prop}

private def All (B : Finset Point → Prop) (n t : ℕ) : Prop :=
  ∀ P : Finset Point, P.card = n → Reduced P (triangles P) →
    t ≤ (triangles P).card → Needed P → B P

private theorem ten (c : FilteredChecks B) : All B 10 23 := by
  refine ten_of_eight upper_seven upper_eight (fun P => Needed P → B P)
    (fun P size red score grows ext _ => c.seed P size red score grows ext) ?_
  intro P v hv low high gate hm pair prev
  exact c.step P v hv low (by omega) gate hm pair
    (prev (Or.inr (Or.inr (canGrow_erase hv hm gate))))

private theorem safe {P : Finset Point} {v : Point} {k : ℕ}
    (hv : v ∈ P) (hm : ∀ w ∈ P, degree (triangles P) v ≤ degree (triangles P) w)
    (upper : Upper (P.card-2) k) (room : 3 ≤ degree (triangles P) v ∨
      k + 2 < (triangles P).card) : Reduced (P.erase v) (triangles (P.erase v)) := by
  rw [← erase_triangles]
  exact reduced_drop (mem_triangles P) hv hm
    (fun _ hw ne => twin_bound (mem_triangles P) hv hw ne) (room.imp_right (fun h => ⟨upper,h⟩))

private theorem next (c : FilteredChecks B) {n t b k : ℕ} (prev : All B (n-1) b)
    (upper : Upper (n-2) k)
    (numbers : 9 ≤ n ∧ n ≤ 16 ∧ threshold n ≤ t ∧ k + 2 < t ∧ n * (b-1) < (n-3) * t) :
    All B n t := by
  intro P hn red ht
  obtain ⟨low,high,gate,room,avg⟩ := numbers
  obtain ⟨v,hv,hm,hd⟩ := exists_drop (mem_triangles P) (by omega)
  rw [hn,erase_triangles] at hd
  have enough : b ≤ (triangles (P.erase v)).card := by
    by_contra! small
    have le := Nat.mul_le_mul_left n (show (triangles (P.erase v)).card ≤ b - 1 by omega)
    exact (avg.trans_le ((Nat.mul_le_mul_left _ ht).trans (hd.trans le))).false
  have good := safe hv hm (show Upper (P.card-2) k by rw [hn]; exact upper)
    (Or.inr (room.trans_le ht))
  have score : threshold P.card ≤ (triangles P).card := by rw [hn]; exact gate.trans ht
  have old := prev _ (by rw [card_erase_of_mem hv,hn]) good enough
    (Or.inr (Or.inr (canGrow_erase hv hm score)))
  exact c.step P v hv (by omega) (by omega) score hm (recover_vertex (mem_triangles P) (red v hv)) old

private theorem twelve (c : FilteredChecks B) : All B 12 40 := by
  intro P hn red ht
  obtain ⟨v,hv,hm,sc,w,hw,hwmin,wsc,extra⟩ := twelve_to_ten (mem_triangles P) hn ht
  rw [erase_triangles] at sc hwmin wsc extra
  rw [erase_triangles] at wsc
  have n11 : (P.erase v).card = 11 := by rw [card_erase_of_mem hv,hn]
  have n10 : ((P.erase v).erase w).card = 10 := by rw [card_erase_of_mem hw,n11]
  have r11 := safe hv hm (show Upper (P.card-2) 35 by rw [hn]; exact upper_ten)
    (Or.inr (by omega))
  have r10 := safe hw hwmin (show Upper ((P.erase v).card-2) 28 by rw [n11]; exact upper_nine)
    (extra.imp_right (fun _ => by omega))
  have g12 : threshold P.card ≤ (triangles P).card := by rw [hn]; exact ht
  have g11 : threshold (P.erase v).card ≤ (triangles (P.erase v)).card := by rw [n11]; exact sc
  have a10 := c.ten _ n10 r10 wsc (Or.inr (Or.inr (canGrow_erase hw hwmin g11)))
  have a11 := c.step _ _ hw (by omega) (by omega) g11 hwmin
    (recover_vertex (mem_triangles _) (r11 w hw)) a10 (Or.inr (Or.inr (canGrow_erase hv hm g12)))
  exact c.step _ _ hv (by omega) (by omega) g12 hm (recover_vertex (mem_triangles P) (red v hv)) a11

private theorem promote (c : FilteredChecks B) {n t k : ℕ} (prev : Upper (n-1) k)
    (path : All B n t) (num : k ≤ layerLimit n ∧ t ≤ layerLimit n + 1) :
    Upper n (layerLimit n) := by
  intro P F hf hn
  rw [Cert.family_eq hf]
  by_contra! high
  have red := reduced_of_upper (mem_triangles P) (show Upper (P.card-1) k by rw [hn]; exact prev)
    (num.1.trans_lt high)
  have got := path P hn red (num.2.trans high) (Or.inr (Or.inl (by rw [hn]; exact high)))
  have bd := c.bound P got
  rw [hn] at bd
  exact high.not_ge bd

/-- 无须把九点例外分类或任何点数的上界作为额外前提。 -/
theorem sixteen (c : FilteredChecks B) (P : Finset Point) (hn : P.card = 16)
    (ht : 97 ≤ (triangles P).card) : B P ∧ (triangles P).card = 97 := by
  have a11 : All B 11 31 := c.next c.ten upper_nine (by decide)
  have u11 : Upper 11 43 := c.promote upper_ten a11 (by decide)
  have u12 : Upper 12 52 := c.promote u11 c.twelve (by decide)
  have a13 : All B 13 51 := c.next c.twelve u11 (by decide)
  have u13 : Upper 13 64 := c.promote u12 a13 (by decide)
  have a14 : All B 14 64 := c.next a13 u12 (by decide)
  have u14 : Upper 14 74 := c.promote u13 a14 (by decide)
  have a15 : All B 15 79 := c.next a14 u13 (by decide)
  have u15 : Upper 15 85 := c.promote u14 a15 (by decide)
  have a16 : All B 16 97 := c.next a15 u14 (by decide)
  have red := reduced_of_upper (mem_triangles P) (show Upper (P.card-1) 85 by rw [hn]; exact u15)
    (by omega)
  have got := a16 P hn red ht (Or.inl hn)
  have bd := c.bound P got
  rw [hn] at bd
  exact ⟨got,Nat.le_antisymm bd ht⟩

theorem conjecture (c : FilteredChecks B) : Conjecture := by
  refine ⟨attainable_97, ?_⟩
  rintro n ⟨P,F,hn,hf,rfl⟩
  rw [Cert.family_eq hf]
  by_contra! high
  exact high.ne (c.sixteen P hn high.le).2.symm

end FilteredChecks

/-- 若使用未经额外剪枝的完整逐点扩展表，检查器只需另接八点种子覆盖。 -/
theorem Cert.filtered_of_valid {C : List Cert.Row} (valid : Cert.valid threshold C = true)
    (seed : ∀ P : Finset Point, P.card = 8 → Reduced P (triangles P) →
      12 ≤ (triangles P).card → CanGrow P → TwoSteps P → Cert.Fits C P) : FilteredChecks (Cert.Fits C) where
  seed := seed
  step _ _ hv _ limit gate _ pair old _ := old.grow valid hv limit pair gate
  bound _ ok := ok.bound valid

#print axioms FilteredChecks.conjecture
#print axioms Cert.filtered_of_valid
end Triangles16
