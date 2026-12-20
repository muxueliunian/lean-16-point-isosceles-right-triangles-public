import Triangles16.TenCheck
import Triangles16.SmallProof

/-! 独立于九点例外分类的高分路径。 -/
namespace Triangles16.Cert
open Finset

def ContainsLayer (n t : ℕ) : Prop :=
  ∀ (P : Finset Point) (F : Family), (∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) →
    P.card = n → Reduced P F → t ≤ F.card → Fits ten P

private theorem next {n t b k : ℕ} (prev : ContainsLayer (n-1) b)
    (upper : Upper (n-2) k)
    (numbers : 0 < n ∧ n ≤ 16 ∧ tenCut n ≤ t ∧ k + 2 < t ∧ n * (b-1) < (n-3) * t) :
    ContainsLayer n t := by
  intro P F all hn red ht
  obtain ⟨positive,big,gate,room,avg⟩ := numbers
  obtain ⟨v,hv,hm,hd⟩ := exists_drop all (by omega)
  rw [hn] at hd
  have enough : b ≤ (dropPoint F v).card := by
    by_contra! small
    have le := Nat.mul_le_mul_left n (show (dropPoint F v).card ≤ b - 1 by omega)
    exact (avg.trans_le ((Nat.mul_le_mul_left _ ht).trans (hd.trans le))).false
  have low : Upper (P.card - 2) k := by rw [hn]; exact upper
  have good := reduced_drop all hv hm (fun _ hw hne => twin_bound all hv hw hne)
    (Or.inr ⟨low,room.trans_le ht⟩)
  have old := prev _ _ (drop_complete all v) (by rw [card_erase_of_mem hv,hn]) good enough
  exact old.grow ten_valid hv (by omega) (recover_vertex all (red v hv))
    (by rw [hn,← family_eq all]; exact gate.trans ht)

private theorem at_five : ContainsLayer 5 4 := by
  intro P F all hn red ht
  have path : Covers 5 4 := Coverage.descend Coverage.at_four Coverage.upper_three
    (by decide) (by decide) (by decide) (by decide)
  have start : Starts ten := ⟨ten0,List.mem_cons_self,initial_plane,by decide⟩
  have gates : ∀ n, n ≤ 8 → tenCut n ≤ threshold n := by
    intro n small
    exact (show ∀ k : Fin 9, tenCut k ≤ threshold k by decide) ⟨n,by omega⟩
  exact (small_fit ten_valid start gates (path P F all hn red ht) (by omega)).2

theorem until_ten : ContainsLayer 9 26 ∧ ContainsLayer 10 36 := by
  obtain ⟨u4,u5,u6,u7,u8⟩ := upper_four_to_eight
  have a6 : ContainsLayer 6 7 := next at_five u4 (by decide)
  have a7 : ContainsLayer 7 12 := next a6 u5 (by decide)
  have a8 : ContainsLayer 8 18 := next a7 u6 (by decide)
  have a9 : ContainsLayer 9 26 := next a8 u7 (by decide)
  exact ⟨a9, next a9 u8 (by decide)⟩

end Triangles16.Cert

namespace Triangles16

theorem upper_nine : Upper 9 28 := by
  intro P F all hn
  by_contra! large
  have red := reduced_of_upper all (show Upper (P.card - 1) 20 by rw [hn]; exact upper_eight)
    (by omega)
  have bound := (Cert.until_ten.1 P F all hn red (by omega)).bound Cert.ten_valid
  rw [← Cert.family_eq all,hn] at bound
  exact large.not_ge bound

theorem upper_ten : Upper 10 35 := by
  intro P F all hn
  by_contra! large
  have red := reduced_of_upper all (show Upper (P.card - 1) 28 by rw [hn]; exact upper_nine)
    (by omega)
  have bound := (Cert.until_ten.2 P F all hn red large).bound Cert.ten_valid
  rw [← Cert.family_eq all,hn] at bound
  exact large.not_ge bound

#print axioms upper_nine
#print axioms upper_ten
end Triangles16
