import Triangles16.RunBlocks

/-! 十四点分数达 66 时，剩下的两点不必按最低度选定。 -/
namespace Triangles16
open Finset Cert Witness

private theorem add_to_block {C : Shapes} {S : Finset Point} {w : Point}
    (ok : run 1 C = true) (mem : w ∈ S) (size : S.card = 15)
    (rep : Listed C (S.erase w)) (score : 79 ≤ (triangles S).card) : Listed15 S := by
  have limit := run_bound rep ok
  rw [card_erase_of_mem mem,size] at limit
  change (triangles (S.erase w)).card ≤ 74 at limit
  have eq := drop_card (triangles S) w
  rw [erase_triangles] at eq
  have pos : 0 < degree (triangles S) w := by omega
  have ext := recover_vertex (mem_triangles S) pos
  rw [run] at ok
  exact final_row (rep.advance mem ext score) (Bool.and_eq_true_iff.mp ok).2

/-- 分类从一个通过检查的十四点子集任意加两点而来的全部达标构型。
删去两点时最多重复扣除 6 个含这对点的三角形。 -/
theorem classify_of_two_deletions {P : Finset Point} {F : Family} {v w : Point}
    {C : Shapes} (ok : run 1 C = true)
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (size : P.card = 16) (high : 97 ≤ F.card)
    (hv : v ∈ P) (hw : w ∈ P) (ne : v ≠ w)
    (rep : Listed C ((P.erase v).erase w))
    (core : 66 ≤ (triangles ((P.erase v).erase w)).card) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = sample.map embed := by
  have pair := codegree_le_six (F := F) (fun T h => ((hf T).mp h).2) ne
  have first := drop_card F v
  have other := drop_card F w
  have second := drop_card (dropPoint F v) w
  have share := drop_degree F v w
  rw [family_eq (drop_complete (drop_complete hf v) w)] at second
  have either : 79 ≤ (dropPoint F v).card ∨ 79 ≤ (dropPoint F w).card := by omega
  rw [family_eq (drop_complete hf v),family_eq (drop_complete hf w)] at either
  rcases either with h|h
  · have old := add_to_block ok (mem_erase.mpr ⟨ne.symm,hw⟩)
      (by rw [card_erase_of_mem hv,size]) rep h
    exact classify_of_listed_deletion hf hv old high
  · rw [erase_right_comm] at rep
    have old := add_to_block ok (mem_erase.mpr ⟨ne,hv⟩)
      (by rw [card_erase_of_mem hw,size]) rep h
    exact classify_of_listed_deletion hf hw old high

namespace Cert

def core14 : List ZPoint :=
  [(0,0),(2,-10),(4,6),(6,-4),(8,-14),(10,2),(11,-3),(12,-8),
   (14,8),(16,-2),(18,-12),(20,4),(22,-6),(26,0)]

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem core14_score : (faces core14).card = 74 := by decide +kernel

theorem core14_edges : intoNext 0 [core14] finalTable = true := by decide +kernel

theorem core14_checked : run 1 [core14] = true := run_step core14_edges terminal_run

end Cert

/-- 任意实平面上另外两点的放置方式均被覆盖。 -/
theorem classify_with_core14 {P : Finset Point} {F : Family} {v w : Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (size : P.card = 16) (high : 97 ≤ F.card)
    (hv : v ∈ P) (hw : w ∈ P) (ne : v ≠ w)
    (rep : ∃ e : SimMap, ((P.erase v).erase w).map e.emb = plane core14) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = sample.map embed := by
  obtain ⟨e,he⟩ := rep
  refine classify_of_two_deletions core14_checked hf size high hv hw ne
    ⟨core14,List.mem_cons_self,e,he⟩ ?_
  rw [← e.score,he,faces_score,core14_score]
  decide

#print axioms classify_of_two_deletions
#print axioms Cert.core14_checked
#print axioms classify_with_core14
end Triangles16
