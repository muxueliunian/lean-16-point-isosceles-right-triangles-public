import Triangles16.Sound
import Triangles16.SmallData
import Triangles16.SmallCoverage

/-! 从三角形启动的表检查。单独给出任意实平面四至八点集的上界。 -/
namespace Triangles16.Cert
open Finset Witness
noncomputable section

def Starts (C : List Row) : Prop :=
  ∃ r ∈ C, plane r.pts = initialTriangle ∧ 1 ≤ r.score

theorem initial_plane : plane [(0,0),(1,-1),(2,0)] = initialTriangle := by
  have ep (p : ZPoint) : embed p = ((p.1 : ℝ),(p.2 : ℝ)) := rfl
  simp [plane,initialTriangle,ep]

theorem family_eq {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) : F = triangles P :=
  Finset.ext fun T => (hf T).trans (mem_triangles P T).symm

/-- 只在八点以内使用 Reached，故不需要核验九点起点。 -/
theorem small_fit {C : List Row} {cut : ℕ → ℕ} (checked : valid cut C = true)
    (start : Starts C) (gates : ∀ n, n ≤ 8 → cut n ≤ threshold n)
    {P : Finset Point} {F : Family} (path : Reached P F) (size : P.card ≤ 8) :
    F = triangles P ∧ Fits C P := by
  induction path with
  | @triangle P F hn all score =>
    obtain ⟨r,hr,first,ok⟩ := start
    obtain ⟨T,hT⟩ := card_pos.mp score
    obtain ⟨sub,tri⟩ := (all T).mp hT
    have eq := eq_of_subset_of_card_le sub (by rw [hn,tri.1])
    obtain ⟨e,he⟩ := triangle_frame (show IsRightIsosceles P from eq ▸ tri)
    exact ⟨family_eq all,r,hr,e,he.trans first.symm,
      (Coverage.upper_three P _ (mem_triangles P) hn).trans ok⟩
  | nine hn _ _ _ => omega
  | @grow P F v prev hv limit byPair all score ih =>
    have old := ih (by rw [card_erase_of_mem hv]; omega)
    have eq := family_eq all
    exact ⟨eq, Fits.grow checked old.2 hv limit byPair
      ((gates _ size).trans (by rw [← eq]; exact score))⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem small_valid : valid threshold small = true := by decide +kernel

-- 移除一个必要转移，或者让第一行的分数、坐标出错，内核必须拒绝。
example : Row.ok threshold small { small0 with links := small0.links.tail } = false := by
  decide +kernel
example : Row.ok threshold small { small0 with score := 2 } = false := by decide +kernel
example : Row.ok threshold small { small0 with pts := [(0,0),(1,-1),(3,0)] } = false := by
  decide +kernel

theorem small_bound (P : Finset Point) (F : Family) (path : Reached P F)
    (size : P.card ≤ 8) : F.card ≤ layerLimit P.card := by
  have start : Starts small := ⟨small0,List.mem_cons_self,initial_plane,by decide⟩
  obtain ⟨eq,rep⟩ := small_fit small_valid start (fun _ _ => le_rfl) path size
  rw [eq]
  exact rep.bound small_valid

end
end Triangles16.Cert

namespace Triangles16

theorem upper_four_to_eight :
    Upper 4 4 ∧ Upper 5 8 ∧ Upper 6 11 ∧ Upper 7 15 ∧ Upper 8 20 :=
  Coverage.uppers_of_small Cert.small_bound

theorem upper_seven : Upper 7 15 := upper_four_to_eight.2.2.2.1
theorem upper_eight : Upper 8 20 := upper_four_to_eight.2.2.2.2

#print axioms upper_four_to_eight
end Triangles16
