import Triangles16.GridExtension

/-!
从一个已验收的十二点核补回三个实平面点，再用终层处理第四点。
先在三个外点中删去度最小的点。即使只保留了 64 分，也能保证另外
两个外点各参加至少一个三角形，因而从十三点到十四点可使用补点证书。
-/
namespace Triangles16
open Finset Cert Witness

namespace FourMore

private theorem erase_score (P : Finset Point) (v : Point) :
    (triangles (P.erase v)).card + degree (triangles P) v = (triangles P).card := by
  rw [← erase_triangles]
  exact drop_card _ _

private theorem lose (P : Finset Point) {v w : Point} (ne : v ≠ w) :
    degree (triangles P) w ≤ degree (triangles (P.erase v)) w + 6 := by
  have bound := codegree_le_six (F := triangles P)
    (fun T h => ((mem_triangles P T).mp h).2) ne
  have eq := drop_degree (triangles P) v w
  rw [erase_triangles] at eq
  omega

private theorem backed_bound {k : ℕ} {P : Finset Point} (ready : Backed (k+1) P) :
    (triangles P).card ≤ layerLimit (14-k) := by
  obtain ⟨L,ok,e,rep⟩ := ready
  rw [Safe] at ok
  rw [← e.score,rep]
  exact ok.1

private theorem backed_insert {k : ℕ} {P : Finset Point} {v : Point} (hv : v ∈ P)
    (old : Backed (k+1) (P.erase v)) (score : threshold (15-k) ≤ (triangles P).card)
    (pos : 0 < degree (triangles P) v) : Backed k P := by
  obtain ⟨L,ok,e,rep⟩ := old
  exact ok.advance rep hv (recover_vertex (mem_triangles P) pos) score

/-- 保留较高分的十三点集，核分数与十四点分数保证至少有 51 分。 -/
private theorem two_outer {S : Finset Point} {b c : Point}
    (hb : b ∈ S) (hc : c ∈ S) (bc : b ≠ c)
    (old : Backed 3 ((S.erase b).erase c))
    (core : 43 ≤ (triangles ((S.erase b).erase c)).card)
    (score : 64 ≤ (triangles S).card)
    (live : 65 ≤ (triangles S).card ∨
      (0 < degree (triangles S) b ∧ 0 < degree (triangles S) c)) :
    Backed 1 S := by
  have limit : (triangles ((S.erase b).erase c)).card ≤ 52 := backed_bound (k := 2) old
  have db := erase_score S b
  have dc := erase_score S c
  have dbc := erase_score (S.erase b) c
  have loss := lose S bc
  have dcb := erase_score (S.erase c) b
  rw [erase_right_comm] at dcb
  by_cases h : (triangles (S.erase c)).card ≤ (triangles (S.erase b)).card
  · have ready : Backed 2 (S.erase b) :=
      backed_insert (k := 2) (mem_erase.mpr ⟨bc.symm,hc⟩) old (by change 51 ≤ _; omega) (by omega)
    have bound : (triangles (S.erase b)).card ≤ 64 := backed_bound (k := 1) ready
    exact backed_insert (k := 1) hb ready score (by omega)
  · rw [erase_right_comm] at old
    have ready : Backed 2 (S.erase c) :=
      backed_insert (k := 2) (mem_erase.mpr ⟨bc,hb⟩) old (by change 51 ≤ _; omega) (by omega)
    have bound : (triangles (S.erase c)).card ≤ 64 := backed_bound (k := 1) ready
    exact backed_insert (k := 1) hc ready score (by omega)

/-- a 只需在三个外点中度最小，不要求在整个点集上度最小。 -/
private theorem least_outer {S : Finset Point} {a b c : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (old : Backed 3 (((S.erase a).erase b).erase c))
    (score : 79 ≤ (triangles S).card)
    (core : 43 ≤ (triangles (((S.erase a).erase b).erase c)).card)
    (mass : 208 ≤ 2 * (triangles S).card + (triangles (((S.erase a).erase b).erase c)).card)
    (mb : degree (triangles S) a ≤ degree (triangles S) b)
    (mc : degree (triangles S) a ≤ degree (triangles S) c) :
    Backed 0 S := by
  have da := erase_score S a
  have db := erase_score (S.erase a) b
  have dc := erase_score ((S.erase a).erase b) c
  have lab := lose S ab
  have lac := lose S ac
  have lbc := lose (S.erase a) bc
  have enough : 64 ≤ (triangles (S.erase a)).card := by omega
  have ready := two_outer (mem_erase.mpr ⟨ab.symm,hb⟩) (mem_erase.mpr ⟨ac.symm,hc⟩)
    bc old core enough (by omega)
  have bound : (triangles (S.erase a)).card ≤ 74 := backed_bound (k := 0) ready
  exact backed_insert (k := 0) ha ready score (by omega)

end FourMore

/-- 只用十二点核和十五点集的分数，即可检查是否存在一条合格补点路径。 -/
theorem listed15_from_grid12 {S : Finset Point} {a b c : Point}
    {rows : List (Grid.Checked 3)}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rep : Listed (Grid.table rows) (((S.erase a).erase b).erase c))
    (score : 79 ≤ (triangles S).card)
    (core : 43 ≤ (triangles (((S.erase a).erase b).erase c)).card)
    (mass : 208 ≤ 2 * (triangles S).card + (triangles (((S.erase a).erase b).erase c)).card) :
    Listed15 S := by
  have old := backed_of_listed rep
  have swap (P : Finset Point) (x y : Point) :
      (P.erase x).erase y = (P.erase y).erase x := by rw [erase_right_comm]
  have ready : Backed 0 S := by
    let d := degree (triangles S)
    have least : (d a ≤ d b ∧ d a ≤ d c) ∨ (d b ≤ d a ∧ d b ≤ d c) ∨
        (d c ≤ d a ∧ d c ≤ d b) := by omega
    rcases least with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
    · exact FourMore.least_outer ha hb hc ab ac bc old score core mass u v
    · rw [swap S a b] at old core mass
      exact FourMore.least_outer hb ha hc ab.symm bc ac old score core mass u v
    · rw [swap (S.erase a) b c, swap S a c] at old core mass
      exact FourMore.least_outer hc ha hb ac.symm bc.symm ab old score core mass u v
  obtain ⟨L,ok,e,eq⟩ := ready
  rw [Safe] at ok
  exact final_row (show Listed finalTable S from ⟨L,ok,e,eq⟩) terminal_run

/-- 删去一个外点后至少有 79 分，剩余三外点之外的已验收核至少有 50 分。 -/
theorem classify_from_grid12 {P : Finset Point} {F : Family} {v a b c : Point}
    {rows : List (Grid.Checked 3)}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (high : 97 ≤ F.card)
    (hv : v ∈ P) (ha : a ∈ P.erase v) (hb : b ∈ P.erase v) (hc : c ∈ P.erase v)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rep : Listed (Grid.table rows) ((((P.erase v).erase a).erase b).erase c))
    (score : 79 ≤ (triangles (P.erase v)).card)
    (core : 50 ≤ (triangles ((((P.erase v).erase a).erase b).erase c)).card) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = sample.map embed := by
  exact classify_of_listed_deletion hf hv
    (listed15_from_grid12 ha hb hc ab ac bc rep score (by omega) (by omega)) high

#print axioms listed15_from_grid12
#print axioms classify_from_grid12
end Triangles16
