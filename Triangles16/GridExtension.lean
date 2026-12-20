import Triangles16.GridStep

/-!
从经过快速验算的代表返回任意实平面点。两点与三点均不要求是最低度点。
子集分数足够高时，总能按某个顺序补回它们并跨过每一步的门槛。
-/
namespace Triangles16
open Finset Cert Witness

def Backed (k : ℕ) (P : Finset Point) : Prop :=
  ∃ L, Safe k L ∧ ∃ e : SimMap, P.map e.emb = plane L

theorem backed_of_listed {k : ℕ} {rows : List (Grid.Checked k)} {P : Finset Point}
    (m : Listed (Grid.table rows) P) : Backed k P := by
  obtain ⟨L,mem,e,rep⟩ := m
  exact ⟨_,Grid.table_safe mem,e,rep⟩

private theorem promote_one {k : ℕ} {P : Finset Point} {v : Point} (hv : v ∈ P)
    (old : Backed (k+1) (P.erase v)) (score : threshold (15-k) ≤ (triangles P).card)
    (gain : layerLimit (14-k) < (triangles P).card) : Backed k P := by
  obtain ⟨L,ok,e,rep⟩ := old
  have cap := ok
  rw [Safe] at cap
  have lim : (triangles (P.erase v)).card ≤ layerLimit (14-k) := by
    rw [← e.score,rep]
    exact cap.1
  have eq := drop_card (triangles P) v
  rw [erase_triangles] at eq
  have pos : 0 < degree (triangles P) v := by omega
  exact ok.advance rep hv (recover_vertex (mem_triangles P) pos) score

private theorem lift_pair {k goal : ℕ} {P : Finset Point} {v w : Point}
    (hv : v ∈ P) (hw : w ∈ P) (ne : v ≠ w)
    (old : Backed (k+1) ((P.erase v).erase w))
    (gate : threshold (15-k) ≤ goal) (gain : layerLimit (14-k) < goal)
    (want : 2 * (goal - 1) + 6 <
      (triangles P).card + (triangles ((P.erase v).erase w)).card) :
    ∃ x ∈ P, Backed k (P.erase x) := by
  have c := codegree_le_six (F := triangles P) (fun T h => ((mem_triangles P T).mp h).2) ne
  have a := drop_card (triangles P) v
  have b := drop_card (triangles P) w
  have d := drop_card (triangles (P.erase v)) w
  have e := drop_degree (triangles P) v w
  rw [erase_triangles] at a b d e
  by_cases h : goal ≤ (triangles (P.erase v)).card
  · exact ⟨v,hv,promote_one (mem_erase.mpr ⟨ne.symm,hw⟩) old (gate.trans h) (gain.trans_le h)⟩
  · rw [erase_right_comm] at old
    have hit : goal ≤ (triangles (P.erase w)).card := by omega
    exact ⟨w,hw,promote_one (mem_erase.mpr ⟨ne,hv⟩) old (gate.trans hit) (gain.trans_le hit)⟩

private theorem finish_one {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (high : 97 ≤ F.card)
    (hit : ∃ v ∈ P, Backed 0 (P.erase v)) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = sample.map embed := by
  obtain ⟨v,hv,L,ok,e,rep⟩ := hit
  rw [Safe] at ok
  have listed : Listed finalTable (P.erase v) := ⟨L,ok,e,rep⟩
  exact classify_of_listed_deletion hf hv (final_row listed terminal_run) high

theorem classify_from_grid14 {P : Finset Point} {F : Family} {v w : Point}
    {rows : List (Grid.Checked 1)}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (high : 97 ≤ F.card)
    (hv : v ∈ P) (hw : w ∈ P) (ne : v ≠ w)
    (rep : Listed (Grid.table rows) ((P.erase v).erase w))
    (core : 66 ≤ (triangles ((P.erase v).erase w)).card) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = sample.map embed := by
  apply finish_one hf high
  rw [family_eq hf] at high
  exact lift_pair (k := 0) (goal := 79) hv hw ne (backed_of_listed rep) (by decide) (by decide)
    (by change 162 < _; omega)

private theorem after_three {P : Finset Point} {a b c : Point}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (high : 97 ≤ (triangles P).card)
    (core : 59 ≤ (triangles (((P.erase a).erase b).erase c)).card) :
    79 ≤ (triangles (P.erase a)).card ∨ 79 ≤ (triangles (P.erase b)).card ∨
    79 ≤ (triangles (P.erase c)).card := by
  have pair (S : Finset Point) {v w : Point} (ne : v ≠ w) :
      degree (triangles S) w ≤ degree (triangles (S.erase v)) w + 6 := by
    have bound := codegree_le_six (F := triangles S)
      (fun T h => ((mem_triangles S T).mp h).2) ne
    have eq := drop_degree (triangles S) v w
    rw [erase_triangles] at eq
    omega
  have drop (S : Finset Point) (v : Point) :
      (triangles (S.erase v)).card + degree (triangles S) v = (triangles S).card := by
    rw [← erase_triangles]
    exact drop_card _ _
  have := pair P hab
  have := pair P hac
  have := pair (P.erase a) hbc
  have := drop P a
  have := drop P b
  have := drop P c
  have := drop (P.erase a) b
  have := drop ((P.erase a).erase b) c
  omega

/-- 任取三个不同的外点。只要十三点核有 59 分且有已验收的代表，便足以分类。 -/
theorem classify_from_grid13 {P : Finset Point} {F : Family} {a b c : Point}
    {rows : List (Grid.Checked 2)}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (high : 97 ≤ F.card)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (rep : Listed (Grid.table rows) (((P.erase a).erase b).erase c))
    (core : 59 ≤ (triangles (((P.erase a).erase b).erase c)).card) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = sample.map embed := by
  apply finish_one hf high
  rw [family_eq hf] at high
  have old := backed_of_listed rep
  have promote {S : Finset Point} {v w : Point}
      (hv : v ∈ S) (hw : w ∈ S) (ne : v ≠ w)
      (ready : Backed 2 ((S.erase v).erase w))
      (cap : 59 ≤ (triangles ((S.erase v).erase w)).card)
      (score : 79 ≤ (triangles S).card) : Backed 0 S := by
    obtain ⟨x,hx,h⟩ := lift_pair (k := 1) (goal := 66) hv hw ne ready (by decide) (by decide)
      (by change 136 < _; omega)
    exact promote_one (k := 0) hx h score (by change 74 < _; omega)
  have swap (S : Finset Point) (x y : Point) :
      (S.erase x).erase y = (S.erase y).erase x := by rw [erase_right_comm]
  rcases after_three hab hac hbc high core with h|h|h
  · exact ⟨a,ha,promote (mem_erase.mpr ⟨hab.symm,hb⟩) (mem_erase.mpr ⟨hac.symm,hc⟩)
      hbc old core h⟩
  · rw [swap P a b] at old core
    exact ⟨b,hb,promote (mem_erase.mpr ⟨hab,ha⟩) (mem_erase.mpr ⟨hbc.symm,hc⟩)
      hac old core h⟩
  · rw [swap (P.erase a) b c,swap P a c] at old core
    exact ⟨c,hc,promote (mem_erase.mpr ⟨hac,ha⟩) (mem_erase.mpr ⟨hbc,hb⟩)
      hab old core h⟩

#print axioms classify_from_grid14
#print axioms classify_from_grid13
end Triangles16
