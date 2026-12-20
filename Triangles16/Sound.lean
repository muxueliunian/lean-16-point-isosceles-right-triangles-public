import Triangles16.Certificate

/-! 用经过核验的转移传递分数上界。无需信任外部程序对规范形或得分的判断。 -/
namespace Triangles16.Cert
open Finset Witness
noncomputable section

/-- 一行只需能容纳真实分数。若为保守上界，检查器只会多检查一些转移。 -/
def Fits (C : List Row) (P : Finset Point) : Prop :=
  ∃ r ∈ C, ∃ e : SimMap, P.map e.emb = plane r.pts ∧ (triangles P).card ≤ r.score

variable {C : List Row} {P : Finset Point} {cut : ℕ → ℕ}

theorem Fits.bound (hc : valid cut C = true) (rep : Fits C P) :
    (triangles P).card ≤ layerLimit P.card := by
  obtain ⟨r,hr,e,eq,score⟩ := rep
  have ok := List.all_eq_true.mp hc r hr
  obtain ⟨nodup,limit⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have card := congrArg Finset.card eq
  rw [card_map,plane,card_map,List.toFinset_card_of_nodup nodup] at card
  rw [card]
  exact score.trans limit

private theorem link_sound {l : Link} {P : List ZPoint} {z : ZPoint} {score : ℕ}
    (h : l.accept C P z score = true) :
    ∃ r ∈ C, ∃ e : SimMap, (plane (z :: P)).map e.emb = plane r.pts ∧ score = r.score := by
  unfold Link.accept at h
  cases hl : C[l.idx]? with
  | none => simp [hl] at h
  | some r =>
    simp only [hl, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e,he⟩ := Transform.sound h.2.2
    exact ⟨r,List.mem_of_getElem? hl,e,he,h.2.1⟩

private theorem advance {r : Row} (ok : Row.ok cut C r = true) {v : Point}
    (fresh : v ∉ plane (r.pts.map twice)) (lim : r.pts.length < 16)
    (pos : 0 < degree (triangles (insert v (plane (r.pts.map twice)))) v)
    (score : (triangles (plane r.pts)).card ≤ r.score)
    (gate : cut (r.pts.length + 1) ≤
      (triangles (insert v (plane (r.pts.map twice)))).card) :
    Fits C (insert v (plane (r.pts.map twice))) := by
  obtain ⟨z,hz,rfl,bd⟩ := increment fresh pos
  have total := bd.trans (Nat.add_le_add_right score _)
  have tall := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).resolve_left
    (by simp [lim])
  have checked := Bag.checked_build tall hz
  have hnew : z ∉ r.pts.map twice := by simpa [plane] using fresh
  have enough := gate.trans total
  simp only [Row.test, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.any_eq_true] at checked
  obtain ⟨l,_,good⟩ := checked.resolve_left (not_or.mpr ⟨enough.not_gt,hnew⟩)
  obtain ⟨s,hs,e,he,eq⟩ := link_sound good
  simp only [plane,List.toFinset_cons,map_insert] at he
  exact ⟨s,hs,e,by rw [map_insert]; exact he,total.trans_eq eq⟩

theorem Fits.grow (hc : valid cut C = true) {v : Point} (prev : Fits C (P.erase v))
    (hv : v ∈ P) (limit : P.card ≤ 16)
    (byPair : ∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c)
    (gate : cut P.card ≤ (triangles P).card) : Fits C P := by
  obtain ⟨r,hr,e,eq,score⟩ := prev
  have ok : Row.ok cut C r = true := List.all_eq_true.mp hc r hr
  have nodup := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have card := congrArg Finset.card eq
  rw [card_map,card_erase_of_mem hv,plane,card_map,List.toFinset_card_of_nodup nodup] at card
  have size : r.pts.length + 1 = P.card := by
    have := card_pos.mpr (show P.Nonempty from ⟨v,hv⟩)
    omega
  let g := e.thenMap scale2
  have old : (P.erase v).map g.emb = plane (r.pts.map twice) := by
    rw [← plane_twice, ← eq, map_map]
    rfl
  have new : insert (g.emb v) (plane (r.pts.map twice)) = P.map g.emb := by
    rw [← old,← map_insert,insert_erase hv]
  have fresh : g.emb v ∉ plane (r.pts.map twice) := by rw [← old]; simp
  have pos : 0 < degree (triangles (insert (g.emb v) (plane (r.pts.map twice)))) (g.emb v) := by
    obtain ⟨b,hb,c,hc',ne,h⟩ := byPair
    rw [new]
    have ht := (g.triangle _).mpr (completion_triangle ne h)
    simp only [map_insert,map_singleton] at ht
    refine card_pos.mpr ⟨{g.emb v,g.emb b,g.emb c}, mem_filter.mpr
      ⟨(mem_triangles _ _).mpr ⟨?_,ht⟩,by simp⟩⟩
    exact insert_subset (mem_map_of_mem _ hv) (insert_subset (mem_map_of_mem _ (mem_erase.mp hb).2)
      (singleton_subset_iff.mpr (mem_map_of_mem _ (mem_erase.mp hc').2)))
  have next := advance ok fresh (by omega) pos (by rw [← eq,e.score]; exact score)
    (by rw [new,g.score,size]; exact gate)
  rw [new] at next
  obtain ⟨s,hs,f,he,bd⟩ := next
  rw [map_map] at he
  rw [g.score] at bd
  exact ⟨s,hs,g.thenMap f,he,bd⟩

end
end Triangles16.Cert
