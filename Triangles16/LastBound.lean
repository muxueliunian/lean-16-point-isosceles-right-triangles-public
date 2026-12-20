import Triangles16.LastTest

/-! 用同一张补点计数表核验父构型的得分上界和添加任意实点后的得分上界。 -/
namespace Triangles16.Cert
open Finset Witness
noncomputable section

private theorem pairs_sub {P Q : List ZPoint} (h : P.Sublist Q) :
    (pairs P).Sublist (pairs Q) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    rw [pairs]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a h ih =>
    rw [pairs,pairs]
    exact (h.map _).append ih

private theorem drop_insert {Q : Finset Point} {v : Point} (fresh : v ∉ Q) :
    (triangles Q).card + degree (triangles (insert v Q)) v =
      (triangles (insert v Q)).card := by
  have eq : dropPoint (triangles (insert v Q)) v = triangles Q := by
    apply Finset.ext
    intro U
    rw [drop_complete (mem_triangles (insert v Q)) v U, erase_insert fresh, mem_triangles]
  rw [← drop_card (triangles (insert v Q)) v,eq]

private theorem without (P : List ZPoint) (z : ZPoint) :
    plane ((P.filter fun x => twice x != z).map twice) =
      (plane (P.map twice)).erase (embed z) := by
  ext v
  constructor
  · intro hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    obtain ⟨hx,ne⟩ := List.mem_filter.mp hx
    exact mem_erase.mpr ⟨embed.injective.ne (by simpa using ne),
      mem_map_of_mem _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))⟩
  · intro hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    have ne : twice x ≠ z := fun e => hne (by rw [e])
    exact mem_map_of_mem _ (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨hx,by simp [ne]⟩,rfl⟩))

/-- 去掉一个旧点再补回。原列表含有的候选至少和删点后一样多。 -/
theorem old_degree (P : List ZPoint) (z : ZPoint) (hz : z ∈ P.map twice) :
    degree (triangles (plane (P.map twice))) (embed z) ≤ (places P).count z := by
  let S := P.filter (fun x => twice x != z)
  let Q := plane (S.map twice)
  have sub : S.Sublist P := List.filter_sublist
  have more : (places S).Sublist (places P) := (pairs_sub sub).flatMap _
  have del : Q = (plane (P.map twice)).erase (embed z) := without P z
  have new : insert (embed z) Q = plane (P.map twice) := by
    rw [del]
    exact insert_erase (mem_map_of_mem embed (List.mem_toFinset.mpr hz))
  have fresh : embed z ∉ Q := by rw [del]; simp
  rw [← new]
  by_cases pos : 0 < degree (triangles (insert (embed z) Q)) (embed z)
  · obtain ⟨w,_,he,bd⟩ := increment (P := S) fresh pos
    have eq := embed.injective he
    subst w
    have h := drop_insert fresh
    have scaled : (triangles Q).card = (triangles (plane S)).card := by
      unfold Q
      rw [← plane_twice, SimMap.score]
    change (triangles (insert (embed z) Q)).card ≤ _ at bd
    have := more.count_le z
    omega
  · omega

theorem old_total (P : List ZPoint) (no : (P.map twice).Nodup) :
    3 * (triangles (plane P)).card ≤ ((P.map twice).map (Bag.build (places P)).get).sum := by
  have scale : (triangles (plane (P.map twice))).card = (triangles (plane P)).card := by
    rw [← plane_twice, SimMap.score]
  rw [← scale, ← total_degree (mem_triangles (plane (P.map twice))), ← List.sum_toFinset _ no]
  unfold plane
  rw [sum_map]
  apply sum_le_sum
  intro z hz
  rw [Bag.get_build]
  exact old_degree _ _ (List.mem_toFinset.mp hz)

/-- 真实直角三角形数若达到 97，则与下界见证相似。新点可有任意实坐标。 -/
theorem last_classify {r : List ZPoint × ℕ} (ok : lastOK r = true)
    {P : Finset Point} {v : Point} (hv : v ∈ P) {e : SimMap}
    (rep : (P.erase v).map e.emb = plane r.1) (high : 97 ≤ (triangles P).card) :
    (triangles P).card = 97 ∧ ∃ f : SimMap, P.map f.emb = sample.map embed := by
  simp only [lastOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨no,_,cap⟩,mass⟩,all⟩ := ok
  have total := old_total _ no
  rw [mass] at total
  have oldScore : (triangles (plane r.1)).card ≤ r.2 := by omega
  let g := e.thenMap scale2
  let Q := plane (r.1.map twice)
  have old : (P.erase v).map g.emb = Q := by
    unfold Q
    rw [← plane_twice, ← rep, map_map]
    rfl
  have new : insert (g.emb v) Q = P.map g.emb := by
    rw [← old,← map_insert,insert_erase hv]
  have fresh : g.emb v ∉ Q := by rw [← old]; simp
  rw [← g.score,← new] at high ⊢
  by_cases pos : 0 < degree (triangles (insert (g.emb v) Q)) (g.emb v)
  · obtain ⟨z,hz,hv',bd⟩ := increment (P := r.1) fresh pos
    have ne : z ∉ r.1.map twice := by
      intro h
      exact fresh (hv' ▸ (show embed z ∈ Q from mem_map_of_mem _ (List.mem_toFinset.mpr h)))
    have check := Bag.checked_build all hz
    simp only [finalPlace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.contains_iff_mem, List.any_eq_true] at check
    have limit : (triangles (insert (g.emb v) Q)).card ≤ r.2 + (places r.1).count z :=
      bd.trans (Nat.add_le_add_right oldScore _)
    obtain ⟨eq,t,_,good⟩ := check.resolve_left (not_or.mpr ⟨(high.trans limit).not_gt,ne⟩)
    obtain ⟨f,hf⟩ := Transform.sound good
    rw [winner_eq, List.toFinset_cons, map_insert, hv'] at hf
    refine ⟨(limit.trans_eq eq).antisymm high,g.thenMap f,?_⟩
    change P.map (g.emb.trans f.emb) = _
    rw [← map_map,← new]
    exact hf
  · have eq := drop_insert fresh
    have scaled : (triangles Q).card = (triangles (plane r.1)).card := by
      unfold Q
      rw [← plane_twice, SimMap.score]
    omega

/-- 对任意实点 v，只要删去 v 后可相似变换到一个验收过的代表，就有原题的 97 上界。 -/
theorem last_bound {r : List ZPoint × ℕ} (ok : lastOK r = true)
    {P : Finset Point} {v : Point} (hv : v ∈ P) {e : SimMap}
    (rep : (P.erase v).map e.emb = plane r.1) : (triangles P).card ≤ 97 := by
  by_cases h : 97 ≤ (triangles P).card
  · exact (last_classify ok hv rep h).1.le
  · omega

end
end Triangles16.Cert
