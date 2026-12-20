import Triangles16.RunBlocks

/-!
按单个代表逐层验证。每条边可以独立选择相似变换和后继代表。
证书只用证明分数上界和达标补点的覆盖，无须在内核中为整个子表排序。
-/
namespace Triangles16.Cert
open Finset Witness

/-- 参数 k 表示到十五点层还要添加的点数。终层复用已验收的代表表。 -/
def Safe : ℕ → List ZPoint → Prop
  | 0, L => L ∈ finalTable
  | k+1, L => (triangles (plane L)).card ≤ layerLimit (14-k) ∧
      ∀ z ∈ places L, z ∉ L.map twice →
        threshold (15-k) ≤ (triangles (plane L)).card + (places L).count z →
          ∃ Q, Safe k Q ∧ ∃ e : SimMap, (plane (z :: L.map twice)).map e.emb = plane Q

/-- 允许以任何已证上界代替父行的精确分数。 -/
theorem safe_step {k s : ℕ} {L : List ZPoint}
    (score : (triangles (plane L)).card ≤ s) (limit : s ≤ layerLimit (14-k))
    (next : ∀ z ∈ places L, z ∉ L.map twice → threshold (15-k) ≤ s + (places L).count z →
      ∃ Q, Safe k Q ∧ ∃ e : SimMap, (plane (z :: L.map twice)).map e.emb = plane Q) :
    Safe (k+1) L := by
  rw [Safe]
  exact ⟨score.trans limit,fun z m free gate =>
    next z m free (gate.trans (Nat.add_le_add_right score _))⟩

/-- 已通过整块检查的代表也可单独用作后继证明。 -/
theorem safe_of_run {k : ℕ} {C : Shapes} {L : List ZPoint}
    (ok : run k C = true) (m : L ∈ C) (size : (plane L).card + k = 15) :
    Safe k L := by
  induction k generalizing C L with
  | zero =>
    rw [run] at ok
    have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok L m)).2
    obtain ⟨r,hr,hL⟩ := List.any_eq_true.mp test
    rw [Safe]
    exact List.mem_map.mpr ⟨r,hr,eq_of_beq hL⟩
  | succ k ih =>
    rw [run] at ok
    obtain ⟨limits,tail⟩ := Bool.and_eq_true_iff.mp ok
    let t := Bag.build (places L)
    have lim : cap L t ≤ layerLimit L.toFinset.card :=
      of_decide_eq_true (List.all_eq_true.mp limits L m)
    have n : L.toFinset.card = 14 - k := by
      rw [plane,card_map] at size
      omega
    rw [n] at lim
    apply safe_step (cap_upper L) lim
    intro z hz fresh high
    have live : 0 < t.get z := by
      rw [show t = Bag.build (places L) from rfl,Bag.get_build]
      exact List.count_pos_iff.mpr hz
    have test : threshold (15-k) ≤ cap L t + t.get z := by
      rw [show t = Bag.build (places L) from rfl,Bag.get_build]
      exact high
    have gen : z :: L.map twice ∈ rise (threshold (15-k)) L := by
      refine List.mem_map.mpr ⟨z,Bag.selected live ?_,rfl⟩
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true test,by simp [fresh]⟩
    obtain ⟨Q,mem,e,eq⟩ := compact_sound (List.mem_flatMap.mpr ⟨L,m,gen⟩)
    refine ⟨Q,ih tail mem ?_,e,eq⟩
    have len : (plane (L.map twice)).card = (plane L).card := by
      rw [← plane_twice,card_map]
    have free : z ∉ (L.map twice).toFinset := by simpa using fresh
    rw [← eq,card_map,plane,card_map,List.toFinset_cons,card_insert_of_notMem free]
    rw [plane,card_map] at len
    omega

/-- 把实平面上的一次加点映到整数表，允许为后继重新选择坐标。 -/
theorem Safe.advance {k : ℕ} {L : List ZPoint} {P : Finset Point} {v : Point} {e : SimMap}
    (ok : Safe (k+1) L) (rep : (P.erase v).map e.emb = plane L) (hv : v ∈ P)
    (pair : ∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c)
    (gate : threshold (15-k) ≤ (triangles P).card) :
    ∃ Q, Safe k Q ∧ ∃ f : SimMap, P.map f.emb = plane Q := by
  let g := e.thenMap scale2
  have old : (P.erase v).map g.emb = plane (L.map twice) := by
    rw [← plane_twice,← rep,map_map]
    rfl
  have new : insert (g.emb v) (plane (L.map twice)) = P.map g.emb := by
    rw [← old,← map_insert,insert_erase hv]
  have fresh : g.emb v ∉ plane (L.map twice) := by rw [← old]; simp
  have pos : 0 < degree (triangles (insert (g.emb v) (plane (L.map twice)))) (g.emb v) := by
    obtain ⟨b,hb,c,hc,ne,p⟩ := pair
    rw [new,g.degree_eq]
    exact card_pos.mpr ⟨{v,b,c},mem_filter.mpr ⟨(mem_triangles _ _).mpr
      ⟨by simp [insert_subset_iff,hv,(mem_erase.mp hb).2,(mem_erase.mp hc).2],
       completion_triangle ne p⟩,by simp⟩⟩
  obtain ⟨z,hz,ez,bound⟩ := increment fresh pos
  rw [new,g.score] at bound
  have free : z ∉ L.map twice := fun h => fresh
    (ez ▸ (show embed z ∈ plane (L.map twice) from mem_map_of_mem _ (List.mem_toFinset.mpr h)))
  rw [Safe] at ok
  obtain ⟨Q,safe,f,eq⟩ := ok.2 z hz free (gate.trans bound)
  have child : P.map g.emb = plane (z :: L.map twice) := by
    rw [← new,← ez]
    simp [plane]
  rw [← child,map_map] at eq
  exact ⟨Q,safe,g.thenMap f,eq⟩

private def SafeCovered (P : Finset Point) : Prop :=
  (P.card ≤ 15 ∧ ∃ L, Safe (15-P.card) L ∧ ∃ e : SimMap, P.map e.emb = plane L) ∨
  (P.card = 16 ∧ (triangles P).card = 97 ∧
    ∃ e : SimMap, P.map e.emb = sample.map embed)

private theorem safe_checks
    (h : ∀ L ∈ seeds, ∃ Q, Safe 7 Q ∧ ∃ e : SimMap, (plane L).map e.emb = plane Q) :
    FilteredChecks SafeCovered where
  seed P size red score grow ext := by
    obtain ⟨L,m,e,he⟩ := seeds_cover size red score grow ext
    obtain ⟨Q,ok,f,hf⟩ := h L m
    rw [← he,map_map] at hf
    exact Or.inl ⟨by omega,Q,by rw [size]; exact ok,e.thenMap f,hf⟩
  step P v hv _ high gate _ pair old _ := by
    have sz := card_erase_of_mem hv
    rcases old with ⟨_,L,ok,e,rep⟩ | ⟨big,_⟩
    · by_cases last : P.card = 16
      · rw [show 15 - (P.erase v).card = 0 by omega,Safe] at ok
        rw [last] at gate
        have listed : Listed finalTable (P.erase v) := ⟨L,ok,e,rep⟩
        exact Or.inr ⟨last,classify_of_listed_deletion (mem_triangles P) hv
          (final_row listed terminal_run) gate⟩
      · rw [show 15 - (P.erase v).card = (15 - P.card) + 1 by omega] at ok
        refine Or.inl ⟨by omega,ok.advance rep hv pair ?_⟩
        rw [show 15 - (15 - P.card) = P.card by omega]
        exact gate
    · omega
  bound P hP := by
    rcases hP with ⟨small,L,ok,e,rep⟩ | ⟨n,s,_⟩
    · cases hk : 15 - P.card with
      | zero =>
        rw [hk,Safe] at ok
        exact run_bound (show Listed finalTable P from ⟨L,ok,e,rep⟩) terminal_run
      | succ k =>
        rw [hk,Safe,← rep,e.score,show 14-k = P.card by omega] at ok
        exact ok.1
    · rw [n,s]; decide

/-- 只需为每个八点种子提供一个已证明的相似代表。 -/
theorem both_of_safe
    (h : ∀ L ∈ seeds, ∃ Q, Safe 7 Q ∧ ∃ e : SimMap, (plane L).map e.emb = plane Q) :
    Conjecture ∧ ExtremalUnique := by
  have c := safe_checks h
  refine ⟨c.conjecture,?_⟩
  intro P F size hf score
  rw [family_eq hf] at score
  rcases (c.sixteen P size score.ge).1 with ⟨small,_⟩ | ⟨_,_,rep⟩
  · omega
  · exact rep

#print axioms safe_step
#print axioms safe_of_run
#print axioms Safe.advance
#print axioms both_of_safe
end Triangles16.Cert
