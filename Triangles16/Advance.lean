import Triangles16.SeedList
import Triangles16.Normalize
import Triangles16.LastBound

/-!
在无序点对的六补点计数树上直接列出达标新点。相似去重必须给出映射，
否则保留原行。这里没有从外部导入层间转移。
-/
namespace Triangles16.Cert
open Finset Witness

def Bag.select (pred : ZPoint → ℕ → Bool) : Bag → List ZPoint
  | .nil => []
  | .node p n l r =>
    let rest := select pred l ++ select pred r
    if pred p n then p :: rest else rest

theorem Bag.selected {pred : ZPoint → ℕ → Bool} {t : Bag} {z : ZPoint}
    (pos : 0 < t.get z) (good : pred z (t.get z) = true) : z ∈ t.select pred := by
  induction t with
  | nil => simp [get] at pos
  | node p n l r il ir =>
    by_cases h : z = p
    · subst z
      simp [get] at good
      simp [select,good]
    have inside : z ∈ select pred l ++ select pred r := by
      by_cases before : Bag.before z p = true
      · simp [get,h,before] at pos good
        exact List.mem_append.mpr (Or.inl (il pos good))
      · simp [get,h,before] at pos good
        exact List.mem_append.mpr (Or.inr (ir pos good))
    rw [select]
    split
    · exact List.mem_cons_of_mem _ inside
    · exact inside

/-- 计数树的旧点重数之和除以三。对有重复点的输入退回到无序三元组计数。 -/
def cap (L : List ZPoint) (t : Bag) : ℕ :=
  let old := L.map twice
  if old.Nodup then (old.map t.get).sum / 3 else (faces L).card

theorem cap_upper (L : List ZPoint) :
    (triangles (plane L)).card ≤ cap L (Bag.build (places L)) := by
  unfold cap
  dsimp only
  split
  next h => have := old_total _ h; omega
  next => exact (faces_score L).le

def rise (goal : ℕ) (L : List ZPoint) : Shapes :=
  let old := L.map twice
  let t := Bag.build (places L)
  let score := cap L t
  let zs := t.select (fun z n => decide (goal ≤ score + n) && !old.contains z)
  zs.map (fun z => z :: old)

theorem Listed.compacted {C : Shapes} {P : Finset Point} (h : Listed C P) :
    Listed (compact C) P := by
  obtain ⟨L,m,e,he⟩ := h
  obtain ⟨Q,n,f,hf⟩ := compact_sound m
  rw [← he,map_map] at hf
  exact ⟨Q,n,e.thenMap f,hf⟩

theorem Listed.advance {C : Shapes} {P : Finset Point} {v : Point} {goal : ℕ}
    (h : Listed C (P.erase v)) (hv : v ∈ P)
    (pair : ∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c)
    (gate : goal ≤ (triangles P).card) :
    Listed (compact (C.flatMap (rise goal))) P := by
  obtain ⟨L,m,e,he⟩ := h
  let g := e.thenMap scale2
  have old : (P.erase v).map g.emb = plane (L.map twice) := by
    rw [← plane_twice, ← he, map_map]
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
  let t := Bag.build (places L)
  have live : 0 < t.get z := by
    unfold t
    rw [Bag.get_build]
    exact List.count_pos_iff.mpr hz
  have test : goal ≤ cap L t + t.get z := by
    unfold t
    rw [Bag.get_build]
    exact gate.trans (bound.trans (Nat.add_le_add_right (cap_upper L) _))
  have member : z :: L.map twice ∈ rise goal L := by
    refine List.mem_map.mpr ⟨z,Bag.selected live ?_,rfl⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true test,by simp [free]⟩
  refine Listed.compacted ⟨_,List.mem_flatMap.mpr ⟨L,m,member⟩,g,?_⟩
  rw [← new,← ez]
  simp [plane]

/-- 每一步都作相似去重。最后一步直接使用十二分门槛。 -/
def normalGrowth : ℕ → Shapes
  | 0 => [[(0,0),(1,-1),(2,0)]]
  | i+1 => compact ((normalGrowth i).flatMap (rise (if i = 4 then 12 else 0)))

private theorem early {P : Finset Point} (g : Generated P) (n : P.card ≤ 7) :
    Listed (normalGrowth (P.card - 3)) P := by
  induction g with
  | triangle t =>
    obtain ⟨e,he⟩ := triangle_frame t
    rw [t.1]
    exact ⟨_,List.mem_cons_self,e,he.trans initial_plane.symm⟩
  | @grow P v old fresh pair ih =>
    rw [card_insert_of_notMem fresh] at n ⊢
    have := old.size
    have prev := ih (by omega)
    have hp : Listed (normalGrowth (P.card - 3)) ((insert v P).erase v) := by
      rwa [erase_insert fresh]
    have witness : ∃ b ∈ (insert v P).erase v, ∃ c ∈ (insert v P).erase v,
        b ≠ c ∧ v ∈ sixThirds b c := by rwa [erase_insert fresh]
    rw [show P.card + 1 - 3 = P.card - 3 + 1 by omega,normalGrowth,
      if_neg (show P.card - 3 ≠ 4 by omega)]
    exact hp.advance (mem_insert_self _ _) witness (Nat.zero_le _)

theorem ordinary_eight {P : Finset Point} (g : Generated P)
    (size : P.card = 8) (high : 12 ≤ (triangles P).card) :
    Listed (normalGrowth 5) P := by
  cases g with
  | triangle t => have := t.1; omega
  | @grow Q v old fresh pair =>
    rw [card_insert_of_notMem fresh] at size
    have prev := early old (by omega)
    rw [show Q.card - 3 = 4 by omega] at prev
    have hp : Listed (normalGrowth 4) ((insert v Q).erase v) := by rwa [erase_insert fresh]
    exact hp.advance (mem_insert_self _ _) (by rwa [erase_insert fresh]) high

#print axioms Listed.advance
#print axioms ordinary_eight
end Triangles16.Cert
