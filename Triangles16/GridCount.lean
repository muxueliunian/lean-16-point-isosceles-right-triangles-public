import Triangles16.Convolution
import Triangles16.Digits
import Triangles16.Advance

/-!
网格只限制交给快速检查器的整数代表。任一输入都要先验证坐标范围。
旧点和达标补点在同一张表中逐位读取，不预设表内数值或候选清单的正确性。
-/
namespace Triangles16.Cert.Grid
open Witness

def box (z : ZPoint) : Prop :=
  -16 ≤ z.1 ∧ z.1 ≤ 32 ∧ -16 ≤ z.2 ∧ z.2 ≤ 32

instance : DecidablePred box := fun z => by unfold box; infer_instance

theorem index_lt {z : ZPoint} (h : box z) : idx z < 2401 := by
  unfold box at h
  unfold idx
  omega

theorem index_inj {z w : ZPoint} (hz : box z) (hw : box w) (h : idx z = idx w) :
    z = w := by
  unfold box at hz hw
  unfold idx at h
  apply Prod.ext <;> omega

private theorem in_grid {P : List ZPoint} (h : fits P = true) {z : ZPoint} (m : z ∈ P) :
    0 ≤ z.1 ∧ z.1 ≤ 8 ∧ 0 ≤ z.2 ∧ z.2 ≤ 8 :=
  of_decide_eq_true (List.all_eq_true.mp h z m)

theorem old_box {P : List ZPoint} (h : fits P = true) {z : ZPoint}
    (m : z ∈ P.map twice) : box z := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  have := in_grid h ha
  simp only [box,twice]
  omega

private theorem pair_mem {a b : ZPoint} {P : List ZPoint} (m : (a,b) ∈ pairs P) :
    a ∈ P ∧ b ∈ P := by
  induction P with
  | nil => simp [pairs] at m
  | cons x xs ih =>
    rw [pairs] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp m
      cases e
      simp [hy]
    · exact ⟨List.mem_cons_of_mem _ (ih m).1,List.mem_cons_of_mem _ (ih m).2⟩

theorem place_box {P : List ZPoint} (h : fits P = true) {z : ZPoint}
    (m : z ∈ places P) : box z := by
  obtain ⟨⟨a,b⟩,ab,s⟩ := List.mem_flatMap.mp m
  have ha := in_grid h (pair_mem ab).1
  have hb := in_grid h (pair_mem ab).2
  change z ∈ [twice (a.1 - (b.2-a.2), a.2 + (b.1-a.1)),
    twice (a.1 + (b.2-a.2), a.2 - (b.1-a.1)),
    twice (b.1 - (a.2-b.2), b.2 + (a.1-b.1)),
    twice (b.1 + (a.2-b.2), b.2 - (a.1-b.1)),
    (a.1+b.1-(b.2-a.2),a.2+b.2+(b.1-a.1)),
    (b.1+a.1-(a.2-b.2),b.2+a.2+(a.1-b.1))] at s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at s
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [box,twice] <;> omega

private theorem six_length (l : List (ZPoint × ZPoint)) :
    (l.flatMap fun ab => six ab.1 ab.2).length = 6 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have : (six a.1 a.2).length = 6 := rfl
    omega

private theorem pair_length (P : List ZPoint) :
    2 * (pairs P).length + P.length = P.length * P.length := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [pairs,List.length_append,List.length_map,List.length_cons]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem short {P : List ZPoint} (len : P.length ≤ 15) :
    ((full P).map idx).length < 1024 := by
  simp only [full,places,List.length_map,List.length_append,six_length]
  have := pair_length P
  have := Nat.mul_le_mul len len
  omega

theorem packed {P : List ZPoint} (h : fits P = true) :
    hist P = Digits.pack ((full P).map idx) := by
  rw [hist_eq h]
  simp only [Digits.pack,Digits.B,List.map_map,Function.comp_def]

private theorem count_mono (z : ZPoint) (L : List ZPoint) :
    L.count z ≤ (L.map idx).count (idx z) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.count_cons,List.count_cons]
    by_cases hx : x = z
    · subst x; simpa using ih
    · simp only [beq_iff_eq,hx,↓reduceIte]; omega

def mass (P : List ZPoint) : ℕ :=
  ((P.map twice).map (fun z => Digits.digit (hist P) (idx z) - 3)).sum / 3

private theorem degree_le {P : List ZPoint} (h : fits P = true) (len : P.length ≤ 15)
    (z : ZPoint) (mem : z ∈ P.map twice) :
    (Bag.build (places P)).get z ≤ Digits.digit (hist P) (idx z) - 3 := by
  rw [Bag.get_build,packed h,Digits.read_pack _ (short len)]
  have hit := List.count_pos_iff.mpr mem
  have le := count_mono z (full P)
  simp only [full,List.count_append] at le ⊢
  omega

theorem mass_upper {P : List ZPoint} (h : fits P = true) (len : P.length ≤ 15)
    (no : (P.map twice).Nodup) :
    (triangles (plane P)).card ≤ mass P := by
  have le := old_total P no
  unfold mass
  suffices ((P.map twice).map (Bag.build (places P)).get).sum ≤
      ((P.map twice).map (fun z => Digits.digit (hist P) (idx z) - 3)).sum by omega
  have aux (L : List ZPoint) (sub : ∀ z ∈ L, z ∈ P.map twice) :
      (L.map (Bag.build (places P)).get).sum ≤
        (L.map (fun z => Digits.digit (hist P) (idx z) - 3)).sum := by
    induction L with
    | nil => exact le_rfl
    | cons z L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (degree_le h len z (sub _ List.mem_cons_self))
        (ih fun x m => sub x (List.mem_cons_of_mem _ m))
  exact aux _ fun _ m => m

/-- 允许表只含已知旧点和已经提交的补点。新点坐标必须落在单射区域内。 -/
def covers (P : List ZPoint) (goal : ℕ) (extra : List ZPoint) : Bool :=
  extra.all (fun z => decide (box z)) &&
    Digits.check (hist P) (max 1 (goal - mass P)) (((P.map twice) ++ extra).map idx)

theorem covers_sound {P extra : List ZPoint} {goal : ℕ} (h : fits P = true)
    (len : P.length ≤ 15) (ok : covers P goal extra = true)
    {z : ZPoint} (m : z ∈ places P) (fresh : z ∉ P.map twice)
    (high : goal ≤ mass P + (places P).count z) : z ∈ extra := by
  obtain ⟨inside,bits⟩ := Bool.and_eq_true_iff.mp ok
  rw [packed h] at bits
  have hz := place_box h m
  have pos := List.count_pos_iff.mpr m
  have bound := count_mono z (full P)
  simp only [full,List.count_append] at bound
  have grew := Digits.covered (short len) (index_lt hz) (by omega)
    (by unfold full; omega) bits
  obtain ⟨w,mw,eq⟩ := List.mem_map.mp grew
  rcases List.mem_append.mp mw with old|new
  · exact False.elim (fresh (index_inj (old_box h old) hz eq ▸ old))
  · have hw : box w := of_decide_eq_true (List.all_eq_true.mp inside w new)
    exact index_inj hw hz eq ▸ new

#print axioms mass_upper
#print axioms covers_sound
end Triangles16.Cert.Grid
