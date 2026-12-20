import Triangles16.GridStep

/-!
父行检查一次互异性。补点的互异性来自实际扩张时的新点条件。
若变换仅将放大后的坐标除以二，就沿原列表顺序匹配一次插入。
其余变换仍以完整的整数分子核对，最后统一交给 Transform.sound。
-/
namespace Triangles16.Cert.Grid
open Witness

/-- 沿相同前缀前进，首个不同的位置必须是补点，其余列表逐项相等。 -/
private def inserted (z : ZPoint) : List ZPoint → List ZPoint → Bool
  | _, [] => false
  | [], q :: qs => (z == twice q) && qs.isEmpty
  | p :: ps, q :: qs =>
    if p == q then inserted z ps qs else (z == twice q) && (p :: ps == qs)

private theorem inserted_perm {z : ZPoint} {P Q : List ZPoint}
    (ok : inserted z P Q = true) : (z :: P.map twice).Perm (Q.map twice) := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => simp [inserted] at ok
    | cons q qs =>
      rw [inserted] at ok
      have hz := eq_of_beq (Bool.and_eq_true_iff.mp ok).1
      have empty : qs = [] := by simpa using (Bool.and_eq_true_iff.mp ok).2
      simpa only [hz,empty,List.map_nil,List.map_cons] using List.Perm.refl [twice q]
  | cons p ps ih =>
    cases Q with
    | nil => simp [inserted] at ok
    | cons q qs =>
      rw [inserted] at ok
      split at ok
      next h =>
        have eq : p = q := eq_of_beq h
        rw [eq,List.map_cons,List.map_cons]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (ih ok))
      next =>
        obtain ⟨hz,eq⟩ := Bool.and_eq_true_iff.mp ok
        simpa only [eq_of_beq hz,eq_of_beq eq,List.map_cons] using
          List.Perm.refl (twice q :: qs.map twice)

private def numerator (t : Transform) (p : ZPoint) : ZPoint :=
  let y := if t.mirror then -p.2 else p.2
  (t.a * p.1 - t.b * y + t.c, t.b * p.1 + t.a * y + t.d)

private def scaled (t : Transform) (q : ZPoint) : ZPoint :=
  (q.1 * t.den, q.2 * t.den)

private def matchMap (t : Transform) (S Q : List ZPoint) : Bool :=
  decide (0 < t.den ∧ 0 < t.a^2 + t.b^2 ∧ S.length = Q.length) &&
    S.all (fun p => (Q.map (scaled t)).contains (numerator t p))

private theorem matchMap_check {t : Transform} {S Q : List ZPoint} (no : S.Nodup)
    (ok : matchMap t S Q = true) : t.check S Q = true := by
  unfold matchMap at ok
  obtain ⟨guard,maps⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hd,hp,len⟩ := of_decide_eq_true guard
  unfold Transform.check
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hd,hp,len,no⟩,maps⟩

private def half : Transform := ⟨1,0,0,0,false,2⟩

private theorem match_half {S Q : List ZPoint} (perm : S.Perm (Q.map twice)) :
    matchMap half S Q = true := by
  have len := perm.length_eq
  rw [List.length_map] at len
  unfold matchMap
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨by decide,by decide,len⟩,?_⟩
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hp)
  apply List.contains_iff_mem.mpr
  refine List.mem_map.mpr ⟨q,hq,?_⟩
  rw [← eq]
  simp [scaled,numerator,half,twice,mul_comm]

private def pureHalf (t : Transform) : Bool :=
  t.a == 1 && t.b == 0 && t.c == 0 && t.d == 0 && !t.mirror && t.den == 2

private def fastMap (t : Transform) (z : ZPoint) (P Q : List ZPoint) : Bool :=
  if pureHalf t then inserted z P Q else matchMap t (z :: P.map twice) Q

/-- 验证纯缩放分支时直接给出固定的相似变换，不必信任分支选择器。 -/
private theorem fastMap_sound {t : Transform} {z : ZPoint} {P Q : List ZPoint}
    (no : (P.map twice).Nodup) (fresh : z ∉ P.map twice)
    (ok : fastMap t z P Q = true) :
    ∃ e : SimMap, (plane (z :: P.map twice)).map e.emb = plane Q := by
  have distinct := List.nodup_cons.mpr ⟨fresh,no⟩
  unfold fastMap at ok
  split at ok
  · exact Transform.sound (matchMap_check distinct (match_half (inserted_perm ok)))
  · exact Transform.sound (matchMap_check distinct ok)

def fastTest (k : ℕ) (P : List ZPoint) (links : List (Edge k)) : Bool :=
  fits P && decide (P.length ≤ 15 ∧ (P.map twice).Nodup ∧ mass P ≤ layerLimit (14-k)) &&
    covers P (threshold (15-k)) (links.map Edge.point) &&
    links.all (fun l => fastMap l.tr l.point P l.dest.pts)

theorem fastStep {k : ℕ} {P : List ZPoint} {links : List (Edge k)}
    (ok : fastTest k P links = true) : Safe (k+1) P := by
  simp only [fastTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fit,len,no,cap⟩,covered⟩,maps⟩ := ok
  have bound := mass_upper fit len no
  rw [Safe]
  refine ⟨bound.trans cap,?_⟩
  intro z m fresh high
  have present := covers_sound fit len covered m fresh
    (high.trans (Nat.add_le_add_right bound _))
  obtain ⟨l,ml,rfl⟩ := List.mem_map.mp present
  exact ⟨_,l.dest.safe,fastMap_sound no fresh (List.all_eq_true.mp maps l ml)⟩

def fastAccept (k : ℕ) (P : List ZPoint) (links : List (Edge k))
    (ok : fastTest k P links = true) : Checked (k+1) := ⟨P,fastStep ok⟩

example : fastMap half (2,4) [(0,0),(2,3)] [(0,0),(1,2),(2,3)] = true := by decide +kernel
example : fastMap half (2,5) [(0,0),(2,3)] [(0,0),(1,2),(2,3)] = false := by decide +kernel
example : fastMap half (2,4) [(0,0),(2,3)] [(0,0),(1,2),(2,4)] = false := by decide +kernel
example : fastMap half (2,4) [(0,0),(2,3)] [(0,0),(1,2)] = false := by decide +kernel
example : fastMap ⟨1,0,1,0,false,2⟩ (2,4) [(0,0),(2,3)] [(0,0),(1,2),(2,3)] =
    false := by decide +kernel

#print axioms fastStep
end Triangles16.Cert.Grid
