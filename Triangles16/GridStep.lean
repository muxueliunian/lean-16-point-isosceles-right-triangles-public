import Triangles16.GridCount
import Triangles16.Safe

/-! 后继附带已验收的证明。父行仅需重算重数、检查落点和相似映射。 -/
namespace Triangles16.Cert.Grid
open Witness

structure Checked (k : ℕ) where
  pts : List ZPoint
  safe : Safe k pts

/-- 索引只用于给出目标。越界时回退到第一行，仍须验证实际映射。 -/
def leaf (i : ℕ) : Checked 0 where
  pts := (lastRows[i]?.getD last0).1
  safe := by
    rw [Safe]
    apply List.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    cases eq : lastRows[i]? with
    | none => exact List.mem_cons_self
    | some r =>
      obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp eq
      exact e ▸ List.getElem_mem h

structure Edge (k : ℕ) where
  point : ZPoint
  dest : Checked k
  tr : Transform

def test (k : ℕ) (P : List ZPoint) (links : List (Edge k)) : Bool :=
  fits P && decide (P.length ≤ 15 ∧ (P.map twice).Nodup ∧ mass P ≤ layerLimit (14-k)) &&
    covers P (threshold (15-k)) (links.map Edge.point) &&
    links.all (fun l => l.tr.check (l.point :: P.map twice) l.dest.pts)

theorem step {k : ℕ} {P : List ZPoint} {links : List (Edge k)}
    (ok : test k P links = true) : Safe (k+1) P := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fit,len,no,cap⟩,covered⟩,maps⟩ := ok
  have bound := mass_upper fit len no
  rw [Safe]
  refine ⟨bound.trans cap,?_⟩
  intro z m fresh high
  have present := covers_sound fit len covered m fresh
    (high.trans (Nat.add_le_add_right bound _))
  obtain ⟨l,ml,rfl⟩ := List.mem_map.mp present
  exact ⟨_,l.dest.safe,Transform.sound (List.all_eq_true.mp maps l ml)⟩

/-- 模型或外部程序提交的有限数据在这里转换为可复用的已证构型。 -/
def accept (k : ℕ) (P : List ZPoint) (links : List (Edge k))
    (ok : test k P links = true) : Checked (k+1) := ⟨P,step ok⟩

def table {k : ℕ} (rows : List (Checked k)) : Shapes := rows.map Checked.pts

theorem table_safe {k : ℕ} {rows : List (Checked k)} {P : List ZPoint}
    (m : P ∈ table rows) : Safe k P := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
  exact r.safe

#print axioms step
#print axioms leaf
#print axioms table_safe
end Triangles16.Cert.Grid
