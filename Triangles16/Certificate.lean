import Triangles16.Bag
import Triangles16.IntegerMap
import Triangles16.Increments

/-!
代表表中存放点集、分数上界和通过门槛的补点去向。补点及其重数由检查器重建，
不能只验证已给出的转移。对从三角形开始的路径，逐步传递分数上界。
-/
namespace Triangles16.Cert
open Finset Witness

structure Link where
  z : ZPoint
  idx : ℕ
  trans : Transform

structure Row where
  pts : List ZPoint
  score : ℕ
  links : List Link

def Link.accept (C : List Row) (P : List ZPoint) (z : ZPoint) (score : ℕ) (l : Link) : Bool :=
  (l.z == z) && match C[l.idx]? with
    | none => false
    | some target => score == target.score && l.trans.check (z :: P) target.pts

def Row.test (cut : ℕ → ℕ) (C : List Row) (r : Row) (z : ZPoint) (n : ℕ) : Bool :=
  let old := r.pts.map twice
  decide (r.score + n < cut (r.pts.length + 1)) ||
    old.contains z || r.links.any (Link.accept C old z (r.score + n))

def Row.ok (cut : ℕ → ℕ) (C : List Row) (r : Row) : Bool :=
  decide (r.pts.Nodup ∧ r.score ≤ layerLimit r.pts.length) &&
    (decide (16 ≤ r.pts.length) || (Bag.build (places r.pts)).all (r.test cut C))

def valid (cut : ℕ → ℕ) (C : List Row) : Bool := C.all (Row.ok cut C)

end Triangles16.Cert
