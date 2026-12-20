import Triangles16.Witness

/-! 累积补点次数。每个节点保留完整坐标和次数，不需要假定输入已排序。 -/
namespace Triangles16.Cert
open Witness

inductive Bag where
  | nil
  | node (p : ZPoint) (n : ℕ) (left right : Bag)

namespace Bag

def before (x y : ZPoint) : Bool :=
  x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

def add (z : ZPoint) : Bag → Bag
  | nil => node z 1 nil nil
  | node p n l r =>
    if z == p then node p (n+1) l r
    else if before z p then node p n (add z l) r else node p n l (add z r)

def get (z : ZPoint) : Bag → ℕ
  | nil => 0
  | node p n l r =>
    if z == p then n else if before z p then get z l else get z r

def all (f : ZPoint → ℕ → Bool) : Bag → Bool
  | nil => true
  | node p n l r => f p n && all f l && all f r

def build : List ZPoint → Bag
  | [] => nil
  | z :: zs => add z (build zs)

theorem get_add (z v : ZPoint) (t : Bag) :
    (t.add v).get z = t.get z + if v == z then 1 else 0 := by
  induction t with
  | nil =>
    by_cases e : z = v
    · subst z; simp [add, get]
    · simp [add, get, e, Ne.symm e]
  | node p n l r il ir =>
    by_cases hv : v = p
    · subst v
      by_cases hz : z = p
      · subst z; simp [add, get]
      · simp [add, get, hz, Ne.symm hz]
    by_cases hz : z = p
    · subst z
      cases h : before v p <;> simp [add, get, hv, h]
    by_cases e : v = z
    · subst v
      cases h : before z p <;> simp [add, get, hz, h, il, ir]
    cases hv' : before v p <;> cases hz' : before z p <;>
      simp [add, get, hz, hv, e, hv', hz', il, ir]

theorem get_build (z : ZPoint) (xs : List ZPoint) : (build xs).get z = xs.count z := by
  induction xs with
  | nil => rfl
  | cons v xs ih => rw [build, get_add, ih, List.count_cons]

theorem checked {f : ZPoint → ℕ → Bool} {t : Bag} (h : t.all f = true)
    (z : ZPoint) (pos : 0 < t.get z) : f z (t.get z) = true := by
  induction t with
  | nil => simp [get] at pos
  | node p n l r il ir =>
    simp only [all, Bool.and_eq_true] at h
    rw [get] at pos ⊢
    split
    · rename_i he
      exact (eq_of_beq he).symm ▸ h.1.1
    · split <;> simp_all only [Bool.false_eq_true, ↓reduceIte]

theorem checked_build {f : ZPoint → ℕ → Bool} {xs : List ZPoint}
    (h : (build xs).all f = true) {z : ZPoint} (hz : z ∈ xs) : f z (xs.count z) = true := by
  rw [← get_build]
  exact checked h z (by rw [get_build]; exact List.count_pos_iff.mpr hz)

end Bag
end Triangles16.Cert
