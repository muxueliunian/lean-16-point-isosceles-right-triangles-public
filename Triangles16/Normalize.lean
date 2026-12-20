import Triangles16.Certificate

/-!
以直径为水平轴，保留有序的整数坐标和变换。仅在变换检查通过时替换原行，
否则保留原行。因此选择哪条直径、怎样排序都不会让代表表漏掉一个相似类。
-/
namespace Triangles16.Cert
open Finset Witness

namespace Normal

abbrev Candidate := List ZPoint × Transform

/-- 显式递归预算让小样例也能被内核直接归约。耗尽时保留两边全部数据。 -/
def merge {α : Type} (lt : α → α → Bool) :
    ℕ → List α → List α → List α → List α
  | 0, xs, ys, acc => acc.reverse ++ (xs ++ ys)
  | _+1, [], ys, acc => acc.reverse ++ ys
  | _+1, xs, [], acc => acc.reverse ++ xs
  | n+1, x::xs, y::ys, acc =>
    if lt y x then merge lt n (x::xs) ys (y::acc)
    else merge lt n xs (y::ys) (x::acc)

theorem mem_merge {α : Type} (lt : α → α → Bool) (n : ℕ) (a : α)
    (xs ys acc : List α) :
    a ∈ merge lt n xs ys acc ↔ a ∈ acc ∨ a ∈ xs ∨ a ∈ ys := by
  induction n generalizing xs ys acc with
  | zero => simp [merge]
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        rw [merge]
        split <;> simp only [ih,List.mem_cons,or_assoc,or_left_comm]

def sort {α : Type} (lt : α → α → Bool) : ℕ → List α → List α
  | 0, xs => xs
  | n+1, xs =>
    let len := xs.length
    if len ≤ 1 then xs else
      merge lt len (sort lt n (xs.take (len/2))) (sort lt n (xs.drop (len/2))) []

theorem mem_sort {α : Type} (lt : α → α → Bool) (n : ℕ) (a : α) (xs : List α) :
    a ∈ sort lt n xs ↔ a ∈ xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    unfold sort
    dsimp only
    split
    · rfl
    · rw [mem_merge,ih,ih]
      simp only [List.not_mem_nil,false_or,← List.mem_append,List.take_append_drop]

/-- 将 a 平移至原点，把 b 送到正横轴。顺便考虑横轴反射。 -/
def project (P : List ZPoint) (a b : ZPoint) (mirror : Bool) : Candidate :=
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  let sign : ℤ := if mirror then -1 else 1
  let q := P.map fun z =>
    let u := z.1 - a.1
    let v := z.2 - a.2
    (u * dx + v * dy, sign * (v * dx - u * dy))
  let den := q.foldl (fun g z => Nat.gcd (Nat.gcd g z.1.natAbs) z.2.natAbs) 0
  let coords := q.map fun z => (z.1 / (den : ℤ), z.2 / (den : ℤ))
  (sort Bag.before coords.length coords,
    ⟨dx, -sign*dy, -a.1*dx - a.2*dy, sign*(a.1*dy-a.2*dx), mirror, den⟩)

def keep (best : Option Candidate) (new : Candidate) : Option Candidate :=
  match best with
  | none => some new
  | some old => if new.1.lex old.1 Bag.before then some new else best

def select (P : List ZPoint) : Option Candidate :=
  let edges := pairs P
  let diameter := edges.foldl (fun k e => max k (d e.1 e.2)) 0
  edges.foldl (fun best e =>
    if d e.1 e.2 == diameter then
      let best := keep best (project P e.1 e.2 false)
      let best := keep best (project P e.1 e.2 true)
      let best := keep best (project P e.2 e.1 false)
      keep best (project P e.2 e.1 true)
    else best) none

/-- 在倒序累加器中，连续的重复代表仅保留一个。 -/
def push (acc : List (List ZPoint)) (x : List ZPoint) : List (List ZPoint) :=
  match acc with
  | [] => [x]
  | y :: _ => if x == y then acc else x :: acc

private theorem push_mem (P x : List ZPoint) (acc : List (List ZPoint)) :
    P ∈ push acc x ↔ P = x ∨ P ∈ acc := by
  cases acc with
  | nil => simp [push]
  | cons y ys =>
    by_cases h : x = y
    · subst x; simp [push]
    · simp [push,h]

theorem merge_mem (P : List ZPoint) (C acc : List (List ZPoint)) :
    P ∈ C.foldl push acc ↔ P ∈ C ∨ P ∈ acc := by
  induction C generalizing acc with
  | nil => simp
  | cons x C ih =>
    rw [List.foldl_cons,ih,push_mem,List.mem_cons]
    simp only [or_assoc,or_left_comm]

end Normal

def normalize (P : List ZPoint) : List ZPoint :=
  match Normal.select P with
  | none => P
  | some (Q,s) => if s.check P Q then Q else P

theorem normalize_sound (P : List ZPoint) :
    ∃ e : SimMap, (plane P).map e.emb = plane (normalize P) := by
  have self : ∃ e : SimMap, (plane P).map e.emb = plane P := by
    let e : SimMap := ⟨Function.Embedding.refl _,1,by norm_num,fun a b => by simp⟩
    exact ⟨e,map_refl⟩
  unfold normalize
  split
  · exact self
  · split
    next h => exact Transform.sound h
    next => exact self

/-- 按完整的坐标序列归并排序，再线性去除相邻重复项。 -/
def compact (C : List (List ZPoint)) : List (List ZPoint) :=
  let sorted := Normal.sort (fun x y => x.lex y Bag.before) C.length (C.map normalize)
  (sorted.foldl Normal.push []).reverse

theorem mem_compact {C : List (List ZPoint)} {Q : List ZPoint} :
    Q ∈ compact C ↔ ∃ P ∈ C, normalize P = Q := by
  simp only [compact,List.mem_reverse,Normal.merge_mem,Normal.mem_sort,
    List.not_mem_nil,or_false,List.mem_map]

theorem compact_sound {C : List (List ZPoint)} {P : List ZPoint} (hp : P ∈ C) :
    ∃ Q ∈ compact C, ∃ e : SimMap, (plane P).map e.emb = plane Q :=
  ⟨normalize P,mem_compact.mpr ⟨P,hp,rfl⟩,normalize_sound P⟩

section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

-- 旋转、反射、缩放和平移后仍能合并到同一行。
example : compact [[(0,0),(1,0),(0,1)],[(3,4),(5,6),(1,6)]] =
    [[(0,0),(1,-1),(2,0)]] := by decide +kernel

-- 含重合坐标时变换检查拒绝原列表，保留输入。
example : normalize [(3,7),(3,7),(5,4)] = [(3,7),(3,7),(5,4)] := by decide +kernel

end

#print axioms normalize_sound
#print axioms compact_sound

end Triangles16.Cert
