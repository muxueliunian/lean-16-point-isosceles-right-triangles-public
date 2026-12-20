import Triangles16.Increments

/-!
在坐标 0 至 8 的整数网格内，用三个自然数乘积代替补点列表。
每个乘积遍历有序点对。交换两个端点恰好给出余下三种补法，两个端点
相同时则三次都落在放大后的旧点上。这里只证明完整的整数等式，
从中读取重数还要另行验证没有进位。
-/
namespace Triangles16.Cert.Grid
open Witness

def fits (P : List ZPoint) : Bool :=
  P.all (fun z => decide (0 ≤ z.1 ∧ z.1 ≤ 8 ∧ 0 ≤ z.2 ∧ z.2 ≤ 8))

def idx (z : ZPoint) : ℕ := (800 + z.1 + 49 * z.2).toNat

def full (P : List ZPoint) : List ZPoint :=
  places P ++ ((P.map twice) ++ (P.map twice) ++ (P.map twice))

/- 每一对指数相加得到一种补点的 idx。选取常数使每个指数都非负。 -/
private def l₁ (p : ZPoint) := (768 - 96 * p.1 + 100 * p.2).toNat
private def l₂ (p : ZPoint) := (32 + 98 * p.1 - 2 * p.2).toNat
private def r₁ (p : ZPoint) := (16 + 100 * p.1 + 96 * p.2).toNat
private def r₂ (p : ZPoint) := (784 - 98 * p.1 + 2 * p.2).toNat
private def c₁ (p : ZPoint) := (400 - 48 * p.1 + 50 * p.2).toNat
private def c₂ (p : ZPoint) := (400 + 50 * p.1 + 48 * p.2).toNat

private def term (f : ZPoint → ℕ) (z : ZPoint) := (2048 : ℕ) ^ f z
private def col (f : ZPoint → ℕ) (P : List ZPoint) := (P.map (term f)).sum

def hist (P : List ZPoint) : ℕ :=
  col l₁ P * col l₂ P + col r₁ P * col r₂ P + col c₁ P * col c₂ P

private def inside (z : ZPoint) := 0 ≤ z.1 ∧ z.1 ≤ 8 ∧ 0 ≤ z.2 ∧ z.2 ≤ 8

private theorem fits_cons {a : ZPoint} {P : List ZPoint} (ok : fits (a :: P) = true) :
    inside a ∧ fits P = true := by
  simpa only [fits, inside, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using ok

private def left (a b : ZPoint) := twice (a.1 - (b.2 - a.2), a.2 + (b.1 - a.1))
private def right (a b : ZPoint) := twice (a.1 + (b.2 - a.2), a.2 - (b.1 - a.1))
private def mid (a b : ZPoint) : ZPoint :=
  (a.1 + b.1 - (b.2 - a.2), a.2 + b.2 + (b.1 - a.1))

private theorem products {a b : ZPoint} (ha : inside a) (hb : inside b) :
    term idx (left a b) = term l₁ a * term l₂ b ∧
    term idx (right a b) = term r₁ a * term r₂ b ∧
    term idx (mid a b) = term c₁ a * term c₂ b := by
  unfold inside at ha hb
  simp only [term, ← pow_add, idx, left, right, mid, twice, l₁, l₂, r₁, r₂, c₁, c₂]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega

private theorem diagonal {a : ZPoint} (ha : inside a) :
    term l₁ a * term l₂ a + term r₁ a * term r₂ a + term c₁ a * term c₂ a =
      3 * term idx (twice a) := by
  obtain ⟨h₁,h₂,h₃⟩ := products ha ha
  have e : mid a a = twice a := by simp [mid, twice, two_mul]
  rw [← h₁, ← h₂, ← h₃, e]
  simp only [left, right, sub_self, sub_zero, add_zero]
  ring

private theorem pair_sum {a b : ZPoint} (ha : inside a) (hb : inside b) :
    col idx (six a b) =
      term l₁ a * term l₂ b + term l₁ b * term l₂ a +
      term r₁ a * term r₂ b + term r₁ b * term r₂ a +
      term c₁ a * term c₂ b + term c₁ b * term c₂ a := by
  obtain ⟨h₁,h₂,h₃⟩ := products ha hb
  obtain ⟨g₁,g₂,g₃⟩ := products hb ha
  change col idx [left a b, right a b, left b a, right b a, mid a b, mid b a] = _
  simp only [col, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h₁, h₂, h₃, g₁, g₂, g₃]
  ac_rfl

private theorem col_cons (f : ZPoint → ℕ) (a : ZPoint) (P : List ZPoint) :
    col f (a :: P) = term f a + col f P := by simp [col]

private theorem col_append (f : ZPoint → ℕ) (P Q : List ZPoint) :
    col f (P ++ Q) = col f P + col f Q := by simp [col]

private def incident (a : ZPoint) (P : List ZPoint) :=
  (P.map fun b => (a,b)).flatMap fun ab => six ab.1 ab.2

private theorem incident_sum {a : ZPoint} {P : List ZPoint} (ha : inside a)
    (ok : fits P = true) :
    col idx (incident a P) =
      term l₁ a * col l₂ P + col l₁ P * term l₂ a +
      term r₁ a * col r₂ P + col r₁ P * term r₂ a +
      term c₁ a * col c₂ P + col c₁ P * term c₂ a := by
  induction P with
  | nil => simp [incident, col]
  | cons b P ih =>
    obtain ⟨hb,ht⟩ := fits_cons ok
    change col idx (six a b ++ incident a P) = _
    rw [col_append, pair_sum ha hb, ih ht]
    simp only [col_cons]
    ring

private theorem hist_cons {a : ZPoint} {P : List ZPoint} (ha : inside a)
    (ok : fits P = true) :
    hist (a :: P) = hist P + col idx (incident a P) + 3 * term idx (twice a) := by
  rw [incident_sum ha ok, ← diagonal ha]
  simp only [hist, col_cons]
  ring

private theorem places_cons (a : ZPoint) (P : List ZPoint) :
    places (a :: P) = incident a P ++ places P := by
  rw [places, pairs, List.flatMap_append]
  rfl

/-- 对任意通过坐标检查的列表，连同重复项一起逐项计入。 -/
theorem hist_eq {P : List ZPoint} (ok : fits P = true) :
    hist P = ((full P).map (fun z => (2048 : ℕ) ^ idx z)).sum := by
  change hist P = col idx (full P)
  induction P with
  | nil => simp [hist, col, full, places, pairs]
  | cons a P ih =>
    obtain ⟨ha,ht⟩ := fits_cons ok
    rw [hist_cons ha ht, ih ht]
    simp only [full, places_cons, col_append, List.map_cons, col_cons]
    ring

#print axioms hist_eq
end Triangles16.Cert.Grid
