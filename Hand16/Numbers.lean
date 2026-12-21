import Triangles16.Statement

/-! Numerical recurrences from §§4 and 7 of the parity proof.
Each row is a proposed upper bound, not an assertion of attainment. -/
namespace Triangles16.Hand

def cap (n k : ℕ) : ℕ :=
  match n with
  | 1 => 0
  | 2 => [0,1].getD k 2
  | 3 => [1,3,4].getD k 5
  | 4 => [4,8,9,10,11].getD k 12
  | 5 => [8,10,12,14,16,16,17].getD k 18
  | 6 => [11,15,18,22,23,25,26,27].getD k 28
  | 7 => [15,21,25,29,31,33,35,36,37].getD k 38
  | 8 => [21,26,32,37,40,42,44,46].getD k 48
  | 9 => [28,36,41,47,52,54,56].getD k 58
  | 10 => [36,43,50,57,63,65].getD k 68
  | 11 => [43,52,59,67,76].getD k 78
  | 12 => [52,64,71,80].getD k 86
  | 13 => [64,74,82].getD k 92
  | 14 => [75,86].getD k 94
  | 15 => [88].getD k 97
  | _ => 0

def loss (v : ℕ) : ℕ := [0,2,3,4,4,5,5,6,6,6,7,7,7,8,8,8,8].getD v 0

def basic (u v k : ℕ) := min (2*u*v) (min (2*k*u) (u*v+k^2/4))

def cost (u v k : ℕ) : ℕ :=
  let b := basic u v k
  let c := if 2 ≤ k then min b (k*(u+v)-(k*loss v + 1)/2) else b
  if u+v = 12 ∧ k = 4 then min c 34 else c

def stepCap (u v k : ℕ) : ℕ := cap u v + cap v u + cost u v k

theorem loss_ok {v : ℕ} (h : v ≤ 16) : loss v = 0 ∨ (loss v-1)^2 < 4*v := by
  have t : ∀ i : Fin 17, loss i.val = 0 ∨ (loss i.val-1)^2 < 4*i.val := by decide +kernel
  exact t ⟨v,by omega⟩

set_option maxHeartbeats 5000000 in
theorem numeric {u v k : ℕ} (lo : 10 ≤ u+v) (hi : u+v ≤ 15) (pos : 1 ≤ u)
    (ord : u ≤ v) (sz : u+v+k ≤ 16) : stepCap u v k ≤ cap (u+v) k := by
  have t : ∀ i : Fin 8, ∀ j : Fin 15, ∀ l : Fin 7,
      10 ≤ i.val+j.val → i.val+j.val ≤ 15 → 1 ≤ i.val → i.val ≤ j.val →
      i.val+j.val+l.val ≤ 16 → stepCap i.val j.val l.val ≤ cap (i.val+j.val) l.val := by
    decide +kernel
  exact t ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨k,by omega⟩ lo hi pos ord sz

theorem last_split {u v : ℕ} (n : u+v = 16) (pos : 1 ≤ u)
    (ord : u ≤ v) (high : 97 ≤ cap u v + cap v u) :
    (u = 1 ∧ v = 15) ∨ (u = 3 ∧ v = 13) ∨ (u = 4 ∧ v = 12) := by
  have t : ∀ i : Fin 9, 1 ≤ i.val → 97 ≤ cap i.val (16-i.val) + cap (16-i.val) i.val →
      i.val = 1 ∨ i.val = 3 ∨ i.val = 4 := by decide +kernel
  rw [show v = 16-u by omega] at high
  have r : u = 1 ∨ u = 3 ∨ u = 4 := t ⟨u,by omega⟩ pos high
  omega

theorem twelve_split {u v : ℕ} (n : u+v = 12) (pos : 1 ≤ u)
    (ord : u ≤ v) (high : 85 ≤ stepCap u v 4) :
    (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 6) := by
  have t : ∀ i : Fin 7, 1 ≤ i.val → 85 ≤ stepCap i.val (12-i.val) 4 →
      i.val = 5 ∨ i.val = 6 := by decide +kernel
  rw [show v = 12-u by omega] at high
  have r : u = 5 ∨ u = 6 := t ⟨u,by omega⟩ pos high
  omega

theorem thirteen_split {u v : ℕ} (n : u+v = 13) (pos : 1 ≤ u)
    (ord : u ≤ v) (high : 92 ≤ stepCap u v 3) : u = 6 ∧ v = 7 := by
  have t : ∀ i : Fin 7, 1 ≤ i.val → 92 ≤ stepCap i.val (13-i.val) 3 →
      i.val = 6 := by decide +kernel
  rw [show v = 13-u by omega] at high
  have r : u = 6 := t ⟨u,by omega⟩ pos high
  omega

theorem fifteen_split {u v : ℕ} (n : u+v = 15) (pos : 1 ≤ u)
    (ord : u ≤ v) (high : 97 ≤ stepCap u v 1) : u = 7 ∧ v = 8 := by
  have t : ∀ i : Fin 8, 1 ≤ i.val → 97 ≤ stepCap i.val (15-i.val) 1 →
      i.val = 7 := by decide +kernel
  rw [show v = 15-u by omega] at high
  have r : u = 7 := t ⟨u,by omega⟩ pos high
  omega

#print axioms numeric
#print axioms last_split
end Triangles16.Hand
