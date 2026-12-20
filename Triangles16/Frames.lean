import Triangles16.Catalogue

/-! 两次补点后新的坐标约束如何消去旋转和缩放。所有运算在原题的实平面上进行。 -/
namespace Triangles16.Frame
open Finset

noncomputable section

def step (S : Finset Point) : Finset Point :=
  S ∪ S.biUnion (fun a => S.biUnion (fun b => sixThirds a b))

def reach (S : Finset Point) : ℕ → Finset Point
  | 0 => S
  | n+1 => step (reach S n)

variable {a b t u v z : Point} {S : Finset Point} {n : ℕ}

theorem keep (h : z ∈ S) : z ∈ step S := mem_union_left _ h

theorem add (hu : u ∈ S) (hv : v ∈ S) (h : z ∈ sixThirds u v) : z ∈ step S :=
  mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨v,hv,h⟩⟩)

theorem bigger (S : Finset Point) : Monotone (reach S) :=
  monotone_nat_of_le_succ fun _ _ h => keep h

theorem carry (e : SimMap) {A B : Finset Point} (sub : A.map e.emb ⊆ B) :
    (step A).map e.emb ⊆ step B := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  rcases mem_union.mp hx with h | h
  · exact keep (sub (mem_map_of_mem _ h))
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp h
  by_cases ne : p = q
  · subst q
    have xp : x = p := by
      have ep : quarter p p = p := by simp [quarter]
      have eq : clockwise p p = p := by simp [clockwise]
      have ec : rotationCenter p p = p := by
        apply Prod.ext <;> simp [rotationCenter]
      simpa [sixThirds,ep,eq,ec] using h
    subst x
    exact keep (sub (mem_map_of_mem _ hp))
  exact add (sub (mem_map_of_mem _ hp)) (sub (mem_map_of_mem _ hq)) (e.complete_pair ne h)

theorem carry_reach (e : SimMap) (S : Finset Point) (n : ℕ) :
    (reach S n).map e.emb ⊆ reach (S.map e.emb) n := by
  induction n with
  | zero => exact Subset.refl _
  | succ _ ih => exact carry e ih

/-- 把 (0,0) 与 (1,0) 分别送到 a 和 u。 -/
def place (a u z : Point) : Point :=
  (a.1 + z.1 * (u.1 - a.1) - z.2 * (u.2 - a.2),
   a.2 + z.1 * (u.2 - a.2) + z.2 * (u.1 - a.1))

def unitPair : Finset Point := {(0,0),(1,0)}

private theorem commute (a u p q : Point) :
    sixThirds (place a u p) (place a u q) = (sixThirds p q).image (place a u) := by
  have l (x y : Point) : quarter (place a u x) (place a u y) = place a u (quarter x y) := by
    apply Prod.ext <;> simp only [quarter,place] <;> ring
  have r (x y : Point) : clockwise (place a u x) (place a u y) = place a u (clockwise x y) := by
    apply Prod.ext <;> simp only [clockwise,place] <;> ring
  have c (x y : Point) : rotationCenter (place a u x) (place a u y) =
      place a u (rotationCenter x y) := by
    apply Prod.ext <;> simp only [rotationCenter,place] <;> ring
  simp only [sixThirds, image_insert, image_singleton, l, r, c]

theorem local_coordinates (a u : Point) (n : ℕ) :
    reach {a,u} n ⊆ (reach unitPair n).image (place a u) := by
  induction n with
  | zero =>
    have e0 : place a u (0,0) = a := by simp [place]
    have e1 : place a u (1,0) = u := by simp [place]
    simp [reach,unitPair,e0,e1]
  | succ n ih =>
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨p,hp,e⟩ := mem_image.mp (ih h)
      exact mem_image.mpr ⟨p,keep hp,e⟩
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp h
    obtain ⟨p',hp',rfl⟩ := mem_image.mp (ih hp)
    obtain ⟨q',hq',rfl⟩ := mem_image.mp (ih hq)
    rw [commute] at h
    obtain ⟨z,hz,e⟩ := mem_image.mp h
    exact mem_image.mpr ⟨z,add hp' hq' hz,e⟩

/-- 已知第二个对应点 b，可从其相对坐标 z 反解 u。 -/
def solve (a b z : Point) : Point :=
  (a.1 + ((b.1-a.1)*z.1 + (b.2-a.2)*z.2) / (z.1^2+z.2^2),
   a.2 + ((b.2-a.2)*z.1 - (b.1-a.1)*z.2) / (z.1^2+z.2^2))

private theorem recover (h : place a u z = b) (ne : a ≠ b) : solve a b z = u := by
  subst b
  have nz : z.1^2 + z.2^2 ≠ 0 := by
    intro e
    have h1 : z.1^2 = 0 := by linarith [sq_nonneg z.1, sq_nonneg z.2]
    have h2 : z.2^2 = 0 := by linarith [sq_nonneg z.1, sq_nonneg z.2]
    exact ne (by simp [place,sq_eq_zero_iff.mp h1,sq_eq_zero_iff.mp h2])
  apply Prod.ext <;> simp only [solve,place] <;>
    rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff nz] <;> ring

def pins (a b : Point) (n : ℕ) : Finset Point := (reach unitPair n).image (solve a b)

theorem pin (ne : a ≠ b) (h : b ∈ reach {a,u} n) : u ∈ pins a b n := by
  obtain ⟨z,hz,eq⟩ := mem_image.mp (local_coordinates a u n h)
  exact mem_image.mpr ⟨z,hz,recover eq ne⟩

#print axioms pin
end
end Triangles16.Frame
