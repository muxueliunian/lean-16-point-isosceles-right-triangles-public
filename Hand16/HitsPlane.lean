import Hand16.HitsSupport
import Hand16.Shapes
import Hand16.Grid
import Mathlib.Tactic.Abel

/-! Work with the numerators of the two possible positions. -/
namespace Triangles16.Hand.HitPlane
open Finset Grid
noncomputable section

def numerator (U V : Cloud) : Cloud := (candidates U V).image fun z => z + turn z

theorem numerator_le (U V : Cloud) : (numerator U V).card ≤ (candidates U V).card :=
  card_image_le

theorem left {U V : Cloud} {x y : Point} (hx : x ∈ U) (hy : y ∈ V) :
    x + turn y ∈ numerator U V := by
  refine mem_image.mpr ⟨center x y,mem_union_left _ (mem_image.mpr
    ⟨(x,y),mk_mem_product hx hy,rfl⟩),?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,center,turn] <;> ring

theorem right {U V : Cloud} {x y : Point} (hx : x ∈ U) (hy : y ∈ V) :
    y + turn x ∈ numerator U V := by
  refine mem_image.mpr ⟨center y x,mem_union_right _ (mem_image.mpr
    ⟨(y,x),mk_mem_product hy hx,rfl⟩),?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,center,turn] <;> ring

theorem no_period {A : Cloud} (ne : A.Nonempty) {w : Point}
    (shift : ∀ x ∈ A, x + w ∈ A) : w = 0 := by
  by_contra h
  obtain ⟨x,hx,large⟩ := exists_max_image A (proj w) ne
  exact (grow h x).not_ge (large _ (shift x hx))

theorem unique_midpoint {A : Cloud} (ne : A.Nonempty) {p q : Point}
    (f : ∀ x ∈ A, p - x ∈ A) (g : ∀ x ∈ A, q - x ∈ A) : p = q := by
  apply sub_eq_zero.mp
  apply no_period ne
  intro x hx
  rw [show x+(p-q) = p-(q-x) by abel]
  exact f _ (g x hx)

theorem turn_inj : Function.Injective turn := by
  intro x y h
  have := congrArg turn h
  simpa only [turn_twice,neg_inj] using this

theorem turn_plus (x y : Point) : turn (x+y) = turn x + turn y := by
  apply Prod.ext <;> simp [turn,add_comm]

theorem turn_minus (x y : Point) : turn (x-y) = turn x - turn y := by
  apply Prod.ext <;> simp [turn,sub_eq_add_neg,add_comm]

end
end Triangles16.Hand.HitPlane
