import Triangles16.Rotation
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Projection bounds on the number of points lost by translations.
The underlying set is finite, with arbitrary real coordinates. -/
namespace Triangles16.Hand
open Finset
noncomputable section

def deficit (E : Finset Point) (w : Point) : ℕ :=
  (E.filter fun x => x + w ∉ E).card

def D (E : Finset Point) (w : Point) : ℕ :=
  deficit E w + deficit E (-w.2,w.1)

namespace Grid

def turn (w : Point) : Point := (-w.2,w.1)

theorem turn_twice (w : Point) : turn (turn w) = -w := by
  ext <;> simp [turn]

theorem turn_ne {w : Point} (h : w ≠ 0) : turn w ≠ 0 := by
  intro e
  have := congrArg turn e
  rw [turn_twice,show turn 0 = 0 by ext <;> simp [turn],neg_eq_zero] at this
  exact h this

def proj (w x : Point) : ℝ := x.1*w.1 + x.2*w.2

theorem positive {w : Point} (hw : w ≠ 0) : 0 < proj w w := by
  by_contra! h
  have x := sq_nonneg w.1
  have y := sq_nonneg w.2
  unfold proj at h
  have fx : w.1^2 = 0 := by nlinarith
  have fy : w.2^2 = 0 := by nlinarith
  exact hw (Prod.ext (sq_eq_zero_iff.mp fx) (sq_eq_zero_iff.mp fy))

theorem grow {w : Point} (h : w ≠ 0) (x : Point) : proj w x < proj w (x+w) := by
  have hp := positive h
  simp only [proj, Prod.fst_add, Prod.snd_add] at *
  linarith

theorem horiz (w x : Point) : proj (turn w) (x+w) = proj (turn w) x := by
  simp [proj,turn]
  ring

theorem vert (w x : Point) : proj w (x+turn w) = proj w x := by
  simp [proj,turn]
  ring

theorem separate {w : Point} (hw : w ≠ 0) {x y : Point}
    (hx : proj w x = proj w y) (hy : proj (turn w) x = proj (turn w) y) : x = y := by
  have pos := (positive hw).ne'
  simp only [proj,turn] at hx hy pos
  apply Prod.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (show
      (x.1-y.1)*(w.1*w.1+w.2*w.2) = 0 by
        linarith only [congrArg (fun t => t*w.1) hx,congrArg (fun t => t*w.2) hy])).resolve_right pos)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (show
      (x.2-y.2)*(w.1*w.1+w.2*w.2) = 0 by
        linarith only [congrArg (fun t => t*w.2) hx,congrArg (fun t => t*w.1) hy])).resolve_right pos)

theorem line_product (E : Finset Point) {w : Point} (hw : w ≠ 0) :
    E.card ≤ (E.image (proj w)).card * (E.image (proj (turn w))).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (proj w x,proj (turn w) x))
  · exact fun _ h => mk_mem_product (mem_image_of_mem _ h) (mem_image_of_mem _ h)
  · exact fun _ _ _ _ eq => separate hw (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem last_point {E : Finset Point} (hne : E.Nonempty) {w : Point} (hw : w ≠ 0) :
    1 ≤ deficit E w := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image E (proj w) hne
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fun h => (grow hw x).not_ge (hmax _ h)⟩⟩

theorem slice_sum (E : Finset Point) {w : Point} {f : Point → ℝ}
    (inv : ∀ x, f (x+w) = f x) :
    deficit E w = ∑ a ∈ E.image f, deficit (E.filter fun x => f x = a) w := by
  have map : (↑(E.filter fun x => x+w ∉ E) : Set Point).MapsTo f (E.image f) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  unfold deficit
  rw [card_eq_sum_card_fiberwise map]
  refine sum_congr rfl fun a _ => congrArg Finset.card ?_
  ext x
  simp only [mem_filter,inv]
  tauto

set_option maxHeartbeats 700000 in
theorem projected (E : Finset Point) {w : Point} (hw : w ≠ 0) {f : Point → ℝ}
    (inv : ∀ x, f (x+w) = f x) : (E.image f).card ≤ deficit E w := by
  have pos (a : ℝ) (ha : a ∈ E.image f) :
      1 ≤ deficit (E.filter fun x => f x = a) w := by
    obtain ⟨x,hx,e⟩ := mem_image.mp ha
    exact last_point (E := E.filter fun x => f x = a) ⟨x,mem_filter.mpr ⟨hx,e⟩⟩ hw
  have h := sum_le_sum pos
  rw [slice_sum E inv]
  simpa only [sum_const, smul_eq_mul, mul_one] using h

end Grid
open Grid

/-- Each occupied row and each occupied column costs at least one. -/
theorem line_bound (E : Finset Point) {w : Point} (hw : w ≠ 0) :
    4 * E.card ≤ (D E w)^2 := by
  have bound := (line_product E hw).trans
    (Nat.mul_le_mul (projected E (turn_ne hw) (vert w)) (projected E hw (horiz w)))
  change 4 * E.card ≤ (deficit E w + deficit E (turn w)) ^ 2
  have am (a b m : ℕ) (h : m ≤ b*a) : 4*m ≤ (a+b)^2 := by
    zify at *
    nlinarith [sq_nonneg (a-b : ℤ)]
  exact am _ _ _ bound

#print axioms line_bound
end
end Triangles16.Hand
