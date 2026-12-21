import Hand16.GridStep
import Hand16.HitsBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Equations (4) and (5). Undoing the two rotations gives perpendicular
translation steps. Each step costs as many hits as its translation deficit. -/
namespace Triangles16.Hand
open Finset
noncomputable section

def backTurn (a x : Point) : Point := (a.1 + (x.2-a.2), a.2 - (x.1-a.1))

@[simp] theorem backTurn_quarter (a x : Point) : backTurn a (quarter a x) = x := by
  apply Prod.ext <;> simp only [quarter,backTurn] <;> ring

@[simp] theorem quarter_backTurn (a x : Point) : quarter a (backTurn a x) = x := by
  apply Prod.ext <;> simp only [quarter,backTurn] <;> ring

theorem center_eq_iff_back {x y a : Point} : center x y = a ↔ backTurn a y = x := by
  rw [center_eq_iff]
  constructor
  · intro h
    rw [← h,backTurn_quarter]
  · intro h
    rw [← h,quarter_backTurn]

/-- The two orientations are counted separately on the same pair of sets. -/
theorem weight_overlap (U V : Finset Point) (a : Point) :
    weight U V a = (U ∩ V.image (quarter a)).card + (U ∩ V.image (backTurn a)).card := by
  rw [weight,Nat.add_comm]
  congr 1
  · refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨m,c⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨(mem_product.mp m).2,
        mem_image.mpr ⟨p.1,(mem_product.mp m).1,center_eq_iff.mp c⟩⟩
    · intro p hp q hq e
      apply Prod.ext _ e
      rw [← center_eq_iff_back.mp (mem_filter.mp hp).2,
          ← center_eq_iff_back.mp (mem_filter.mp hq).2,e]
    · intro x hx
      obtain ⟨u,v⟩ := mem_inter.mp hx
      obtain ⟨y,hy,e⟩ := mem_image.mp v
      exact ⟨(y,x),mem_filter.mpr ⟨mk_mem_product hy u,center_eq_iff.mpr e⟩,rfl⟩
  · refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨m,c⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨(mem_product.mp m).1,
        mem_image.mpr ⟨p.2,(mem_product.mp m).2,center_eq_iff_back.mp c⟩⟩
    · intro p hp q hq e
      apply Prod.ext e
      rw [← center_eq_iff.mp (mem_filter.mp hp).2,
          ← center_eq_iff.mp (mem_filter.mp hq).2,e]
    · intro x hx
      obtain ⟨u,v⟩ := mem_inter.mp hx
      obtain ⟨y,hy,e⟩ := mem_image.mp v
      exact ⟨(x,y),mem_filter.mpr ⟨mk_mem_product u hy,center_eq_iff_back.mpr e⟩,rfl⟩

private theorem two_overlaps (U V : Finset Point) (f g r : Point → Point) (w : Point)
    (inv : ∀ q, r (g q) = q) (shift : ∀ p q, f p = g q → q + w = p) :
    (U ∩ V.image f).card + (U ∩ V.image g).card + deficit V w ≤ U.card + V.card := by
  let A := U ∩ V.image f
  let B := U ∩ V.image g
  have union : (A ∪ B).card ≤ U.card :=
    card_le_card (union_subset (inter_subset_left) (inter_subset_left))
  have sub : A ∩ B ⊆ V.image g := fun _ h => (mem_inter.mp (mem_inter.mp h).2).2
  have ret (x) (hx : x ∈ A ∩ B) : g (r x) = x := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp (sub hx)
    rw [inv]
  have both : (A ∩ B).card ≤ (V.filter fun q => q+w ∈ V).card := by
    refine card_le_card_of_injOn r ?_ ?_
    · intro x hx
      obtain ⟨p,hp,he⟩ := mem_image.mp (mem_inter.mp (mem_inter.mp hx).1).2
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (sub hx)
      rw [inv]
      exact mem_filter.mpr ⟨hq,by rw [shift p q he]; exact hp⟩
    · intro x hx y hy e
      exact (ret x hx).symm.trans ((congrArg g e).trans (ret y hy))
  have cost : (V.filter fun q => q+w ∈ V).card + deficit V w = V.card :=
    card_filter_add_card_filter_not (fun q => q+w ∈ V)
  rw [← card_union_add_card_inter A B,Nat.add_assoc]
  exact Nat.add_le_add union ((Nat.add_le_add_right both _).trans_eq cost)

/-- Compare the clockwise and counterclockwise images at the same two centres. -/
theorem pair_deficit (U V : Finset Point) {a b : Point} (_ne : a ≠ b) :
    D V (step a b) ≤ (U.card + V.card - weight U V a) + (U.card + V.card - weight U V b) := by
  have plus := two_overlaps U V (quarter a) (quarter b) (backTurn b)
    (Grid.turn (step a b)) (backTurn_quarter b) (by
      intro p q e
      have x := congrArg Prod.fst e
      have y := congrArg Prod.snd e
      simp only [quarter] at x y
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Grid.turn,step] <;>
        linarith only [x,y])
  have minus := two_overlaps U V (backTurn a) (backTurn b) (quarter b)
    (step a b) (quarter_backTurn b) (by
      intro p q e
      have x := congrArg Prod.fst e
      have y := congrArg Prod.snd e
      simp only [backTurn] at x y
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,step] <;>
        linarith only [x,y])
  change deficit V (step a b) + deficit V (Grid.turn (step a b)) ≤ _
  rw [weight_overlap,weight_overlap]
  omega

theorem deficit_total (U V C : Finset Point) (le : U.card ≤ V.card) :
    mixed U V C + (∑ a ∈ C, (U.card + V.card - weight U V a)) =
      C.card * (U.card + V.card) := by
  rw [mixed,← sum_add_distrib]
  have small (a : Point) : weight U V a ≤ U.card + V.card :=
    (weight_le U V a).trans (by omega)
  simp only [Nat.add_sub_of_le (small _),sum_const,smul_eq_mul]

private theorem sum_pairs (C : Finset Point) (f : Point → ℕ) (d : ℕ) (k : 2 ≤ C.card)
    (bound : ∀ a b, a ≠ b → d ≤ f a + f b) :
    C.card * d ≤ 2 * ∑ a ∈ C, f a := by
  have row (a : Point) (ha : a ∈ C) :
      (C.card-1)*d + 2*f a ≤ C.card*f a + ∑ b ∈ C, f b := by
    have s : ∑ _b ∈ C.erase a, d ≤ ∑ b ∈ C.erase a, (f a + f b) :=
      sum_le_sum fun b hb => bound a b (mem_erase.mp hb).1.symm
    have s' := Nat.add_le_add_right s (f a + f a)
    rw [sum_erase_add C (fun b => f a + f b) ha,sum_add_distrib,sum_const,sum_const,card_erase_of_mem ha,
        smul_eq_mul,smul_eq_mul] at s'
    simpa only [two_mul] using s'
  have t := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      ← mul_sum,← mul_sum] at t
  by_contra! bad
  have cmp := Nat.mul_lt_mul_of_pos_left bad (show 0 < C.card-1 by omega)
  have e := Nat.sub_add_cancel (show 1 ≤ C.card by omega)
  nlinarith only [cmp,t,congrArg (fun n => n*(2*∑ a ∈ C, f a)) e]

theorem mixed_loss (U V C : Finset Point) (le : U.card ≤ V.card) (k : 2 ≤ C.card)
    (d : ℕ) (low : d = 0 ∨ (d-1)^2 < 4*V.card) :
    2*mixed U V C + C.card*d ≤ 2*C.card*(U.card+V.card) := by
  have total := deficit_total U V C le
  have bound := sum_pairs C (fun a => U.card + V.card - weight U V a) d k (by
    intro a b ne
    apply le_trans _ (pair_deficit U V ne)
    rcases low with z | pos
    · exact z ▸ Nat.zero_le _
    by_contra! lt
    have cmp := Nat.pow_le_pow_left (show D V (step a b) ≤ d-1 by omega) 2
    exact (pos.trans_le ((line_bound V (step_ne_zero ne)).trans cmp)).false)
  rw [Nat.mul_assoc,← total]
  omega

#print axioms weight_overlap
#print axioms pair_deficit
#print axioms mixed_loss
end
end Triangles16.Hand
