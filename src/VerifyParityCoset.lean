import Parity16

/-! Check the precise domain of the free maximum in Section 2. In the
lattice coordinates of the paper, every slot, even one of weight zero,
can be chosen in (1-i)/2 + Z[i]. This file is outside the main proof. -/
namespace VerifyParityCoset
open Triangles16 Triangles16.Hand Triangles16.Parity Finset
open scoped Classical

def Allowed (p : Point) : Prop :=
  ∃ x y : ℤ, p = (1/2 + (x : ℝ), -1/2 + (y : ℝ))

private theorem pair {x y : Z} (d : digit x ≠ digit y) :
    Allowed (center (emb x) (emb y)) := by
  obtain ⟨a,_,e,_⟩ := coset d
  refine ⟨a.1,a.2,double.emb.injective ?_⟩
  rw [double_center,e,emb_apply,double_apply]
  simp only [Prod.mk.injEq,Int.cast_add,Int.cast_mul,Int.cast_one,
    Int.cast_neg,Int.cast_ofNat]
  constructor <;> ring

theorem on_support {U V : Shape}
    (diff : ∀ x ∈ U, ∀ y ∈ V, digit x ≠ digit y) :
    ∀ p ∈ candidates (plane U) (plane V), Allowed p := by
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp m
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact pair (diff a ha b hb)
  obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp m
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact pair (diff b hb a ha).symm

private theorem fresh (C : Cloud) : ∃ p, p ∉ C ∧ Allowed p := by
  let t (n : ℕ) : Point := (1/2 + (n : ℝ), -1/2)
  have inj : Function.Injective t := by
    intro m n h
    have a : (1:ℝ)/2 + m = 1/2 + n := congrArg Prod.fst h
    exact Nat.cast_injective (add_left_cancel a)
  by_contra! no
  have sub : (range (C.card + 1)).image t ⊆ C := by
    intro p hp
    obtain ⟨n,_,rfl⟩ := mem_image.mp hp
    by_contra h
    exact no (t n) h ⟨n,0,by simp [t]⟩
  have b := card_le_card sub
  rw [card_image_of_injective _ inj,card_range] at b
  omega

private theorem extend {A : Cloud} (ok : ∀ p ∈ A, Allowed p)
    (k : ℕ) (le : A.card ≤ k) :
    ∃ C : Cloud, A ⊆ C ∧ C.card = k ∧ ∀ p ∈ C, Allowed p := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨A,Subset.rfl,rfl,ok⟩
  | succ n _ ih =>
    obtain ⟨C,sub,size,h⟩ := ih
    obtain ⟨p,out,good⟩ := fresh C
    refine ⟨insert p C, sub.trans (subset_insert _ _), by rw [card_insert_of_notMem out,size], ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | m
    · exact good
    exact h q m

/-- The maximum over at most k positive-weight candidates has a
realization by exactly k distinct positions in the specified translate. -/
theorem attained_in_coset (U V : Shape) (k : ℕ)
    (diff : ∀ x ∈ U, ∀ y ∈ V, digit x ≠ digit y) :
    ∃ C : Cloud, C.card = k ∧ (∀ p ∈ C, Allowed p) ∧
      mixed (plane U) (plane V) C = X (plane U) (plane V) k := by
  obtain ⟨A,sub,le,val⟩ := X_sharp (plane U) (plane V) k
  obtain ⟨C,inc,size,h⟩ := extend (A := A) (fun p hp => on_support diff p (sub hp)) k le
  refine ⟨C,size,h,le_antisymm (size ▸ mixed_le_X _ _ C) ?_⟩
  rw [val]
  exact sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => Nat.zero_le _

end VerifyParityCoset

#print axioms VerifyParityCoset.on_support
#print axioms VerifyParityCoset.attained_in_coset
