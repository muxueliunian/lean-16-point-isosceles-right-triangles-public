import Hand16.Transfer
import Hand16.Colour
import Hand16.Rotate
import Hand16.Numbers

/-! Connected parts of the two-colour argument. All counts take place
on the original real points. An auxiliary colouring selects the hypotenuses. -/
namespace Triangles16.Hand
open Finset
open scoped Classical
variable {P S U V C : Cloud}

/-- A colour class with its opposite class, or the whole input. -/
def Side (S C : Cloud) : Prop :=
  C = ∅ ∨ ∃ P, Split P S C ∨ Split P C S

theorem Split.side_left (h : Split P U V) : Side U V := .inr ⟨P,.inl h⟩
theorem Split.side_right (h : Split P U V) : Side V U := .inr ⟨P,.inr h⟩

theorem Split.apart_left (h : Split P U V) : Apart U V := by
  refine ⟨h.disj,?_⟩
  intro a ha x hx z hz t
  rcases h.same (h.sub_left ha) (h.sub_left hx) (h.sub_right hz) t with d|d
  · exact disjoint_left.mp h.disj d.2 hz
  · exact disjoint_left.mp h.disj hx d.1

theorem Split.apart_right (h : Split P U V) : Apart V U := by
  refine ⟨h.disj.symm,?_⟩
  intro a ha x hx z hz t
  rcases h.same (h.sub_right ha) (h.sub_right hx) (h.sub_left hz) t with d|d
  · exact disjoint_left.mp h.disj d.1 hx
  · exact disjoint_left.mp h.disj hz d.2

theorem Side.apart (h : Side S C) : Apart S C := by
  rcases h with rfl|⟨P,h|h⟩
  · simp [Apart]
  · exact h.apart_left
  · exact h.apart_right

theorem Side.symm (h : Side S C) (hc : C.Nonempty) : Side C S := by
  rcases h with rfl|⟨P,h|h⟩
  · simp at hc
  · exact h.side_right
  · exact h.side_left

theorem Split.score_eq (h : Split P U V) : score P = total U V + total V U :=
  split_count h.disj h.union (fun _ ha _ hb _ hc => h.same ha hb hc)

theorem gain_cross (h : Split S U V)
    (ext : ∀ a ∈ C, ∀ x ∈ S, ∀ y ∈ S, Apex a x y →
      (x ∈ U ∧ y ∈ V) ∨ (x ∈ V ∧ y ∈ U)) :
    gain S C = mixed U V C := by
  let cut (L R : Cloud) := (L ×ˢ R).filter fun p => center p.1 p.2 ∈ C
  have all : edges S C = cut U V ∪ cut V U := by
    ext ⟨x,y⟩
    simp only [mem_edges,mem_union,cut,mem_filter,mem_product]
    constructor
    · rintro ⟨hx,hy,ne,hc⟩
      rcases ext _ hc _ hx _ hy (center_apex ne) with p | p
      · exact .inl ⟨p,hc⟩
      · exact .inr ⟨p,hc⟩
    rintro (⟨⟨u,v⟩,hc⟩|⟨⟨v,u⟩,hc⟩)
    · exact ⟨h.sub_left u,h.sub_right v,disjoint_iff_ne.mp h.disj _ u _ v,hc⟩
    · exact ⟨h.sub_right v,h.sub_left u,disjoint_iff_ne.mp h.disj.symm _ v _ u,hc⟩
  have sep : Disjoint (cut U V) (cut V U) := by
    apply disjoint_left.mpr
    intro z a b
    exact disjoint_left.mp h.disj (mem_product.mp (mem_filter.mp a).1).1
      (mem_product.mp (mem_filter.mp b).1).1
  rw [gain,all,card_union_of_disjoint sep]
  unfold mixed weight cut
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter (U ×ˢ V) C
    (fun p => center p.1 p.2),sum_card_fiberwise_eq_card_filter (V ×ˢ U) C
    (fun p => center p.1 p.2)]

theorem Side.decompose (s : Side S C) (size : 2 ≤ S.card) :
    ∃ U V, Split S U V ∧ gain S C = mixed U V C := by
  rcases s with rfl | ⟨P,h|h⟩
  · obtain ⟨U,V,p⟩ := exists_split S size
    exact ⟨U,V,p,gain_cross p (by simp)⟩
  · obtain ⟨U,V,p,ok⟩ := h.child_left size
    exact ⟨U,V,p,gain_cross p ok⟩
  · obtain ⟨U,V,p,ok⟩ := h.child_right size
    exact ⟨U,V,p,gain_cross p ok⟩

theorem Split.basic_bound (h : Split S U V) (C : Cloud) :
    mixed U V C ≤ basic U.card V.card C.card := by
  exact le_min (mixed_le_pairs U V C) (le_min (mixed_le_centers U V C)
    (mixed_le_square h.disj h.centres))

theorem Split.cost_bound (h : Split S U V) (C : Cloud) (hi : S.card ≤ 16) :
    mixed U V C ≤ cost U.card V.card C.card := by
  have b := h.basic_bound C
  have sz := h.size
  have c : mixed U V C ≤ (if 2 ≤ C.card then min (basic U.card V.card C.card)
      (C.card * (U.card+V.card) - (C.card * loss V.card + 1) / 2)
      else basic U.card V.card C.card) := by
    split
    · rename_i k
      have l := mixed_loss U V C h.le k (loss V.card) (loss_ok (by omega))
      rw [Nat.mul_assoc 2 C.card] at l
      exact le_min b (by omega)
    exact b
  unfold cost
  dsimp only
  split
  · rename_i spec
    have := h.le
    have f := mixed_four U V C h.le (by omega) spec.2
    exact le_min c (by omega)
  exact c

theorem singleton_side (size : S.card = 1) (C : Cloud) : total S C = 0 := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp size
  have e (D : Cloud) : edges {x} D = ∅ := by
    ext ⟨u,v⟩
    simp [mem_edges]; grind
  simp [total,score,gain,e]

def Bound (n k : ℕ) :=
  ∀ S C : Cloud, Side S C → S.card = n → C.card = k → total S C ≤ cap n k

def Small : Prop :=
  ∀ n k : ℕ, 1 ≤ n → n ≤ 9 → n+k ≤ 16 → Bound n k

theorem Split.parent_bound (h : Split S U V) (C : Cloud)
    (g : gain S C = mixed U V C) (hi : S.card ≤ 16)
    (left : Bound U.card V.card) (right : Bound V.card U.card) :
    total S C ≤ stepCap U.card V.card C.card := by
  rw [total,h.score_eq,g]
  exact Nat.add_le_add (Nat.add_le_add (left _ _ h.side_left rfl rfl)
    (right _ _ h.side_right rfl rfl)) (h.cost_bound C hi)

/-- Every upper bound in the triangular array follows from rows one to nine. -/
theorem table_of_small (small : Small) (n k : ℕ) (pos : 1 ≤ n) (below : n ≤ 15)
    (hi : n+k ≤ 16) : Bound n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases low : n ≤ 9
    · exact small n k pos low hi
    intro S C s sn ck
    obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
    have sz := h.size
    have u := card_pos.mpr h.left
    have v := card_pos.mpr h.right
    have a := ih U.card (by omega) V.card u (by omega) (by omega)
    have b := ih V.card (by omega) U.card v (by omega) (by omega)
    apply (h.parent_bound C g (by omega) a b).trans
    rw [← ck,← sn,← sz]
    exact numeric (by omega) (by omega) u h.le (by omega)

#print axioms gain_cross
#print axioms table_of_small
end Triangles16.Hand
