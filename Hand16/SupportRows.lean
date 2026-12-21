import Hand16.SupportBase

/-! When the triple lies in one row, a translate of each row of Y
acquires at least two more points. Rotation gives additional rows. -/
namespace Triangles16.Hand
open Finset Grid
noncomputable section
namespace Support
variable {U V Y : Finset Point} {a b c w : Point}

private theorem sums_lower (three : U.card = 3) (non : Y.Nonempty)
    (f : Point → ℝ) (add : ∀ x y, f (x+y) = f x + f y)
    (inj : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y) :
    Y.card + 2 ≤ (plus U Y).card := by
  obtain ⟨a,ha,lo⟩ := exists_min_image U f (card_pos.mp (by omega))
  obtain ⟨b,hb,hi⟩ := exists_max_image Y f non
  have d : Disjoint (shift a Y) (shift b (U.erase a)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,e⟩ := mem_image.mp hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    apply ne
    apply inj q mem a ha
    have eq : f (b+q) = f (a+p) := congrArg f e
    rw [add,add] at eq
    linarith only [eq, lo q mem, hi p hp]
  have inc : shift b (U.erase a) ⊆ plus U Y := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [add_comm]
    exact add_mem (mem_erase.mp hp).2 hb
  have h := card_le_card (union_subset (shift_subset ha _) inc)
  rw [card_union_of_disjoint d, shift_card, shift_card, card_erase_of_mem ha, three] at h
  exact h

private theorem count_rows (three : U.card = 3) (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) (Y : Finset Point) :
    Y.card + 2*(Y.image (proj (turn w))).card ≤ (plus U Y).card := by
  let g := proj (turn w)
  have inj (x) (hx : x ∈ U) (y) (hy : y ∈ U) (e : proj w x = proj w y) :=
    separate hw e ((flat x hx).trans (flat y hy).symm)
  let h (z : Point) := g z - t
  have row (r) (hr : r ∈ Y.image g) :
      (Y.filter (fun y => g y = r)).card + 2 ≤ ((plus U Y).filter fun z => h z = r).card := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp hr
    have non : (Y.filter (fun y => g y = r)).Nonempty := ⟨z,mem_filter.mpr ⟨hz,eq⟩⟩
    refine (sums_lower three non _ (project_add w) inj).trans (card_le_card ?_)
    intro x hx
    obtain ⟨⟨u,v⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp m
    change u ∈ U at hu
    change v ∈ Y.filter _ at hv
    obtain ⟨hy,e⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨add_mem hu hy, ?_⟩
    change proj (turn w) (u+v) - t = r
    rw [project_add, flat _ hu, add_sub_cancel_left]
    exact e
  have maps : Set.MapsTo h (↑(plus U Y)) (↑(Y.image g)) := by
    intro x hx
    obtain ⟨⟨u,v⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp m
    apply mem_image.mpr
    refine ⟨v, hv, ?_⟩
    change proj (turn w) v = proj (turn w) (u+v) - t
    rw [project_add, flat _ hu, add_sub_cancel_left]
  have bound := sum_le_sum row
  rw [sum_add_distrib, ← card_eq_sum_card_image, ← card_eq_sum_card_fiberwise maps,
    sum_const, smul_eq_mul, Nat.mul_comm _ 2] at bound
  exact bound

private theorem projection_gain {A E : Finset Point} (s : A ⊆ E) (f : Point → ℝ) :
    A.card + (E.image f).card ≤ E.card + (A.image f).card := by
  have sub : E.image f ⊆ A.image f ∪ (E \ A).image f := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    by_cases h : p ∈ A
    · exact mem_union_left _ (mem_image_of_mem _ h)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,h⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have cap : ((E \ A).image f).card ≤ (E \ A).card := card_image_le
  rw [card_sdiff_of_subset s] at cap
  have := card_le_card s
  omega

theorem collinear (three : U.card = 3) (lo : 3 ≤ Y.card) (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) :
    7 ≤ (total U Y).card ∧ (4 ≤ Y.card → 9 ≤ (total U Y).card) := by
  let f := proj (turn w)
  let g := proj w
  let Z := total U Y
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
  have small : ((plus U Y).image f).card ≤ (Y.image f).card := by
    suffices s : (plus U Y).image f ⊆ (Y.image f).image (fun z => t+z) from
      (card_le_card s).trans card_image_le
    intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    refine mem_image.mpr ⟨_,mem_image_of_mem _ hy,?_⟩
    change t + proj (turn w) y = proj (turn w) (x+y)
    rw [project_add, flat _ hx]
  have rot (x) (hx : x ∈ U) (y) (hy : y ∈ Y) : g x - g y ∈ Z.image f := by
    have m : turn (x-y) ∈ Z := mem_union_right _ (mem_image_of_mem _ (sub_mem hx hy))
    refine mem_image.mpr ⟨_,m,?_⟩
    dsimp only [f,g]
    rw [project_rot,project_sub]
  have low : U.card ≤ (Z.image f).card := by
    refine card_le_card_of_injOn (fun x => g x - g b) (fun x hx => rot x hx b hb) ?_
    intro x hx y hy eq
    exact separate hw (sub_left_inj.mp eq) ((flat x hx).trans (flat y hy).symm)
  have wide : (Y.image g).card ≤ (Z.image f).card := by
    refine card_le_card_of_injOn (fun y => g a - y) ?_ (fun _ _ _ _ eq => sub_right_inj.mp eq)
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact rot a ha p hp
  have growth := count_rows three hw t flat Y
  have more := projection_gain (show plus U Y ⊆ Z from subset_union_left) f
  change Y.card + 2*(Y.image f).card ≤ (plus U Y).card at growth
  have q : 1 ≤ (Y.image f).card := card_pos.mpr ⟨_,mem_image_of_mem _ hb⟩
  change 7 ≤ Z.card ∧ (4 ≤ Y.card → 9 ≤ Z.card)
  by_cases h : (Y.image f).card = 1
  · have cover : Y.card ≤ (Y.image g).card * (Y.image f).card := line_product Y hw
    rw [h,mul_one] at cover
    omega
  omega

#print axioms collinear

end Support
end
end Triangles16.Hand
