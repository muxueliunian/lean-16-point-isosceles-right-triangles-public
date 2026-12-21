import Hand16.SupportSym
import Hand16.SupportRows

/-! The support bounds for a triple and three, four or five points.
The argument remains valid even when the two input sets overlap. -/
namespace Triangles16.Hand
open Finset Grid
noncomputable section
namespace Support
variable {U V Y : Finset Point} {a b c w : Point}

private theorem growth {p : Point} {l r : ℝ}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (flat : proj p a = proj p b) (above : proj p a < proj p c)
    (bounds : ∀ y ∈ Y, l ≤ proj p y ∧ proj p y ≤ r) :
    (shift a Y ∪ shift b Y).card + (row Y p r).card ≤ (plus U Y).card ∧
    (shift a Y ∪ shift b Y).card + (row Y p l).card ≤ ((minus U Y).image turn).card := by
  have p1 (x) (hx : x = a ∨ x = b) : Disjoint (shift x Y) (shift c (row Y p r)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,e⟩ := mem_image.mp hz'
    have eq : proj p (c+v) = proj p (x+u) := congrArg _ e
    rw [project_add,project_add,(mem_filter.mp hv).2] at eq
    have := (bounds u hu).2
    rcases hx with rfl|rfl <;> linarith
  have p2 (x) (hx : x = a ∨ x = b) : Disjoint (reflect x Y) (reflect c (row Y p l)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,e⟩ := mem_image.mp hz'
    have eq : proj p (c-v) = proj p (x-u) := congrArg _ e
    rw [project_sub,project_sub,(mem_filter.mp hv).2] at eq
    have := (bounds u hu).1
    rcases hx with rfl|rfl <;> linarith
  constructor
  · have d := disjoint_union_left.mpr ⟨p1 a (.inl rfl),p1 b (.inr rfl)⟩
    have inc : shift c (row Y p r) ⊆ plus U Y :=
      (image_mono (fun y => c+y) (show row Y p r ⊆ Y from filter_subset _ _)).trans
        (shift_subset hc Y)
    have bound := card_le_card (union_subset (union_subset (shift_subset ha Y)
      (shift_subset hb Y)) inc)
    rwa [card_union_of_disjoint d,shift_card c] at bound
  · have d := disjoint_union_left.mpr ⟨p2 a (.inl rfl),p2 b (.inr rfl)⟩
    have inc : reflect c (row Y p l) ⊆ minus U Y :=
      (image_mono (fun y => c-y) (show row Y p l ⊆ Y from filter_subset _ _)).trans
        (reflect_subset hc Y)
    have bound := card_le_card (union_subset (union_subset (reflect_subset ha Y)
      (reflect_subset hb Y)) inc)
    rw [card_union_of_disjoint d,reflect_card c] at bound
    rw [card_rot]
    exact (Nat.add_le_add_right (pair_reflect a b Y) _).trans bound

/-- Two occupied rows, if there are that many, must be the extreme rows. -/
private theorem extrema {p : Point} (non : Y.Nonempty) (few : (Y.image (proj p)).card ≤ 2) :
    ∃ l r : ℝ, (∀ y ∈ Y, l ≤ proj p y ∧ proj p y ≤ r) ∧
      (∀ y ∈ Y, proj p y = l ∨ proj p y = r) ∧
      1 ≤ (row Y p l).card ∧ 1 ≤ (row Y p r).card := by
  obtain ⟨a,ha,lo⟩ := exists_min_image Y (proj p) non
  obtain ⟨b,hb,hi⟩ := exists_max_image Y (proj p) non
  refine ⟨_,_,fun y hy => ⟨lo y hy,hi y hy⟩,?_,
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩,
    card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩⟩
  intro y hy
  by_contra! bad
  have lt := lt_of_le_of_ne (lo y hy) bad.1.symm
  have gt := lt_of_le_of_ne (hi y hy) bad.2
  have sub : ({proj p a,proj p y,proj p b} : Finset ℝ) ⊆ Y.image (proj p) :=
    insert_subset (mem_image_of_mem _ ha) (insert_subset (mem_image_of_mem _ hy)
      (singleton_subset_iff.mpr (mem_image_of_mem _ hb)))
  have h := (card_le_card sub).trans few
  rw [card_triple_eq_three_iff.mpr ⟨lt.ne,(lt.trans gt).ne,gt.ne⟩] at h
  omega

private theorem offline {p : Point} (eq : U = {a,b,c}) (ab : a ≠ b)
    (flat : proj p a = proj p b) (above : proj p a < proj p c)
    (inv : ∀ x, proj p (x+(b-a)) = proj p x)
    (short : (shift a Y ∪ shift b Y).card ≤ Y.card + 2)
    (lo : 3 ≤ Y.card) (tiny : (total U Y).card ≤ 8)
    (bad : (total U Y).card ≤ 6 ∨ 4 ≤ Y.card) : False := by
  have hw := sub_ne_zero.mpr ab.symm
  have ha : a ∈ U := by simp [eq]
  have hb : b ∈ U := by simp [eq]
  have hc : c ∈ U := by simp [eq]
  have lines := pair_lines Y ab inv
  have non : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨l,r,bounds,casesY,lc,rc⟩ :=
    extrema (p := p) non (by omega)
  obtain ⟨first,second⟩ := growth ha hb hc flat above bounds
  have capA : (plus U Y).card ≤ (total U Y).card := card_le_card subset_union_left
  have capB : ((minus U Y).image turn).card ≤ (total U Y).card := card_le_card subset_union_right
  have qty := pair_gap a b Y
  have one := last_point non hw
  have lr : l ≠ r := by
    intro e
    have sub : Y ⊆ row Y p l := by
      intro z hz
      exact mem_filter.mpr ⟨hz, (casesY z hz).elim id (fun q => q.trans e.symm)⟩
    have := card_le_card sub
    omega
  have two : 2 ≤ (Y.image (proj p)).card := by
    obtain ⟨x,hx⟩ := card_pos.mp lc
    obtain ⟨y,hy⟩ := card_pos.mp rc
    obtain ⟨a,ae⟩ := mem_filter.mp hx
    obtain ⟨b,be⟩ := mem_filter.mp hy
    have s : ({l,r} : Finset ℝ) ⊆ Y.image (proj p) :=
      insert_subset (mem_image.mpr ⟨x,a,ae⟩) (singleton_subset_iff.mpr (mem_image.mpr ⟨y,b,be⟩))
    have m := card_le_card s
    rwa [card_pair lr] at m
  have cover : Y.card ≤ (row Y p l).card + (row Y p r).card := by
    have s : Y ⊆ row Y p l ∪ row Y p r := by
      intro z hz
      rcases casesY z hz with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,e⟩)
    exact (card_le_card s).trans (card_union_le _ _)
  have four : Y.card = 4 := by omega
  have low : (row Y p l).card = 2 := by omega
  have high : (row Y p r).card = 2 := by omega
  have thin (t) : (row Y p t).card ≤ 2 := by
    by_cases pos : 0 < (row Y p t).card
    · obtain ⟨z,hz⟩ := card_pos.mp pos
      obtain ⟨m,e⟩ := mem_filter.mp hz
      rcases casesY z m with h|h
      · rw [← e,h,low]
      · rw [← e,h,high]
    omega
  have same : plus U Y = total U Y :=
    eq_of_subset_of_card_le subset_union_left (by omega)
  have sub : (minus U Y).image turn ⊆ plus U Y := by
    rw [same]; exact subset_union_right
  exact asymmetric eq ab flat above bounds low high (symmetry four hw inv thin (by omega) sub)

theorem triple (three : U.card = 3) (lo : 3 ≤ Y.card) :
    7 ≤ (total U Y).card ∧ (4 ≤ Y.card → 9 ≤ (total U Y).card) := by
  by_contra bad
  have small : (total U Y).card ≤ 8 := by omega
  have small' : (total U Y).card ≤ 6 ∨ 4 ≤ Y.card := by omega
  obtain ⟨a,b,c,eq,ab,_,_,short⟩ := short_pair three small
  let w := b-a
  let p := turn w
  have flat : proj p a = proj p b := (project_equal a b).symm
  rcases lt_trichotomy (proj p a) (proj p c) with hi | same | low
  · exact offline eq ab flat hi (horiz w) short lo small small'
  · have h (x) (hx : x ∈ U) : proj (turn w) x = proj p a := by
      rw [eq,mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with hx|hx|hx <;> rw [hx]
      · exact flat.symm
      · exact same.symm
    exact bad (collinear three lo (sub_ne_zero.mpr ab.symm) _ h)
  have neg (x) : proj (-p) x = -proj p x := by simp [proj]; ring
  have inv (x) : proj (-p) (x+(b-a)) = proj (-p) x := by
    rw [neg,neg]
    exact congrArg Neg.neg (horiz w x)
  exact offline (p := -p) eq ab (by rw [neg,neg,flat]) (by rw [neg,neg]; exact neg_lt_neg low)
    inv short lo small small'

end Support

theorem support_three_three {U V : Finset Point} (hu : U.card = 3) (hv : V.card = 3) :
    7 ≤ (candidates U V).card :=
  (Support.triple (Y := V.image turn) hu (by rw [Support.card_rot,hv])).1.trans
    (Support.total_le_candidates _ _)

theorem support_three_more {U V : Finset Point} (hu : U.card = 3) (hv : 4 ≤ V.card) :
    9 ≤ (candidates U V).card := by
  have size : 4 ≤ (V.image turn).card := by rw [Support.card_rot]; exact hv
  exact ((Support.triple hu ((by decide : 3 ≤ 4).trans size)).2 size).trans
    (Support.total_le_candidates _ _)

theorem support_three_four {U V : Finset Point} (hu : U.card = 3) (hv : V.card = 4) :
    9 ≤ (candidates U V).card := support_three_more hu hv.ge

theorem support_three_five {U V : Finset Point} (hu : U.card = 3) (hv : V.card = 5) :
    9 ≤ (candidates U V).card := support_three_more hu (by omega)

#print axioms support_three_three
#print axioms support_three_more
#print axioms support_three_four
#print axioms support_three_five

end
end Triangles16.Hand
