import Hand16.SupportBase

/-! The only possible tight case for the three translates has two rows of
length two. It would force central symmetry of a set with unequal end rows. -/
namespace Triangles16.Hand
open Finset Grid
noncomputable section
namespace Support
variable {U V Y : Finset Point} {a b c w : Point}

def row (Y : Finset Point) (p : Point) (t : ℝ) : Finset Point :=
  Y.filter fun y => proj p y = t

private theorem rectangle {p : Point} (four : Y.card = 4) (hw : w ≠ 0)
    (inv : ∀ x, proj p (x+w) = proj p x)
    (thin : ∀ t, (row Y p t).card ≤ 2) (cost : deficit Y w ≤ 2) :
    ∃ k : Point, ∀ y ∈ Y, k-y ∈ Y := by
  let E := Y.filter fun x => x+w ∈ Y
  have big : 2 ≤ E.card := by
    have h : E.card + deficit Y w = Y.card :=
      card_filter_add_card_filter_not (s := Y) (fun x => x+w ∈ Y)
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
  have no_pair (z) (hz : z ∈ E) : z+w ∉ E := by
    intro h
    obtain ⟨mz,mw⟩ := mem_filter.mp hz
    have mw' := (mem_filter.mp h).2
    have ne (v : Point) : v ≠ v+w := fun e => (grow hw v).ne (congrArg _ e)
    have d : z ≠ z+w+w := fun e =>
      ((grow hw z).trans (grow hw (z+w))).ne (congrArg _ e)
    have sub : ({z,z+w,z+w+w} : Finset Point) ⊆ row Y p (proj p z) := by
      refine insert_subset (mem_filter.mpr ⟨mz, rfl⟩) (insert_subset
        (mem_filter.mpr ⟨mw, inv z⟩) (singleton_subset_iff.mpr
          (mem_filter.mpr ⟨mw', (inv _).trans (inv _)⟩)))
    have h3 := (card_le_card sub).trans (thin _)
    rw [card_triple_eq_three_iff.mpr ⟨ne z,d,ne (z+w)⟩] at h3
    omega
  obtain ⟨mx,mxw⟩ := mem_filter.mp hx
  obtain ⟨my,myw⟩ := mem_filter.mp hy
  have d : Disjoint ({x,y} : Finset Point) {x+w,y+w} := by
    have l : ({x,y} : Finset Point) ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
    apply disjoint_left.mpr
    intro z h m
    rcases mem_insert.mp m with rfl | m
    · exact no_pair x hx (l h)
    · obtain rfl := mem_singleton.mp m
      exact no_pair y hy (l h)
  have all : ({x,y} : Finset Point) ∪ {x+w,y+w} = Y := by
    apply eq_of_subset_of_card_le
    · exact union_subset (insert_subset mx (singleton_subset_iff.mpr my))
        (insert_subset mxw (singleton_subset_iff.mpr myw))
    · rw [card_union_of_disjoint d,card_pair xy,card_pair (show x+w ≠ y+w from
        fun e => xy (add_right_cancel e)),four]
  refine ⟨x+y+w, ?_⟩
  intro z hz
  rw [← all,mem_union,mem_insert,mem_insert,mem_singleton,mem_singleton] at hz
  rcases hz with (h|h)|(h|h) <;> subst z
  · rw [show x+y+w-x = y+w by abel]; exact myw
  · rw [show x+y+w-y = x+w by abel]; exact mxw
  · rw [show x+y+w-(x+w) = y by abel]; exact my
  · rw [show x+y+w-(y+w) = x by abel]; exact mx

/-- If the two oriented centre sets coincide and Y has a centre of symmetry,
their common set is invariant under a quarter-turn and hence a half-turn. -/
theorem symmetry {p : Point} (four : Y.card = 4) (hw : w ≠ 0)
    (inv : ∀ x, proj p (x+w) = proj p x)
    (thin : ∀ t, (row Y p t).card ≤ 2) (cost : deficit Y w ≤ 2)
    (agree : (minus U Y).image turn ⊆ plus U Y) :
    ∃ k : Point, ∀ z ∈ plus U Y, k-z ∈ plus U Y := by
  obtain ⟨s,sym⟩ := rectangle four hw inv thin cost
  have rot (z) (hz : z ∈ plus U Y) : turn (z-s) ∈ plus U Y := by
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    apply agree
    exact mem_image.mpr ⟨x-(s-y),sub_mem hx (sym _ hy),by dsimp; rw [show x-(s-y) = x+y-s by abel]⟩
  refine ⟨s - turn s, ?_⟩
  intro z hz
  have e : s - turn s - z = turn (turn (z-s) - s) := by ext <;> simp [turn] <;> ring
  rw [e]
  exact rot _ (rot _ hz)

/-- In the sum with an off-line point, the top row is a copy of the top
row of Y. The bottom row contains two different translates of the bottom
row of Y, so it is strictly larger. -/
theorem asymmetric {p : Point} {l r : ℝ} (eq : U = {a,b,c}) (ab : a ≠ b)
    (flat : proj p a = proj p b) (above : proj p a < proj p c)
    (bounds : ∀ y ∈ Y, l ≤ proj p y ∧ proj p y ≤ r)
    (low : (row Y p l).card = 2) (high : (row Y p r).card = 2) :
    ¬ ∃ k : Point, ∀ z ∈ plus U Y, k-z ∈ plus U Y := by
  rintro ⟨k, sym⟩
  have ha : a ∈ U := by simp [eq]
  have hb : b ∈ U := by simp [eq]
  have hc : c ∈ U := by simp [eq]
  have lower (z) (hz : z ∈ plus U Y) : proj p a+l ≤ proj p z := by
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    have inc : proj p a ≤ proj p x := by
      change x ∈ U at hx
      rw [eq,mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> linarith
    exact (add_le_add inc (bounds y hy).1).trans_eq (project_add _ _ _).symm
  have top (z) (hz : z ∈ plus U Y) (h : proj p c+r ≤ proj p z) :
      z ∈ shift c (row Y p r) := by
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    change proj p c+r ≤ proj p (x+y) at h
    rw [project_add] at h
    have lim := (bounds y hy).2
    change x ∈ U at hx
    rw [eq,mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · linarith
    · linarith
    exact shift_mem x (mem_filter.mpr ⟨hy,by linarith⟩)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (row Y p r).card by omega)
  obtain ⟨mem,projq⟩ := mem_filter.mp hq
  have limit := lower _ (sym _ (add_mem hc mem))
  rw [project_sub,project_add,projq] at limit
  let L := row Y p l
  have mirror (z) (hz : z ∈ shift a L ∪ shift b L) :
      k-z ∈ shift c (row Y p r) := by
    rcases mem_union.mp hz with h | h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨m,t⟩ := mem_filter.mp hx
      apply top _ (sym _ (add_mem ha m))
      rw [project_sub,project_add,t]
      linarith
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨m,t⟩ := mem_filter.mp hx
      apply top _ (sym _ (add_mem hb m))
      rw [project_sub,project_add,t]
      linarith
  have bound : (shift a L ∪ shift b L).card ≤ (shift c (row Y p r)).card :=
    card_le_card_of_injOn (fun z => k-z) mirror (fun _ _ _ _ e => sub_right_inj.mp e)
  rw [shift_card,high] at bound
  change L.card = 2 at low
  have gain := (pair_gap a b L).trans bound
  have := last_point (show L.Nonempty from card_pos.mp (by omega)) (sub_ne_zero.mpr ab.symm)
  omega

#print axioms symmetry
#print axioms asymmetric

end Support
end
end Triangles16.Hand
