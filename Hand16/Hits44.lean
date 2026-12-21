import Hand16.HitsPlane
import Hand16.SupportBase
import Hand16.Transfer

/-! Four points and a square give at least ten candidate positions.
The two sumsets are quarter-turn images of one another. If their union
had size nine they would coincide and so would contain the origin. -/
namespace Triangles16.Hand
open Finset Grid
noncomputable section

theorem candidates_map_sub (e : SimMap) {U V : Cloud} (hd : Disjoint U V) :
    candidates (U.map e.emb) (V.map e.emb) ⊆ (candidates U V).map e.emb := by
  have hit {x y : Point} (hx : x ∈ U) (hy : y ∈ V) :
      center (e.emb x) (e.emb y) ∈ (candidates U V).map e.emb ∧
      center (e.emb y) (e.emb x) ∈ (candidates U V).map e.emb := by
    have a : center x y ∈ candidates U V :=
      mem_union_left _ (mem_image.mpr ⟨(x,y),mk_mem_product hx hy,rfl⟩)
    have b : center y x ∈ candidates U V :=
      mem_union_right _ (mem_image.mpr ⟨(y,x),mk_mem_product hy hx,rfl⟩)
    rcases mapped_centers e (disjoint_iff_ne.mp hd _ hx _ hy) with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨mem_map.mpr ⟨_,a,p⟩,mem_map.mpr ⟨_,b,q⟩⟩
    · exact ⟨mem_map.mpr ⟨_,b,q⟩,mem_map.mpr ⟨_,a,p⟩⟩
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_product.mp m
    change x ∈ U.map e.emb at u
    change y ∈ V.map e.emb at v
    obtain ⟨x,hx,rfl⟩ := mem_map.mp u
    obtain ⟨y,hy,rfl⟩ := mem_map.mp v
    exact (hit hx hy).1
  · obtain ⟨⟨y,x⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨v,u⟩ := mem_product.mp m
    change x ∈ U.map e.emb at u
    change y ∈ V.map e.emb at v
    obtain ⟨x,hx,rfl⟩ := mem_map.mp u
    obtain ⟨y,hy,rfl⟩ := mem_map.mp v
    exact (hit hx hy).2

namespace SquareSupport
open Support

private theorem on_Q (z : Point) :
    z ∈ plane Q ↔ z = (1,0) ∨ z = (-1,0) ∨ z = (0,1) ∨ z = (0,-1) := by
  simp [plane,Q,emb_apply]

private theorem turn_Q {z : Point} (hz : z ∈ plane Q) : turn z ∈ plane Q := by
  rw [on_Q] at hz ⊢
  rcases hz with rfl|rfl|rfl|rfl <;> simp [turn]

private theorem neg_Q {z : Point} (hz : z ∈ plane Q) : -z ∈ plane Q := by
  rw [← turn_twice]
  exact turn_Q (turn_Q hz)

private def expand (U : Cloud) (w : Point) : Cloud := shift 0 U ∪ shift w U

private theorem expand_lines (U : Cloud) {w : Point} (hw : w ≠ 0) {f : Point → ℝ}
    (inv : ∀ x, f (x+w) = f x) :
    U.card + (U.image f).card ≤ (expand U w).card :=
  pair_lines U (Ne.symm hw) (fun x => by rw [sub_zero]; exact inv x)

private theorem expand_more {U : Cloud} (hne : U.Nonempty) {w : Point} (hw : w ≠ 0) :
    (U.image (proj w)).card + 1 ≤ ((expand U w).image (proj w)).card := by
  apply card_lt_card
  constructor
  · apply image_mono
    intro y hy
    exact mem_union_left _ (mem_image.mpr ⟨y,hy,zero_add y⟩)
  · intro bad
    obtain ⟨x,hx,best⟩ := exists_max_image U (proj w) hne
    have inside : x+w ∈ expand U w := mem_union_right _ (mem_image.mpr ⟨x,hx,add_comm _ _⟩)
    obtain ⟨y,hy,e⟩ := mem_image.mp (bad (mem_image_of_mem (proj w) inside))
    exact (grow hw x).not_ge (e ▸ best y hy)

private theorem grow_twice {U : Cloud} (sz : U.card = 4) {w : Point} (hw : w ≠ 0) :
    9 ≤ (expand (expand U w) (turn w)).card := by
  have hn : U.Nonempty := card_pos.mp (by omega)
  have a := expand_lines U hw (horiz w)
  have b := expand_lines (expand U w) (turn_ne hw) (vert w)
  have c := expand_more hn hw
  have d := line_product U hw
  have am (p q : ℕ) (h : 4 ≤ p*q) : 4 ≤ p+q := by
    by_contra! l
    have hi : (p+q)^2 ≤ 3^2 := Nat.pow_le_pow_left (by omega) _
    zify at *
    nlinarith [sq_nonneg (p-q : ℤ)]
  rw [sz] at d
  have := am _ _ d
  omega

private theorem at_least_nine {U : Cloud} (sz : U.card = 4) :
    9 ≤ (plus U (plane Q)).card := by
  let w : Point := (1,-1)
  let o : Point := (-1,0)
  have hw : w ≠ 0 := by simp [w]
  have four (a : Point) (ha : a = 0 ∨ a = w) (b : Point) (hb : b = 0 ∨ b = turn w) :
      o+b+a ∈ plane Q := by
    rw [on_Q]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [o,w,turn,Prod.ext_iff]
  have unpack {x v : Point} {S : Cloud} (hx : x ∈ expand S v) :
      ∃ a : Point, (a = 0 ∨ a = v) ∧ ∃ y ∈ S, a+y = x := by
    rcases mem_union.mp hx with h|h
    · exact ⟨0,Or.inl rfl,mem_image.mp h⟩
    · exact ⟨v,Or.inr rfl,mem_image.mp h⟩
  have sub : shift o (expand (expand U w) (turn w)) ⊆ plus U (plane Q) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,y,hy,rfl⟩ := unpack hx
    obtain ⟨a,ha,u,hu,rfl⟩ := unpack hy
    rw [show o+(b+(a+u)) = u+(o+b+a) by abel]
    exact add_mem hu (four a ha b hb)
  have h := card_le_card sub
  rw [shift_card] at h
  exact (grow_twice sz hw).trans h

private theorem odd_zero {S : Cloud} (sz : S.card = 9) (rot : ∀ x ∈ S, turn x ∈ S) :
    0 ∈ S := by
  by_contra miss
  have stable (x : Point) (hx : x ∈ S) : -x ∈ S := by
    rw [← turn_twice]
    exact rot _ (rot _ hx)
  let pos (x : Point) := 0 < x.1 ∨ x.1 = 0 ∧ 0 < x.2
  have flip (x : Point) (hx : x ∈ S) : pos (-x) ↔ ¬ pos x := by
    have ne : x ≠ 0 := fun eq => miss (eq ▸ hx)
    simp only [pos,Prod.fst_neg,Prod.snd_neg]
    have diff : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra! p
      exact ne (Prod.ext p.1 p.2)
    rcases lt_trichotomy x.1 0 with h|h|h
    · simp [h.ne,h,not_lt_of_ge h.le]
    · have y := diff.resolve_left (not_not.mpr h)
      rcases y.lt_or_gt with t|t <;> simp [h,t,not_lt_of_ge t.le]
    · simp [h.ne',h,not_lt_of_ge h.le]
  have half : (S.filter pos).card = (S.filter fun x => ¬pos x).card := by
    refine card_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    · intro x hx
      obtain ⟨m,t⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨stable x m,fun h => (flip x m).mp h t⟩
    · intro x hx
      obtain ⟨m,t⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨stable x m,(flip x m).mpr t⟩
  have := card_filter_add_card_filter_not (s := S) pos
  omega

theorem normalized {U : Cloud} (hd : Disjoint U (plane Q)) (sz : U.card = 4) :
    10 ≤ (candidates U (plane Q)).card := by
  let S := plus U (plane Q)
  have sub : S ⊆ HitPlane.numerator U (plane Q) := by
    intro z hz
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    have h := HitPlane.left hx (turn_Q (neg_Q hy))
    rw [turn_twice,neg_neg] at h
    exact h
  by_contra! small
  have big : 9 ≤ S.card := at_least_nine sz
  have cap := HitPlane.numerator_le U (plane Q)
  have count := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have zero : (0 : Point) ∈ S := by
    apply odd_zero (by omega)
    intro z hz
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    change turn (x+y) ∈ S
    rw [eq,HitPlane.turn_plus,add_comm]
    exact HitPlane.right hx (turn_Q hy)
  obtain ⟨⟨x,y⟩,m,h⟩ := mem_image.mp zero
  obtain ⟨hx,hy⟩ := mem_product.mp m
  have opp : x = -y := eq_neg_of_add_eq_zero_left h
  exact disjoint_left.mp hd hx (opp.symm ▸ neg_Q hy)

end SquareSupport

theorem support44 {U V : Cloud} (hd : Disjoint U V)
    (u : U.card = 4) (_v : V.card = 4) (sq : Fits V Q) :
    10 ≤ (candidates U V).card := by
  obtain ⟨e,m⟩ := sq
  have sub := card_le_card (candidates_map_sub e hd)
  rw [card_map,m] at sub
  apply le_trans _ sub
  refine SquareSupport.normalized ?_ (by rwa [card_map])
  rw [← m]
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  exact disjoint_left.mp hd hx ((mem_map' e.emb).mp hq)

#print axioms candidates_map_sub
#print axioms support44
end
end Triangles16.Hand
