import Hand16.Hits44

/-! Section 4. Normalize the square to Q. Equality in the two successive
growth bounds forces two rows and two columns, with a prescribed step in
each direction. Their four intersections form a translate of Q. -/
namespace Triangles16.Parity
open Hand Finset
open Hand.Grid Hand.Support
noncomputable section
namespace Square

private theorem on_Q (z : Point) :
    z ∈ plane Q ↔ z = (1,0) ∨ z = (-1,0) ∨ z = (0,1) ∨ z = (0,-1) := by
  simp [plane,Q,emb_apply]

private theorem rot_Q {z : Point} (hz : z ∈ plane Q) : turn z ∈ plane Q := by
  rw [on_Q] at hz ⊢
  rcases hz with rfl|rfl|rfl|rfl <;> simp [turn]

private theorem neg_Q {z : Point} (hz : z ∈ plane Q) : -z ∈ plane Q := by
  rw [← turn_twice]
  exact rot_Q (rot_Q hz)

private def expand (U : Cloud) (w : Point) := shift 0 U ∪ shift w U

private theorem inside {x : Point} {U : Cloud} (hx : x ∈ U) (w : Point) :
    x ∈ expand U w := mem_union_left _ (mem_image.mpr ⟨x,hx,zero_add x⟩)

private theorem growth (U : Cloud) {w : Point} (hw : w ≠ 0) {f : Point → ℝ}
    (inv : ∀ x, f (x+w) = f x) :
    U.card + (U.image f).card ≤ (expand U w).card :=
  pair_lines U (Ne.symm hw) (fun x => by rw [sub_zero]; exact inv x)

private theorem new_line {U : Cloud} (hne : U.Nonempty) {w : Point} (hw : w ≠ 0) :
    (U.image (proj w)).card + 1 ≤ ((expand U w).image (proj w)).card := by
  apply card_lt_card
  constructor
  · exact image_mono _ (fun _ hx => inside hx w)
  intro bad
  obtain ⟨x,hx,best⟩ := exists_max_image U (proj w) hne
  have step : x+w ∈ expand U w := mem_union_right _ (mem_image.mpr ⟨x,hx,add_comm _ _⟩)
  obtain ⟨y,hy,e⟩ := mem_image.mp (bad (mem_image_of_mem (proj w) step))
  exact (grow hw x).not_ge (e ▸ best y hy)

private def a : Point := (1,-1)
private def b : Point := turn a

private theorem a_ne : a ≠ 0 := by simp [a]
private theorem b_ne : b ≠ 0 := turn_ne a_ne

private theorem sum_bound (U : Cloud) (w v : Point) (order : w = a ∧ v = b ∨ w = b ∧ v = a) :
    (expand (expand U w) v).card ≤ (plus U (plane Q)).card := by
  let o : Point := (-1,0)
  have corners (s : Point) (hs : s = 0 ∨ s = w) (t : Point) (ht : t = 0 ∨ t = v) :
      o+t+s ∈ plane Q := by
    rw [on_Q]
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num [o,a,b,turn,Prod.ext_iff]
  have unpack {x d : Point} {S : Cloud} (hx : x ∈ expand S d) :
      ∃ t : Point, (t = 0 ∨ t = d) ∧ ∃ y ∈ S, t+y = x := by
    rcases mem_union.mp hx with h|h
    · exact ⟨0,Or.inl rfl,mem_image.mp h⟩
    · exact ⟨d,Or.inr rfl,mem_image.mp h⟩
  have sub : shift o (expand (expand U w) v) ⊆ plus U (plane Q) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨t,ht,y,hy,rfl⟩ := unpack hx
    obtain ⟨s,hs,u,hu,rfl⟩ := unpack hy
    rw [show o+(t+(s+u)) = u+(o+t+s) by abel]
    exact add_mem hu (corners s hs t ht)
  have h := card_le_card sub
  rwa [shift_card] at h

private theorem grid_counts {U : Cloud} (size : U.card = 4)
    (low : (plus U (plane Q)).card ≤ 9) :
    (plus U (plane Q)).card = 9 ∧
      (U.image (proj a)).card = 2 ∧ (U.image (proj b)).card = 2 := by
  have n : U.Nonempty := card_pos.mp (by omega)
  have r : U.card + (U.image (proj b)).card ≤ (expand U a).card :=
    growth U a_ne (horiz a)
  have s := growth (expand U a) b_ne (vert a)
  have add := new_line n a_ne
  have lim := sum_bound U a b (.inl ⟨rfl,rfl⟩)
  have prod : 4 ≤ (U.image (proj a)).card * (U.image (proj b)).card :=
    size ▸ line_product U a_ne
  have small (i j : ℕ) (sum : i+j ≤ 4) (prod : 4 ≤ i*j) : i = 2 ∧ j = 2 := by
    have arith : ∀ x y : Fin 5, x.val+y.val ≤ 4 → 4 ≤ x.val*y.val →
        x.val = 2 ∧ y.val = 2 := by decide +kernel
    exact arith ⟨i,by omega⟩ ⟨j,by omega⟩ sum prod
  have eq := small _ _ (by omega) prod
  exact ⟨by omega,eq⟩

/-- The first addition must merge two translated copies. Otherwise they
already contain eight points before gaining at least two on the next step. -/
private theorem step_exists {U : Cloud} {w v : Point} (size : U.card = 4)
    (hv : v ≠ 0) (inv : ∀ x, proj w (x+v) = proj w x)
    (lines : (U.image (proj w)).card = 2)
    (low : (expand (expand U w) v).card ≤ 9) :
    ∃ x ∈ U, x+w ∈ U := by
  by_contra! none
  have d : Disjoint (shift 0 U) (shift w U) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hw
    apply none y hy
    change w+y = 0+x at e
    rw [add_comm,e,zero_add]
    exact hx
  have e : (expand U w).card = 8 := by
    rw [expand,card_union_of_disjoint d,shift_card,shift_card,size]
  have inc := card_le_card (image_mono (proj w) (show U ⊆ expand U w from fun _ h => inside h w))
  have h := growth (expand U w) hv inv
  omega

private theorem levels {U : Cloud} {w : Point} (hw : w ≠ 0)
    (lines : (U.image (proj w)).card = 2) (adj : ∃ x ∈ U, x+w ∈ U) :
    ∃ l : ℝ, ∀ z ∈ U, proj w z = l ∨ proj w z = l + proj w w := by
  obtain ⟨x,hx,hy⟩ := adj
  have eq : ({proj w x,proj w (x+w)} : Finset ℝ) = U.image (proj w) :=
    eq_of_subset_of_card_le
      (insert_subset (mem_image_of_mem _ hx) (singleton_subset_iff.mpr (mem_image_of_mem _ hy)))
      (by rw [lines,card_pair (grow hw x).ne])
  refine ⟨proj w x,fun z hz => ?_⟩
  have m := mem_image_of_mem (proj w) hz
  rw [← eq,mem_insert,mem_singleton,project_add] at m
  exact m

/-- Since iQ = Q, the first sumset U+iQ is just U+Q. Equality at nine
forces the two coordinate levels to be exactly one side apart. -/
theorem nine {U : Cloud} (size : U.card = 4) (low : (plus U (plane Q)).card ≤ 9) :
    (plus U (plane Q)).card = 9 ∧ ∃ t, U = shift t (plane Q) := by
  obtain ⟨eq,r,s⟩ := grid_counts size low
  have h := step_exists size b_ne (vert a) r
    ((sum_bound U a b (.inl ⟨rfl,rfl⟩)).trans low)
  have j := step_exists size a_ne (horiz a) s
    ((sum_bound U b a (.inr ⟨rfl,rfl⟩)).trans low)
  obtain ⟨l,hl⟩ := levels a_ne r h
  obtain ⟨m,hm⟩ := levels b_ne s j
  let t : Point := ((l+m+2)/2,(m-l)/2)
  refine ⟨eq,t,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    refine mem_image.mpr ⟨z-t,?_,by abel⟩
    rw [on_Q]
    have x := hl z hz
    have y := hm z hz
    simp only [proj,a,b,turn] at x y
    rcases x with x|x <;> rcases y with y|y
    · right; left; apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,t] <;> linarith
    · right; right; left; apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,t] <;> linarith
    · right; right; right; apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,t] <;> linarith
    · left; apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,t] <;> linarith
  rw [shift_card,plane_card,size]
  decide +kernel

/-- If both sumsets have the same nine points, that set has centre t
from the translated square, and centre zero from quarter-turn invariance. -/
theorem coincide {U : Cloud} (size : U.card = 4)
    (low : (HitPlane.numerator U (plane Q)).card ≤ 9) : U = plane Q := by
  let A := plus U (plane Q)
  have sub : A ⊆ HitPlane.numerator U (plane Q) := by
    intro z hz
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    have h := HitPlane.left hx (rot_Q (neg_Q hy))
    rw [turn_twice,neg_neg] at h
    exact h
  obtain ⟨count,t,translate⟩ := nine size ((card_le_card sub).trans low)
  have cardA : A.card = 9 := count
  have eq := eq_of_subset_of_card_le sub (low.trans_eq cardA.symm)
  have rot (z : Point) (hz : z ∈ A) : turn z ∈ A := by
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    change turn (x+y) ∈ A
    rw [eq,HitPlane.turn_plus,add_comm]
    exact HitPlane.right hx (rot_Q hy)
  have central (z : Point) (hz : z ∈ A) : t+t-z ∈ A := by
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp m
    change x ∈ U at hx
    rw [translate] at hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have u : t + -p ∈ U := by rw [translate]; exact shift_mem _ (neg_Q hp)
    change t+t-(t+p+y) ∈ A
    rw [show t+t-(t+p+y) = t + -p + -y by abel]
    exact add_mem u (neg_Q hy)
  have mid : t+t = 0 := HitPlane.unique_midpoint (card_pos.mp (by omega : 0 < A.card))
    central (fun z hz => by rw [zero_sub,← turn_twice]; exact rot _ (rot z hz))
  have fst := congrArg Prod.fst mid
  have snd := congrArg Prod.snd mid
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at fst snd
  have zero : t = 0 := by
    apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
  rw [translate,zero]
  simp [shift]

end Square

theorem support44 {U V : Cloud} (hd : Disjoint U V)
    (u : U.card = 4) (_v : V.card = 4) (sq : Fits V Q) :
    10 ≤ (candidates U V).card := by
  obtain ⟨e,m⟩ := sq
  have sub := card_le_card (candidates_map_sub e hd)
  rw [card_map,m] at sub
  by_contra! small
  have lim := (HitPlane.numerator_le _ _).trans sub
  have eq := Square.coincide (U := U.map e.emb) (by rwa [card_map]) (by omega)
  have same : U = V := map_injective e.emb (eq.trans m.symm)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
  exact disjoint_left.mp hd hx (same ▸ hx)

#print axioms Square.nine
#print axioms Square.coincide
#print axioms support44
end
end Triangles16.Parity
