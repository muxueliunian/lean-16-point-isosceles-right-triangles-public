import Hand16.HitsPlane
import Hand16.SupportBase

/-! Section 4. Multiplication by 1+i preserves the number of positions.
For a collinear triple, count both sumsets by rows and bound their
intersection by the number of crossings of those rows and columns. -/

namespace Triangles16.Parity
open Hand Finset Hand.Grid Hand.Support
noncomputable section
variable {U V Y : Cloud} {w : Point}

/-- Multiplication by 1+i is injective on the real plane. -/
theorem numerator_inj : Function.Injective (fun z : Point => z + turn z) := by
  intro x y e
  have f := congrArg Prod.fst e
  have g := congrArg Prod.snd e
  simp only [Prod.fst_add,Prod.snd_add,turn] at f g
  exact Prod.ext (by linarith) (by linarith)

theorem numerator_card (U V : Cloud) :
    (HitPlane.numerator U V).card = (candidates U V).card :=
  card_image_of_injective _ numerator_inj

theorem center_num (x y : Point) : center x y + turn (center x y) = x + turn y := by
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,center,turn] <;> ring

/-- Before division by 1+i the two families are U+iV and V+iU. -/
theorem numerator_eq_sums (U V : Cloud) :
    HitPlane.numerator U V = plus U (V.image turn) ∪ plus V (U.image turn) := by
  have image (A B : Cloud) :
      (((A ×ˢ B).image fun p => center p.1 p.2).image fun z => z + turn z) =
      plus A (B.image turn) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,m,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp m
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      change center x y + turn (center x y) ∈ _
      rw [center_num]
      exact add_mem hx (mem_image_of_mem _ hy)
    · intro hz
      obtain ⟨⟨x,t⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,ht⟩ := mem_product.mp hp
      change t ∈ B.image turn at ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨center x y,mem_image.mpr ⟨(x,y),mk_mem_product hx hy,rfl⟩,
        center_num x y⟩
  rw [HitPlane.numerator,candidates,image_union,image,image]

/-- With Y=iV the second family is also i(U-Y). -/
theorem rotated_differences (U V : Cloud) :
    (minus U (V.image turn)).image turn = plus V (U.image turn) := by
  have alg (x y : Point) : turn (x-turn y) = y+turn x := by
    rw [HitPlane.turn_minus,turn_twice,sub_neg_eq_add,add_comm]
  ext z
  constructor
  · intro hz
    obtain ⟨p,m,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,t⟩,hp,rfl⟩ := mem_image.mp m
    obtain ⟨hx,ht⟩ := mem_product.mp hp
    change t ∈ V.image turn at ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    change turn (x-turn y) ∈ _
    rw [alg]
    exact add_mem hy (mem_image_of_mem _ hx)
  · intro hz
    obtain ⟨⟨y,t⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,ht⟩ := mem_product.mp hp
    change t ∈ U.image turn at ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨_,sub_mem hx (mem_image_of_mem _ hy),alg x y⟩

theorem numerator_eq_total (U V : Cloud) :
    HitPlane.numerator U V = Support.total U (V.image turn) := by
  rw [numerator_eq_sums,Support.total,rotated_differences]

theorem total_card (U V : Cloud) :
    (Support.total U (V.image turn)).card = (candidates U V).card := by
  rw [← numerator_eq_total,numerator_card]

/-- Translate all of Y by the first point of the triple. In each occupied
row the two remaining translates contribute two new rightmost points. -/
theorem collinear_add (three : U.card = 3) (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) (Y : Cloud) :
    Y.card + 2*(Y.image (proj (turn w))).card ≤ (plus U Y).card := by
  let f := proj w
  let g := proj (turn w)
  let ends := Y.filter fun y => ∀ z ∈ Y, g z = g y → f z ≤ f y
  have count : (Y.image g).card ≤ ends.card := by
    have sub : Y.image g ⊆ ends.image g := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      have non : (Y.filter fun z => g z = g a).Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
      obtain ⟨b,hb,hi⟩ := exists_max_image _ f non
      obtain ⟨h,e⟩ := mem_filter.mp hb
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨h,fun z m eq =>
        hi z (mem_filter.mpr ⟨m,eq.trans e⟩)⟩,e⟩
    exact (card_le_card sub).trans card_image_le
  obtain ⟨a,ha,lo⟩ := exists_min_image U f (card_pos.mp (by omega))
  have same {u u' y y' : Point} (hu : u ∈ U) (hu' : u' ∈ U)
      (eq : u+y = u'+y') : g y = g y' := by
    have e := congrArg (proj (turn w)) eq
    rw [project_add,project_add,flat _ hu,flat _ hu'] at e
    exact add_left_cancel e
  let pairs := U.erase a ×ˢ ends
  let add := fun p : Point × Point => p.1 + p.2
  have inj : Set.InjOn add ↑pairs := by
    rintro ⟨u,y⟩ hy ⟨v,z⟩ hz eq
    obtain ⟨hu,ey⟩ := mem_product.mp hy
    obtain ⟨hv,ez⟩ := mem_product.mp hz
    have e := same (mem_of_mem_erase hu) (mem_of_mem_erase hv)
      (show u+y = v+z from eq)
    obtain ⟨my,by'⟩ := mem_filter.mp ey
    obtain ⟨mz,bz⟩ := mem_filter.mp ez
    have yz : y = z := separate hw (le_antisymm (bz y my e) (by' z mz e.symm)) e
    change u+y = v+z at eq
    rw [yz] at eq
    exact Prod.ext (add_right_cancel eq) yz
  have dis : Disjoint (shift a Y) (pairs.image add) := by
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨u,z⟩,m,e⟩ := mem_image.mp hp'
    obtain ⟨u',z'⟩ := mem_product.mp m
    obtain ⟨ne,hu⟩ := mem_erase.mp u'
    have eq : u+z = a+y := e
    have hard := (mem_filter.mp z').2 y hy (same hu ha eq).symm
    have le := lo _ hu
    have fe := congrArg (proj w) eq
    rw [project_add,project_add] at fe
    change proj w y ≤ proj w z at hard
    change proj w a ≤ proj w u at le
    exact ne (separate hw (by linarith) ((flat _ hu).trans (flat _ ha).symm))
  have sub : pairs.image add ⊆ plus U Y := by
    intro p hp
    obtain ⟨⟨u,y⟩,m,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hy⟩ := mem_product.mp m
    exact add_mem (mem_of_mem_erase hu) (mem_filter.mp hy).1
  have top := card_le_card (union_subset (shift_subset ha Y) sub)
  rw [card_union_of_disjoint dis,shift_card,card_image_of_injOn inj] at top
  unfold pairs at top
  rw [card_product,card_erase_of_mem ha,three] at top
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 count) _).trans top

/-- Negating Y preserves its number of rows. -/
theorem collinear_sub (three : U.card = 3) (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) (Y : Cloud) :
    Y.card + 2*(Y.image (proj (turn w))).card ≤ ((minus U Y).image turn).card := by
  let neg := fun p : Point => -p
  have inj : Function.Injective neg := neg_injective
  have e : minus U Y = plus U (Y.image neg) := by
    ext x
    simp [minus,plus,neg,sub_eq_add_neg]
  have f : proj (turn w) ∘ neg = Neg.neg ∘ proj (turn w) := by
    funext p
    simp [neg,proj]
    ring
  have h := collinear_add three hw t flat (Y.image neg)
  rw [card_image_of_injective _ inj,image_image,f,← image_image,
    card_image_of_injective _ (neg_injective : Function.Injective (Neg.neg : ℝ → ℝ))] at h
  rw [card_rot,e]
  exact h

/-- A point of intersection specifies the row from one family and the
column from the other. This gives at most q² intersections. -/
theorem collinear_crossings (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) (Y : Cloud) :
    (plus U Y ∩ (minus U Y).image turn).card ≤ (Y.image (proj (turn w))).card^2 := by
  let g := proj (turn w)
  rw [pow_two,← card_product]
  refine card_le_card_of_injOn (fun p => (g p - t, proj w p + t)) ?_ ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    apply mk_mem_product
    · obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp a
      obtain ⟨hx,hy⟩ := mem_product.mp m
      refine mem_image.mpr ⟨y,hy,?_⟩
      change proj (turn w) y = proj (turn w) (x+y) - t
      rw [project_add,flat _ hx,add_sub_cancel_left]
    · obtain ⟨z,m,rfl⟩ := mem_image.mp b
      obtain ⟨⟨x,y⟩,p,rfl⟩ := mem_image.mp m
      obtain ⟨hx,hy⟩ := mem_product.mp p
      refine mem_image.mpr ⟨y,hy,?_⟩
      have rot (z : Point) : proj w (turn z) = -proj (turn w) z := by
        simp [proj,turn]
      change proj (turn w) y = proj w (turn (x-y)) + t
      rw [rot,project_sub,flat _ hx]
      ring
  intro p _ q _ e
  have a : g p - t = g q - t := congrArg Prod.fst e
  have b : proj w p + t = proj w q + t := congrArg Prod.snd e
  exact separate hw (add_right_cancel b) (sub_left_inj.mp a)

theorem collinear_bound (three : U.card = 3) (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) (Y : Cloud) :
    let q := (Y.image (proj (turn w))).card
    2 * (Y.card + 2*q) - q^2 ≤ (Support.total U Y).card := by
  have a := collinear_add three hw t flat Y
  have b := collinear_sub three hw t flat Y
  have c := collinear_crossings hw t flat Y
  have d := card_union_add_card_inter (plus U Y) ((minus U Y).image turn)
  dsimp only [Support.total]
  omega

theorem collinear_candidates (three : U.card = 3) (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) (V : Cloud) :
    let q := ((V.image turn).image (proj (turn w))).card
    2 * (V.card + 2*q) - q^2 ≤ (candidates U V).card := by
  rw [← total_card]
  have h := collinear_bound three hw t flat (V.image turn)
  rw [card_rot V] at h
  exact h

/-- In the short-pair step of the paper, at most two rows occur.
For q=1,2 the lower bounds simplify to 2v+3 and 2v+4. -/
theorem collinear_short {a b : Point} (three : U.card = 3) (ab : a ≠ b)
    (flat : ∀ x ∈ U, proj (turn (b-a)) x = proj (turn (b-a)) a)
    (non : Y.Nonempty)
    (short : (shift a Y ∪ shift b Y).card ≤ Y.card + 2) :
    let q := (Y.image (proj (turn (b-a)))).card
    1 ≤ q ∧ q ≤ 2 ∧ 2*Y.card + 2 + q ≤ (Support.total U Y).card := by
  let q := (Y.image (proj (turn (b-a)))).card
  have pos : 1 ≤ q := card_pos.mpr (non.image _)
  have bound : Y.card + q ≤ Y.card + 2 :=
    (pair_lines Y ab (horiz (b-a))).trans short
  have low : 2*(Y.card + 2*q) - q^2 ≤ (Support.total U Y).card :=
    collinear_bound three (sub_ne_zero.mpr ab.symm) _ flat Y
  refine ⟨pos,by change q ≤ 2; omega,?_⟩
  change 2*Y.card + 2 + q ≤ _
  rcases (show q = 1 ∨ q = 2 by omega) with e|e <;> rw [e] at low ⊢ <;> omega

/-- In the collinear case both support targets follow already from nine
positions. If q exceeds two, one sumset alone has at least v+6 points. -/
theorem collinear_nine (three : U.card = 3) (lo : 3 ≤ Y.card) (hw : w ≠ 0) (t : ℝ)
    (flat : ∀ x ∈ U, proj (turn w) x = t) :
    9 ≤ (Support.total U Y).card := by
  let q := (Y.image (proj (turn w))).card
  have pos : 1 ≤ q := card_pos.mpr ((card_pos.mp (show 0 < Y.card by omega)).image _)
  have first : Y.card + 2*q ≤ (Support.total U Y).card :=
    (collinear_add three hw t flat Y).trans (card_le_card subset_union_left)
  have low : 2*(Y.card + 2*q) - q^2 ≤ (Support.total U Y).card :=
    collinear_bound three hw t flat Y
  rcases (show q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with e|e|e
  · rw [e] at low
    omega
  · rw [e] at low
    omega
  omega

#print axioms numerator_eq_total
#print axioms total_card
#print axioms collinear_candidates
#print axioms collinear_short
#print axioms collinear_nine
end
end Triangles16.Parity
