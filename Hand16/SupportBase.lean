import Hand16.HitsSupport
import Hand16.Grid
import Mathlib.Tactic.Abel

/-! Multiply the two candidate positions by 1+i and put Y = iV.
The resulting sets are U+Y and i(U-Y). Among three translates,
a small union forces one pair to overlap. -/
namespace Triangles16.Hand
open Finset Grid
noncomputable section
namespace Support
variable {U V Y : Finset Point} {a b c w : Point}

def plus (U Y : Finset Point) : Finset Point :=
  (U ×ˢ Y).image fun p => p.1 + p.2

def minus (U Y : Finset Point) : Finset Point :=
  (U ×ˢ Y).image fun p => p.1 - p.2

def total (U Y : Finset Point) : Finset Point :=
  plus U Y ∪ (minus U Y).image turn

theorem add_mem (ha : a ∈ U) (hb : b ∈ Y) : a+b ∈ plus U Y :=
  mem_image.mpr ⟨(a,b), mk_mem_product ha hb, rfl⟩

theorem sub_mem (ha : a ∈ U) (hb : b ∈ Y) : a-b ∈ minus U Y :=
  mem_image.mpr ⟨(a,b), mk_mem_product ha hb, rfl⟩

theorem turn_inj : Function.Injective turn := by
  intro p q eq
  have := congrArg turn eq
  rwa [turn_twice, turn_twice, neg_inj] at this

theorem card_rot (Y : Finset Point) : (Y.image turn).card = Y.card :=
  card_image_of_injective Y turn_inj

theorem total_le_candidates (U V : Finset Point) :
    (total U (V.image turn)).card ≤ (candidates U V).card := by
  let f (x : Point) : Point := (x.1-x.2,x.1+x.2)
  suffices sub : total U (V.image turn) ⊆ (candidates U V).image f from
    (card_le_card sub).trans card_image_le
  intro z hz
  rcases mem_union.mp hz with h | h
  · obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp m
    change x ∈ U at hx
    change y ∈ V.image turn at hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hc : center x v ∈ candidates U V := mem_union_left _
      (mem_image.mpr ⟨(x,v), mk_mem_product hx hv, rfl⟩)
    exact mem_image.mpr ⟨_, hc, by ext <;> simp [f, center, turn] <;> ring⟩
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp m
    change x ∈ U at hx
    change y ∈ V.image turn at hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hc : center v x ∈ candidates U V := mem_union_right _
      (mem_image.mpr ⟨(v,x), mk_mem_product hv hx, rfl⟩)
    exact mem_image.mpr ⟨_, hc, by ext <;> simp [f, center, turn] <;> ring⟩

def shift (a : Point) (Y : Finset Point) : Finset Point := Y.image fun y => a+y
def reflect (a : Point) (Y : Finset Point) : Finset Point := Y.image fun y => a-y

theorem shift_card (a : Point) (Y : Finset Point) : (shift a Y).card = Y.card :=
  card_image_of_injective _ (fun _ _ => add_left_cancel)

theorem reflect_card (a : Point) (Y : Finset Point) : (reflect a Y).card = Y.card :=
  card_image_of_injective _ (fun _ _ eq => sub_right_inj.mp eq)

theorem shift_mem (a : Point) (hb : b ∈ Y) : a+b ∈ shift a Y :=
  mem_image.mpr ⟨b, hb, rfl⟩

theorem reflect_mem (a : Point) (hb : b ∈ Y) : a-b ∈ reflect a Y :=
  mem_image.mpr ⟨b, hb, rfl⟩

theorem shift_subset (ha : a ∈ U) (Y : Finset Point) : shift a Y ⊆ plus U Y := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact add_mem ha hp

theorem reflect_subset (ha : a ∈ U) (Y : Finset Point) : reflect a Y ⊆ minus U Y := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact sub_mem ha hp

theorem pair_reflect (a b : Point) (Y : Finset Point) :
    (shift a Y ∪ shift b Y).card ≤ (reflect a Y ∪ reflect b Y).card := by
  let f (x : Point) := a+b-x
  refine card_le_card_of_injOn f ?_ (fun _ _ _ _ eq => sub_right_inj.mp eq)
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image.mpr ⟨y,hy,by dsimp [f]; abel⟩)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (mem_image.mpr ⟨y,hy,by dsimp [f]; abel⟩)

theorem pair_gap (a b : Point) (Y : Finset Point) :
    Y.card + deficit Y (b-a) ≤ (shift a Y ∪ shift b Y).card := by
  let E := Y.filter fun y => y+(b-a) ∉ Y
  have d : Disjoint (shift a Y) (shift b E) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,eq⟩ := mem_image.mp hy
    have hit : q+(b-a) = p := by
      apply add_left_cancel (a := a)
      change b+q = a+p at eq
      rw [← eq]; abel
    exact (mem_filter.mp hq).2 (hit.symm ▸ hp)
  have sub : shift b E ⊆ shift b Y :=
    image_mono (fun y => b+y) (filter_subset _ _)
  have c := card_le_card (union_subset_union (Subset.refl (shift a Y)) sub)
  rwa [card_union_of_disjoint d, shift_card, shift_card] at c

theorem pair_lines (Y : Finset Point) (ab : a ≠ b) {f : Point → ℝ}
    (inv : ∀ x, f (x+(b-a)) = f x) :
    Y.card + (Y.image f).card ≤ (shift a Y ∪ shift b Y).card :=
  (Nat.add_le_add_left (projected Y (sub_ne_zero.mpr ab.symm) inv) _).trans
    (pair_gap a b Y)

private theorem three_unions (A B C : Finset Point) :
    (A ∪ B).card + (A ∪ C).card + (B ∪ C).card ≤
      (A ∪ B ∪ C).card + A.card + B.card + C.card := by
  have h : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x hx
    simp only [mem_union,mem_inter] at hx ⊢
    tauto
  have e := (card_le_card h).trans (card_union_le _ _)
  have := card_union_add_card_inter A B
  have := card_union_add_card_inter A C
  have := card_union_add_card_inter B C
  have := card_union_add_card_inter (A ∪ B) C
  omega

/-- If three translates cover at most eight positions, choose a pair
whose union costs at most two additional points. -/
theorem short_pair (three : U.card = 3) (small : (total U Y).card ≤ 8) :
    ∃ a b c : Point, U = {a,b,c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (shift a Y ∪ shift b Y).card ≤ Y.card + 2 := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp three
  have ha : a ∈ U := by simp [eq]
  have hb : b ∈ U := by simp [eq]
  have hc : c ∈ U := by simp [eq]
  have inc : shift a Y ∪ shift b Y ∪ shift c Y ⊆ total U Y :=
    (union_subset (union_subset (shift_subset ha _) (shift_subset hb _))
      (shift_subset hc _)).trans (subset_union_left)
  have lim := (card_le_card inc).trans small
  have h := three_unions (shift a Y) (shift b Y) (shift c Y)
  rw [shift_card, shift_card, shift_card] at h
  by_cases x : (shift a Y ∪ shift b Y).card ≤ Y.card + 2
  · exact ⟨a,b,c,eq,ab,ac,bc,x⟩
  by_cases y : (shift a Y ∪ shift c Y).card ≤ Y.card + 2
  · exact ⟨a,c,b,by rw [eq,pair_comm b c],ac,ab,bc.symm,y⟩
  exact ⟨b,c,a,by rw [eq,insert_comm a b,pair_comm a c],bc,ab.symm,ac.symm,by omega⟩

theorem project_add (w x y : Point) : proj w (x+y) = proj w x + proj w y := by
  simp [proj]
  ring

theorem project_sub (w x y : Point) : proj w (x-y) = proj w x - proj w y := by
  simp [proj]
  ring

theorem project_rot (w x : Point) : proj (turn w) (turn x) = proj w x := by
  simp [proj, turn]
  ring

theorem project_equal (a b : Point) :
    proj (turn (b-a)) b = proj (turn (b-a)) a := by
  simp [proj,turn]
  ring

end Support
end
end Triangles16.Hand
