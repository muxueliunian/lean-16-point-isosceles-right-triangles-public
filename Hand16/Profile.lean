import Hand16.Split

/-! A profile calculation for any single displayed shape. A position with a
leg joining two colour classes is forbidden. Costs use a threshold r, charging
each of the k external vertices at most r plus its excess over r. -/
namespace Triangles16.Hand
open Finset
variable {L : Shape} {C S : Cloud}

def back (a x : Z) : Z := (a.1 + (x.2-a.2),a.2-(x.1-a.1))

def excluded (L : Shape) : Shape :=
  twice L ∪ twice ((L ×ˢ L).image fun p => arc p.1 p.2) ∪
  twice ((L ×ˢ L).image fun p => back p.1 p.2)

def locations (L : Shape) : Shape :=
  ((L ×ˢ L).image fun p => mid p.1 p.2) \ excluded L

def mult (L : Shape) (z : Z) : ℕ :=
  ((L ×ˢ L).filter fun p => mid p.1 p.2 = z).card

def bill (L : Shape) (r k : ℕ) : ℕ :=
  inside L + (∑ z ∈ locations L, (mult L z - r)) + k*r

def heavy (L : Shape) (r : ℕ) : Shape := (locations L).filter fun z => r < mult L z
def allowed (L : Shape) (r : ℕ) : Shape := (locations L).filter fun z => r ≤ mult L z

theorem apex_of_turn {x y z : Point} (h : quarter x y = z) (ne : y ≠ z) : Apex x y z := by
  have t := center_apex ne
  rwa [center_eq_iff.mpr h] at t

private theorem clear (h : Apart (plane L) C) {z : Z} (hz : emb z ∈ C.map double.emb) :
    z ∉ excluded L := by
  have free {x : Z} (e : dbl x = z) : emb x ∈ C := by
    rw [← e,← double_emb,mem_map'] at hz
    exact hz
  have avoid {x : Z} (m : x ∈ L) {y : Z} (n : y ∈ L) {w : Z} (e : dbl w = z)
      (a : quarter (emb x) (emb y) = emb w ∨ quarter (emb x) (emb w) = emb y) : False := by
    have c := free e
    have diff := disjoint_iff_ne.mp h.1 _ (emb_mem.mpr n) _ c
    apply h.2 _ (emb_mem.mpr m) _ (emb_mem.mpr n) _ c
    rcases a with f|f
    · exact apex_of_turn f diff
    obtain ⟨p,q,r⟩ := apex_of_turn f diff.symm
    exact ⟨q ▸ p,q.symm,by linarith⟩
  intro bad
  rcases mem_union.mp bad with b|b
  · rcases mem_union.mp b with b|b
    · obtain ⟨x,m,e⟩ := mem_image.mp b
      exact disjoint_left.mp h.1 (emb_mem.mpr m) (free e)
    obtain ⟨w,m,e⟩ := mem_image.mp b
    obtain ⟨⟨x,y⟩,l,rfl⟩ := mem_image.mp m
    exact avoid (mem_product.mp l).1 (mem_product.mp l).2 e (.inl (arc_real _ _).symm)
  obtain ⟨w,m,e⟩ := mem_image.mp b
  obtain ⟨⟨x,y⟩,l,rfl⟩ := mem_image.mp m
  exact avoid (mem_product.mp l).1 (mem_product.mp l).2 e (.inr (by
    change quarter (emb x) (emb (back x y)) = emb y
    apply Prod.ext <;> simp [emb_apply,back,quarter]))

open scoped Classical in
theorem tally (h : Apart (plane L) C) :
    ∃ K ⊆ locations L, plane K ⊆ C.map double.emb ∧ K.card ≤ C.card ∧
      gain (plane L) C = ∑ z ∈ K, mult L z := by
  let K := (locations L).filter fun z => emb z ∈ C.map double.emb
  have sub : plane K ⊆ C.map double.emb := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hz).2
  have card := card_le_card sub
  rw [plane_card,card_map] at card
  refine ⟨K,filter_subset _ _,sub,card,?_⟩
  rw [gain_real]
  unfold mult
  rw [sum_card_fiberwise_eq_card_filter (L ×ˢ L) K (fun p => mid p.1 p.2)]
  apply congrArg Finset.card
  apply filter_congr
  rintro ⟨x,y⟩ m
  change (x ≠ y ∧ emb (mid x y) ∈ C.map double.emb) ↔ mid x y ∈ K
  constructor
  · rintro ⟨_,yes⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem (fun p : Z × Z => mid p.1 p.2) m,
      clear h yes⟩,yes⟩
  intro yes
  refine ⟨?_,(mem_filter.mp yes).2⟩
  rintro rfl
  have e : mid x x = dbl x := by apply Prod.ext <;> simp [mid,dbl] <;> ring
  have := (mem_filter.mp yes).2
  rw [e,← double_emb,mem_map'] at this
  exact disjoint_left.mp h.1 (emb_mem.mpr (mem_product.mp m).1) this

private theorem balance (A K : Shape) (r : ℕ) (f : Z → ℕ) (s : K ⊆ A) :
    (∑ x ∈ K, f x) + (∑ x ∈ A \ K, (f x - r)) + (∑ x ∈ K, (r - f x)) =
      (∑ x ∈ A, (f x - r)) + K.card*r := by
  have eq := sum_sdiff s (f := fun x => f x - r)
  have pt : (∑ x ∈ K, f x) + (∑ x ∈ K, (r - f x)) =
      (∑ x ∈ K, (f x - r)) + K.card*r := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  omega

theorem bill_bound (h : Apart (plane L) C) (r : ℕ) :
    total (plane L) C ≤ bill L r C.card := by
  obtain ⟨K,s,_,k,sc⟩ := tally h
  have := balance _ _ r (mult L) s
  have := Nat.mul_le_mul_right r k
  rw [total,inside_real,sc,bill]
  omega

theorem bill_tight (h : Apart (plane L) C) {r : ℕ} (pos : 0 < r)
    (high : bill L r C.card ≤ total (plane L) C) :
    plane (heavy L r) ⊆ C.map double.emb ∧ C.map double.emb ⊆ plane (allowed L r) := by
  obtain ⟨K,s,sub,k,sc⟩ := tally h
  have bal := balance _ _ r (mult L) s
  rw [total,inside_real,sc,bill] at high
  have := Nat.mul_le_mul_right r k
  have exactSize : K.card = C.card := by
    by_contra! no
    have := Nat.mul_lt_mul_of_pos_right (show K.card < C.card by omega) pos
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [card_map,plane_card,exactSize])
  rw [← eq]
  constructor
  · apply (map_subset_map (f := emb)).mpr
    intro x hx
    obtain ⟨m,t⟩ := mem_filter.mp hx
    by_contra miss
    have one := single_le_sum (f := fun x => mult L x - r) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨m,miss⟩)
    omega
  · apply (map_subset_map (f := emb)).mpr
    intro x hx
    refine mem_filter.mpr ⟨s hx,?_⟩
    have one := single_le_sum (f := fun x => r - mult L x) (fun _ _ => Nat.zero_le _) hx
    omega

theorem bill_force (h : Apart (plane L) C) {r : ℕ} (pos : 0 < r)
    (high : bill L r C.card ≤ total (plane L) C) (size : (allowed L r).card = C.card) :
    C.map double.emb = plane (allowed L r) :=
  eq_of_subset_of_card_le (bill_tight h pos high).2 (by rw [plane_card,card_map,size])

#print axioms bill_bound
#print axioms bill_tight
end Triangles16.Hand
