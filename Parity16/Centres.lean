import Hand16.Split
import Hand16.HitsSupport

/-! Section 2. The k heaviest candidate positions can be selected freely.
Multiplication of the chart by 1+i makes any chosen subset of these
positions the other colour class. This connects the manuscript's X_k to
the inductive bounds for actual pairs of colour classes. -/
namespace Triangles16.Parity
open Hand Finset
open scoped Classical
noncomputable section
variable {S U V C : Cloud}

private def Label (g : Colour.Chart S) (p : Point) (z : Z) : Prop :=
  g.X p - g.Y p = (z.1 : ℚ) ∧ g.X p + g.Y p = (z.2 : ℚ)

private theorem pair_label (g : Colour.Chart S) {x y : Point} (hx : x ∈ S)
    (hy : y ∈ S) :
    Label g (center x y) (g.x x - g.y y, g.x y + g.y x) := by
  obtain ⟨a,b⟩ := g.rot (center x y) x
  rw [quarter_center_left,g.fx _ hy,g.fy _ hx] at a
  rw [quarter_center_left,g.fy _ hy,g.fx _ hx] at b
  simp only [Label,Int.cast_sub,Int.cast_add]
  constructor <;> linarith

private theorem label_unique {g : Colour.Chart S} {p : Point} {x y : Z}
    (a : Label g p x) (b : Label g p y) : x = y :=
  Prod.ext (Int.cast_injective (a.1.symm.trans b.1))
    (Int.cast_injective (a.2.symm.trans b.2))

private theorem odd_label (h : Split S U V) (g : Colour.Chart S)
    (d : ∀ x ∈ U, ∀ y ∈ V, g.col x ≠ g.col y)
    {p : Point} (hp : p ∈ candidates U V) :
    ∃ z : Z, Label g p z ∧ (z.1 + z.2) % 2 = 1 := by
  rcases mem_union.mp hp with a|a
  · obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp a
    obtain ⟨hx,hy⟩ := mem_product.mp m
    refine ⟨_,pair_label g (h.sub_left hx) (h.sub_right hy),?_⟩
    have t := d x hx y hy
    simp only [Colour.Chart.col,ne_eq,decide_eq_decide] at t
    dsimp
    omega
  obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp a
  obtain ⟨hx,hy⟩ := mem_product.mp m
  refine ⟨_,pair_label g (h.sub_right hx) (h.sub_left hy),?_⟩
  have t := d y hy x hx
  simp only [Colour.Chart.col,ne_eq,decide_eq_decide] at t
  dsimp
  omega

private theorem even_label (g : Colour.Chart S) {p : Point} (hp : p ∈ S) :
    Label g p (g.x p - g.y p, g.x p + g.y p) := by
  simp [Label,g.fx _ hp,g.fy _ hp]

theorem selected_side (h : Split S U V) (sub : C ⊆ candidates U V) :
    Side S C := by
  obtain ⟨g,d⟩ := h.labels
  have odd (p) (hp : p ∈ C) := odd_label h g d (sub hp)
  have exists_label (p : Point) : ∃ z : Z, p ∈ S ∪ C → Label g p z := by
    by_cases a : p ∈ S
    · exact ⟨_,fun _ => even_label g a⟩
    by_cases b : p ∈ C
    · obtain ⟨z,u,_⟩ := odd p b
      exact ⟨z,fun _ => u⟩
    exact ⟨(0,0),by simp [a,b]⟩
  let z (p) := (exists_label p).choose
  have ok (p) : p ∈ S ∪ C → Label g p (z p) := (exists_label p).choose_spec
  let f : Colour.Chart (S ∪ C) := {
    X := fun p => g.X p - g.Y p
    Y := fun p => g.X p + g.Y p
    x := fun p => (z p).1
    y := fun p => (z p).2
    rot := fun a b => by
      obtain ⟨e,t⟩ := g.rot a b
      rw [e,t]
      constructor <;> ring
    fx := fun p hp => (ok p hp).1
    fy := fun p hp => (ok p hp).2 }
  have diff (p) (hp : p ∈ S) (q) (hq : q ∈ C) : f.col p ≠ f.col q := by
    obtain ⟨w,u,v⟩ := odd q hq
    have a := label_unique (ok p (mem_union_left _ hp)) (even_label g hp)
    have b := label_unique (ok q (mem_union_right _ hq)) u
    simp only [Colour.Chart.col,f,ne_eq,decide_eq_decide,a,b]
    omega
  have apart : Disjoint S C := disjoint_left.mpr fun p hp hc => diff p hp p hc rfl
  have non : S.Nonempty := h.left.mono h.sub_left
  rcases C.eq_empty_or_nonempty with zc|c
  · exact .inl zc
  refine .inr ⟨S ∪ C,?_⟩
  rcases le_total S.card C.card with a|a
  · exact .inl ⟨apart,rfl,non,c,a,f,diff⟩
  exact .inr ⟨apart.symm,union_comm _ _,c,non,a,f,fun p hp q hq => (diff q hq p hp).symm⟩

private theorem pair_odd (g : Colour.Chart S) {x y : Point} (hx : x ∈ S) (hy : y ∈ S)
    {z : Z} (a : Label g (center x y) z) (b : (z.1 + z.2) % 2 = 1) :
    g.col x ≠ g.col y := by
  rw [label_unique a (pair_label g hx hy)] at b
  simp only [Colour.Chart.col, ne_eq, decide_eq_decide]
  dsimp at b
  omega

theorem selected_gain (h : Split S U V) (sub : C ⊆ candidates U V) :
    gain S C = mixed U V C := by
  obtain ⟨g,d⟩ := h.labels
  apply gain_cross h
  intro a ha x hx y hy t
  obtain ⟨z,u,v⟩ := odd_label h g d (sub ha)
  have diff : g.col x ≠ g.col y := by
    rcases apex_quarter t with e|e
    · rw [← center_eq_iff.mpr e] at u
      exact pair_odd g hx hy u v
    rw [← center_eq_iff.mpr e] at u
    exact (pair_odd g hy hx u v).symm
  have same {a b c : Bool} (i : a ≠ c) (j : b ≠ c) : a = b := by
    cases a <;> cases b <;> cases c <;> simp_all
  rcases h.cover hx with p|p <;> rcases h.cover hy with q|q
  · obtain ⟨b,hb⟩ := h.right
    have i := d x p b hb
    have j := d y q b hb
    exact (diff (same i j)).elim
  · exact .inl ⟨p,q⟩
  · exact .inr ⟨p,q⟩
  obtain ⟨b,hb⟩ := h.left
  have i := d b hb x p
  have j := d b hb y q
  exact (diff (same i.symm j.symm)).elim

/-- Choose at most k distinct positive-weight positions. Omitting slots
of weight zero is equivalent to padding with zeros. -/
def X (U V : Cloud) (k : ℕ) : ℕ :=
  ((candidates U V).powerset.filter fun C => C.card ≤ k).sup (mixed U V)

theorem mixed_le_X (U V C : Cloud) : mixed U V C ≤ X U V C.card := by
  let A := C ∩ candidates U V
  have e : mixed U V C = mixed U V A := by
    symm
    apply sum_subset inter_subset_left
    intro p hp no
    by_contra! ne
    exact no (mem_inter.mpr ⟨hp,mem_candidates.mpr (Nat.pos_of_ne_zero ne)⟩)
  rw [e]
  exact le_sup (f := mixed U V)
    (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,card_le_card inter_subset_left⟩)

theorem X_sharp (U V : Cloud) (k : ℕ) :
    ∃ C ⊆ candidates U V, C.card ≤ k ∧ X U V k = mixed U V C := by
  let K := (candidates U V).powerset.filter fun C => C.card ≤ k
  have h : K.Nonempty := ⟨∅,by simp [K]⟩
  obtain ⟨C,hC,e⟩ := exists_mem_eq_sup K h (mixed U V)
  exact ⟨C,mem_powerset.mp (mem_filter.mp hC).1,(mem_filter.mp hC).2,e⟩

theorem cap_mono {n j k : ℕ} (hn : n ≤ 15) (le : j ≤ k) (hi : n+k ≤ 16) :
    cap n j ≤ cap n k := by
  have step : ∀ i t : Fin 16, cap i.val t.val ≤ cap i.val (t.val+1) := by decide +kernel
  induction k, le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (step ⟨n,by omega⟩ ⟨k,by omega⟩)

theorem score_add_X (small : Small) (h : Split S U V) (k : ℕ)
    (hn : S.card ≤ 15) (hi : S.card + k ≤ 16) :
    score S + X U V k ≤ cap S.card k := by
  obtain ⟨C,sub,sz,eq⟩ := X_sharp U V k
  have pos := card_pos.mpr (h.left.mono h.sub_left)
  rw [eq,← selected_gain h sub]
  exact (table_of_small small _ _ pos hn (by omega : S.card + C.card ≤ 16)
    S C (selected_side h sub) rfl rfl).trans (cap_mono hn sz hi)

#print axioms score_add_X
end
end Triangles16.Parity
