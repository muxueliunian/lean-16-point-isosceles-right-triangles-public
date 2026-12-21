import Parity16

/-! Independent checks of the single-centre arguments in §§5 and 6.
Three hits on four points force a full square orbit. Six hits on six
points would pair up three points with no fixed point. -/
namespace VerifyParityOrbits
open Triangles16 Triangles16.Hand Triangles16.Parity Finset
open scoped Classical
noncomputable section

variable {S U V : Cloud} {x a : Point}

private theorem forward (hx : x ∈ V.image (backTurn a)) : quarter a x ∈ V := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [quarter_backTurn]
  exact hy

private theorem backward (hx : x ∈ V.image (quarter a)) : backTurn a x ∈ V := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [backTurn_quarter]
  exact hy

/-- If three rotations land, one point x has both neighbours in V and
the other point of U has at least one. Thus it is opposite x. -/
theorem three_hits (h : Split S U V) (n : S.card = 4) (a : Point)
    (high : 3 ≤ weight U V a) : Fits S Q := by
  have size := h.size
  have le := h.le
  have cap := weight_le U V a
  have u : U.card = 2 := by omega
  have v : V.card = 2 := by omega
  let A := U ∩ V.image (quarter a)
  let B := U ∩ V.image (backTurn a)
  rw [weight_overlap] at high
  change 3 ≤ A.card + B.card at high
  have sub : A ∪ B ⊆ U := union_subset inter_subset_left inter_subset_left
  have upper := card_le_card sub
  have count := card_union_add_card_inter A B
  have pos : (A ∩ B).Nonempty := card_pos.mp (by omega)
  have i : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
  have j : B.card ≤ (A ∪ B).card := card_le_card subset_union_right
  have cover : A ∪ B = U := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨p,hp⟩ := pos
  obtain ⟨l,r⟩ := mem_inter.mp hp
  have px : p ∈ U := (mem_inter.mp l).1
  have posTurn : quarter a p ∈ V := forward (mem_inter.mp r).2
  have negTurn : backTurn a p ∈ V := backward (mem_inter.mp l).2
  have diff : quarter a p ≠ backTurn a p := by
    intro e
    have ne := disjoint_iff_ne.mp h.disj _ px _ posTurn
    have one : center p (quarter a p) = a := center_eq_iff.mpr rfl
    have two : center (quarter a p) p = a := center_eq_iff_back.mpr e.symm
    exact center_ne_swap ne (one.trans two.symm)
  have shape : V = {quarter a p,backTurn a p} :=
    (eq_of_subset_of_card_le
      (show ({quarter a p,backTurn a p} : Cloud) ⊆ V from
        insert_subset posTurn (singleton_subset_iff.mpr negTurn))
      (by rw [v,card_pair diff])).symm
  obtain ⟨q,pq,parts⟩ := pair_with u px
  have qx : q ∈ U := by rw [parts]; simp
  have land : quarter a q ∈ V ∨ backTurn a q ∈ V := by
    rw [← cover] at qx
    rcases mem_union.mp qx with m|m
    · exact .inr (backward (mem_inter.mp m).2)
    · exact .inl (forward (mem_inter.mp m).2)
  simp only [shape,mem_insert,mem_singleton] at land
  have opposite : q = quarter a (quarter a p) := by
    have fi : Function.Injective (quarter a) := Function.LeftInverse.injective (backTurn_quarter a)
    have bi : Function.Injective (backTurn a) := Function.LeftInverse.injective (quarter_backTurn a)
    rcases land with (e|e)|(e|e)
    · exact (pq (fi e.symm)).elim
    · have t := congrArg (backTurn a) e
      rw [backTurn_quarter] at t
      rw [t]
      apply Prod.ext <;> simp only [quarter,backTurn] <;> ring
    · have t := congrArg (quarter a) e
      rwa [quarter_backTurn] at t
    · exact (pq (bi e.symm)).elim
  have left : center p q = backTurn a p := by
    rw [opposite]
    apply Prod.ext <;> simp only [center,quarter,backTurn] <;> ring
  have right : center q p = quarter a p := by
    rw [opposite]
    apply Prod.ext <;> simp only [center,quarter] <;> ring
  rw [← h.union]
  apply square_of_full u v
  rw [parts,pair_total pq,left,right]
  simp [posTurn,negTurn]

theorem nonsquare_four (h : Split S U V) (n : S.card = 4)
    (no : ¬ Fits S Q) (a : Point) : weight U V a ≤ 2 := by
  by_contra! high
  exact no (three_hits h n a (by omega))

private theorem all_forward (high : 2 * U.card ≤ weight U V a) :
    ∀ x ∈ U, quarter a x ∈ V := by
  rw [weight_overlap] at high
  have f := card_le_card (inter_subset_left (s₁ := U) (s₂ := V.image (quarter a)))
  have g := card_le_card (inter_subset_left (s₁ := U) (s₂ := V.image (backTurn a)))
  have eq : U ∩ V.image (backTurn a) = U := eq_of_subset_of_card_le inter_subset_left (by omega)
  intro p hp
  have m : p ∈ U ∩ V.image (backTurn a) := by rw [eq]; exact hp
  exact forward (mem_inter.mp m).2

private theorem no_pairing (size : U.card = 3) (f : Point → Point)
    (inv : ∀ p, f (f p) = p) (closed : ∀ p ∈ U, f p ∈ U)
    (free : ∀ p ∈ U, f p ≠ p) : False := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
  have pair : f p ∈ U.erase p := mem_erase.mpr ⟨free p hp,closed p hp⟩
  let R := (U.erase p).erase (f p)
  have count : R.card = 1 := by
    dsimp only [R]
    rw [card_erase_of_mem pair,card_erase_of_mem hp,size]
  obtain ⟨q,eq⟩ := card_eq_one.mp count
  have hq : q ∈ R := by rw [eq]; simp
  obtain ⟨qf,rest⟩ := mem_erase.mp hq
  obtain ⟨qp,inside⟩ := mem_erase.mp rest
  have mate : f q ∈ R := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,closed q inside⟩⟩
    · intro e
      have t := congrArg f e
      rw [inv,inv] at t
      exact qp t
    · intro e
      have t := congrArg f e
      rw [inv] at t
      exact qf t
  rw [eq,mem_singleton] at mate
  exact free q inside mate

/-- At six hits each class has size three. The half-turn would induce a
fixed-point-free involution of the first class. -/
theorem six (h : Split S U V) (n : S.card = 6) (a : Point) : weight U V a ≤ 5 := by
  by_contra! high
  have size := h.size
  have le := h.le
  have cap := weight_le U V a
  have u : U.card = 3 := by omega
  have v : V.card = 3 := by omega
  have toV := all_forward (U := U) (V := V) (a := a) (by omega)
  have toU := all_forward (U := V) (V := U) (a := a) (by rw [weight_comm]; omega)
  apply no_pairing u (fun p => quarter a (quarter a p))
  · intro p
    apply Prod.ext <;> simp only [quarter] <;> ring
  · intro p hp
    exact toU _ (toV p hp)
  · intro p hp e
    have ne := disjoint_iff_ne.mp h.disj _ hp _ (toV p hp)
    have first : center p (quarter a p) = a := center_eq_iff.mpr rfl
    have second : center (quarter a p) p = a := center_eq_iff.mpr e
    exact center_ne_swap ne (first.trans second.symm)

theorem X_four (h : Split S U V) (n : S.card = 4) (no : ¬ Fits S Q) :
    X U V 1 ≤ 2 := by
  obtain ⟨C,k,t⟩ := X_attained U V 1
  obtain ⟨p,rfl⟩ := card_eq_one.mp k
  rw [← t,mixed,sum_singleton]
  exact nonsquare_four h n no p

theorem X_six (h : Split S U V) (n : S.card = 6) : X U V 1 ≤ 5 := by
  obtain ⟨C,k,t⟩ := X_attained U V 1
  obtain ⟨p,rfl⟩ := card_eq_one.mp k
  rw [← t,mixed,sum_singleton]
  exact VerifyParityOrbits.six h n p

#print axioms three_hits
#print axioms nonsquare_four
#print axioms six
#print axioms X_four
#print axioms X_six
end
end VerifyParityOrbits
