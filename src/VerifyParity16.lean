import Parity16

/-! Independent formulation of the problem. All triples are unordered
three-element subsets. Squared side lengths are d, d, 2d with d > 0.
Only the proof below the definitions uses the eight-page proof. -/
namespace VerifyParity16
open scoped Classical

abbrev Plane := ℝ × ℝ

noncomputable def dist2 (x y : Plane) : ℝ :=
  (x.1-y.1)^2 + (x.2-y.2)^2

def isTriangle (T : Finset Plane) : Prop :=
  ∃ x y z : Plane, T = {x,y,z} ∧ ∃ d : ℝ, 0 < d ∧
    dist2 x y = d ∧ dist2 x z = d ∧ dist2 y z = 2*d

noncomputable def count (S : Finset Plane) :=
  ((S.powersetCard 3).filter isTriangle).card

def pattern (z : Plane) : Prop :=
  ∃ x y : ℤ, z = ((x : ℝ),(y : ℝ)) ∧
    |x| + |y| ∈ ({0,1,3} : Finset ℤ) ∧ (x,y) ≠ (0,3)

def mapsOnto (S : Finset Plane) (target : Plane → Prop) : Prop :=
  ∃ f : Plane → Plane, Function.Bijective f ∧ ∃ k : ℝ, 0 < k ∧
    (∀ x y, dist2 (f x) (f y) = k * dist2 x y) ∧
    ∀ z, (∃ x ∈ S, f x = z) ↔ target z

open Triangles16 Triangles16.Hand Triangles16.Parity

private theorem same (S : Finset Plane) : count S = (faces S).card := by
  unfold count faces
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro T hT
  have n := (Finset.mem_powersetCard.mp hT).2
  constructor
  · rintro ⟨x,y,z,h,d,pos,a,b,c⟩
    refine ⟨n,x,y,z,h,show 0 < dist2 x y from a.symm ▸ pos,a.trans b.symm,?_⟩
    unfold dist2 at a b c
    linarith only [a,b,c]
  · rintro ⟨_,x,y,z,h,pos,eq,orth⟩
    refine ⟨x,y,z,h,dist2 x y,pos,rfl,eq.symm,?_⟩
    unfold dist2
    unfold squaredDist at eq
    linarith only [eq,orth]

private theorem equiv_map (S T : Finset Plane) :
    (∃ e : SimMap, S.map e.emb = T) ↔ mapsOnto S (fun z => z ∈ T) := by
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨g,_,r⟩ := e.exists_inverse
    exact ⟨e.emb,⟨e.emb.injective,fun p => ⟨g.emb p,r p⟩⟩,e.scale,e.pos,e.dist,
      fun _ => Finset.mem_map.symm⟩
  rintro ⟨f,hf,k,hk,d,m⟩
  let e : SimMap := ⟨⟨f,hf.1⟩,k,hk,d⟩
  refine ⟨e,?_⟩
  ext p
  rw [Finset.mem_map]
  exact m p

theorem result :
    (∃ S : Finset Plane, S.card = 16 ∧ count S = 97 ∧ (∀ z, z ∈ S ↔ pattern z)) ∧
    (∀ S : Finset Plane, S.card = 16 →
      count S ≤ 97 ∧ (count S = 97 ↔ mapsOnto S pattern)) ∧
    (∀ S T : Finset Plane, S.card = 16 → T.card = 16 → count S = 97 → count T = 97 →
      mapsOnto S (fun z => z ∈ T)) := by
  have shape : (fun z => z ∈ W) = pattern := funext fun z => propext (W_formula z)
  refine ⟨⟨W,W_card,(same W).trans Profiles.figure.2,W_formula⟩,?_,?_⟩
  · intro S n
    rw [same,← shape,← equiv_map]
    exact ⟨upper_sixteen S n,classify S n⟩
  intro S T n m a b
  rw [same] at a b
  exact (equiv_map S T).mp (similar_extremizers n m a b)

end VerifyParity16

example : Triangles16.Conjecture ∧ Triangles16.Hand.Unique :=
  Triangles16.Parity.maximum_sixteen_unique

#check Triangles16.Parity.maximum_sixteen_unique
#check Triangles16.Parity.classify
#check VerifyParity16.result
#print axioms Triangles16.Hand.W_formula
#print axioms Triangles16.Hand.Split.child_left
#print axioms Triangles16.Hand.Split.child_right
#print axioms Triangles16.Hand.score_eq
#print axioms Triangles16.Hand.gain_cross
#print axioms Triangles16.Hand.mixed_le_square
#print axioms Triangles16.Hand.pair_deficit
#print axioms Triangles16.Hand.mixed_loss
#print axioms Triangles16.Hand.mixed_three
#print axioms Triangles16.Hand.support22
#print axioms Triangles16.Hand.support_three_three
#print axioms Triangles16.Hand.support_three_four
#print axioms Triangles16.Hand.support_three_five
#print axioms Triangles16.Hand.nonsquare_all
#print axioms Triangles16.Hand.five
#print axioms Triangles16.Hand.six
#print axioms Triangles16.Hand.seven_from
#print axioms Triangles16.Hand.ninth
#print axioms Triangles16.Parity.coset
#print axioms Triangles16.Parity.half_difference
#print axioms Triangles16.Parity.triple_example
#print axioms Triangles16.Parity.seven_example
#print axioms Triangles16.Parity.shift_parity
#print axioms Triangles16.Parity.twelve_example
#print axioms Triangles16.Parity.filled
#print axioms Triangles16.Parity.free_cross
#print axioms Triangles16.Parity.free_five
#print axioms Triangles16.Parity.free_six
#print axioms Triangles16.Parity.free_six_seven
#print axioms Triangles16.Parity.free_seven
#print axioms Triangles16.Parity.Profiles.weight_eq
#print axioms Triangles16.Parity.Profiles.weight_pos
#print axioms Triangles16.Parity.Profiles.all
#print axioms Triangles16.Parity.Profiles.point_counts
#print axioms Triangles16.Parity.Profiles.only_miss
#print axioms Triangles16.Parity.Profiles.row_totals
#print axioms Triangles16.Parity.Profiles.figure
#print axioms Triangles16.Parity.lower
#print axioms Triangles16.Parity.Power.avoid_roots
#print axioms Triangles16.Parity.Power.read_coeff
#print axioms Triangles16.Parity.avoid_by_powers
#print axioms Triangles16.Parity.integer_projection
#print axioms Triangles16.Parity.score_projection
#print axioms Triangles16.Parity.lift_diamond
#print axioms Triangles16.Parity.reduce_to_lattice
#print axioms Triangles16.Parity.normalize
#print axioms Triangles16.Parity.primitive_split
#print axioms Triangles16.Parity.Intrinsic.divisor_odd
#print axioms Triangles16.Parity.Intrinsic.entry_parity
#print axioms Triangles16.Parity.Intrinsic.normalized
#print axioms Triangles16.Parity.Intrinsic.partition
#print axioms Triangles16.Parity.selected_side
#print axioms Triangles16.Parity.selected_gain
#print axioms Triangles16.Parity.X_sharp
#print axioms Triangles16.Parity.mixed_le_X
#print axioms Triangles16.Parity.X_attained
#print axioms Triangles16.Parity.cutoff
#print axioms Triangles16.Parity.eq3
#print axioms Triangles16.Parity.ceiling
#print axioms Triangles16.Parity.eq5
#print axioms Triangles16.Parity.eq6_three
#print axioms Triangles16.Parity.eq6_four
#print axioms Triangles16.Parity.omitted
#print axioms Triangles16.Parity.Star.full_rectangle
#print axioms Triangles16.Parity.Star.matching_star
#print axioms Triangles16.Parity.Star.spokes
#print axioms Triangles16.Parity.mixed_four
#print axioms Triangles16.Parity.numerator_eq_total
#print axioms Triangles16.Parity.total_card
#print axioms Triangles16.Parity.collinear_candidates
#print axioms Triangles16.Parity.collinear_nine
#print axioms Triangles16.Parity.Square.nine
#print axioms Triangles16.Parity.Square.coincide
#print axioms Triangles16.Parity.support44
#print axioms Triangles16.Parity.eight
#print axioms Triangles16.Parity.small
#print axioms Triangles16.Parity.free_bounds
#print axioms Triangles16.Parity.split_bound
#print axioms Triangles16.Parity.recurrence
#print axioms Triangles16.Parity.last_columns
#print axioms Triangles16.Parity.displayed_rows
#print axioms Triangles16.Parity.three_thirteen
#print axioms Triangles16.Parity.five_union
#print axioms Triangles16.Parity.six_union
#print axioms Triangles16.Parity.Overlap.mult_spot
#print axioms Triangles16.Parity.Overlap.columns
#print axioms Triangles16.Parity.Overlap.rows
#print axioms Triangles16.Parity.Overlap.M_central
#print axioms Triangles16.Parity.Overlap.N_central
#print axioms Triangles16.Parity.Overlap.N_translation
#print axioms Triangles16.Parity.Overlap.change_one
#print axioms Triangles16.Parity.Overlap.M_translation
#print axioms Triangles16.Parity.M12_bound
#print axioms Triangles16.Parity.N12_bound
#print axioms Triangles16.Parity.N12_forced
#print axioms Triangles16.Parity.N12_collinear
#print axioms Triangles16.Parity.N12_tight
#print axioms Triangles16.Parity.exclude_twelve
#print axioms Triangles16.Parity.four_twelve
#print axioms Triangles16.Parity.Midpoint.pair_sum
#print axioms Triangles16.Parity.Midpoint.three_pairs
#print axioms Triangles16.Parity.Midpoint.leftover_unique
#print axioms Triangles16.Parity.Midpoint.centre
#print axioms Triangles16.Parity.Midpoint.normalize_seven
#print axioms Triangles16.Parity.Midpoint.normalize_eight
#print axioms Triangles16.Parity.close_seven
#print axioms Triangles16.Parity.one_fifteen
#print axioms Triangles16.Parity.primitive_case
#print axioms Triangles16.Parity.lattice_case
#print axioms Triangles16.Parity.at_least
#print axioms Triangles16.Parity.maximum_sixteen_unique
#print axioms Triangles16.Parity.upper_sixteen
#print axioms Triangles16.Parity.classify
#print axioms Triangles16.Parity.similar_extremizers
#print axioms VerifyParity16.result
