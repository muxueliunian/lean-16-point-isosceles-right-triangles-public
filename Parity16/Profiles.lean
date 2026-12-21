import Hand16.Shapes

/-! The profile table of §4 and the right-angle counts in the opening figure.
We use ordered pairs of opposite primitive colours, keeping the points
themselves in their displayed coordinates. Positions are recorded doubled. -/
namespace Triangles16.Parity.Profiles
open Triangles16.Hand Finset

/-- A translation followed by division by 1+i when the shape is monochrome.
No shape in this table needs a second division. -/
def label (o : Option Z) (p : Z) : Z :=
  match o with
  | none => p
  | some a =>
    let z := p - a
    ((z.1 + z.2) / 2, (z.2 - z.1) / 2)

def even (p : Z) : Prop := (p.1 + p.2) % 2 = 0
instance (p : Z) : Decidable (even p) := inferInstanceAs (Decidable ((p.1 + p.2) % 2 = 0))

def left (L : Shape) (o : Option Z) := L.filter fun p => even (label o p)
def right (L : Shape) (o : Option Z) := L.filter fun p => ¬ even (label o p)

/-- A division must start at a point of the shape and be exact on every
translated point. Multiplication by 1+i recovers the original difference. -/
def valid (L : Shape) (o : Option Z) : Prop :=
  (left L o).Nonempty ∧ (right L o).Nonempty ∧
  match o with
  | none => True
  | some a => a ∈ L ∧ ∀ p ∈ L, even (p-a) ∧
    p-a = ((label o p).1 - (label o p).2, (label o p).1 + (label o p).2)

def out (U V : Shape) := (U ×ˢ V).image fun p => mid p.1 p.2
def positions (U V : Shape) := out U V ∪ out V U
def hits (U V : Shape) (z : Z) :=
  ((U ×ˢ V).filter fun p => mid p.1 p.2 = z).card
def multiplicity (U V : Shape) (z : Z) := hits U V z + hits V U z
def profile (U V : Shape) : Multiset ℕ := (positions U V).val.map (multiplicity U V)

/-- Every entry is an exact multiplicity. Order within a row is immaterial. -/
def row (L : Shape) (o : Option Z) (t : ℕ) (weights : List ℕ) : Prop :=
  valid L o ∧ (faces (plane L)).card = t ∧ profile (left L o) (right L o) = ↑weights

open scoped Classical in
private theorem real_hits (U V : Shape) {a : Point} {z : Z}
    (ha : double.emb a = emb z) :
    ((plane U ×ˢ plane V).filter fun p => center p.1 p.2 = a).card = hits U V z := by
  have test (x y : Z) : center (emb x) (emb y) = a ↔ mid x y = z := by
    rw [← double.emb.injective.eq_iff,double_center,ha,emb.injective.eq_iff]
  symm
  unfold hits
  refine card_bij (fun p _ => (emb p.1,emb p.2)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mk_mem_product (emb_mem.mpr hx) (emb_mem.mpr hy),(test x y).mpr e⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    exact Prod.ext (emb.injective (congrArg Prod.fst e)) (emb.injective (congrArg Prod.snd e))
  · rintro ⟨x,y⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp m
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact ⟨(u,v),mem_filter.mpr ⟨mk_mem_product hu hv,(test u v).mp e⟩,rfl⟩

/-- The integer tally recovers the geometric weight at a centre a. -/
theorem weight_eq (U V : Shape) {a : Point} {z : Z}
    (ha : double.emb a = emb z) :
    weight (plane U) (plane V) a = multiplicity U V z := by
  unfold weight multiplicity
  rw [real_hits U V ha,real_hits V U ha]

open scoped Classical in
private theorem real_pos (U V : Shape) (a : Point) :
    0 < ((plane U ×ˢ plane V).filter fun p => center p.1 p.2 = a).card ↔
      double.emb a ∈ plane (out U V) := by
  rw [card_pos]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp m
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    rw [← e,double_center]
    exact emb_mem.mpr (mem_image.mpr ⟨(u,v),mk_mem_product hu hv,rfl⟩)
  intro h
  obtain ⟨z,hz,eq⟩ := mem_map.mp h
  obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp m
  refine ⟨(emb x,emb y),mem_filter.mpr ⟨mk_mem_product (emb_mem.mpr hx) (emb_mem.mpr hy),?_⟩⟩
  exact double.emb.injective ((double_center x y).trans eq)

/-- The profile counts every positive-weight real centre, once per centre. -/
theorem weight_pos (U V : Shape) (a : Point) :
    0 < weight (plane U) (plane V) a ↔ double.emb a ∈ plane (positions U V) := by
  rw [weight,positions,plane_union,mem_union,← real_pos,← real_pos]
  omega

set_option maxHeartbeats 5000000

private theorem square : row Q (some (1,0)) 4 [4,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem threeHit : row tee none 3 [2,2,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem twoHit : row zig (some (1,0)) 2 [2,2,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem five : row P5 (some (1,0)) 6 [4,2,2,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem sixCross : row Q6 none 11 [4,3,3,2,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem six : row P6 (some (0,0)) 10 [4,4,2,2,2,2,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem seven : row P7 none 15 [5,5,3,3,2,2,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem sevenOpposite : row L7 none 14 [4,4,4,4,1,1,1,1,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem eight : row B8 none 20 [6,6,3,3,3,3,2,2,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem eightCorners : row D8 none 20 [6,5,5,4,2,2,2,2,1,1,1,1] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

private theorem nine : row N9 none 28 [6,6,6,6,2,2,2,2,2,2,2,2] := by
  rw [row,← score_eq,inside_real,valid]
  decide +kernel

/-- All eleven rows of §4. The optional point, where present, is the
origin for the one division needed to obtain both colours. -/
theorem all :
    row Q (some (1,0)) 4 [4,1,1,1,1] ∧
    row tee none 3 [2,2,1,1] ∧
    row zig (some (1,0)) 2 [2,2,1,1,1,1] ∧
    row P5 (some (1,0)) 6 [4,2,2,1,1,1,1] ∧
    row Q6 none 11 [4,3,3,2,1,1,1,1] ∧
    row P6 (some (0,0)) 10 [4,4,2,2,2,2,1,1] ∧
    row P7 none 15 [5,5,3,3,2,2,1,1,1,1] ∧
    row L7 none 14 [4,4,4,4,1,1,1,1,1,1,1,1] ∧
    row B8 none 20 [6,6,3,3,3,3,2,2,1,1,1,1] ∧
    row D8 none 20 [6,5,5,4,2,2,2,2,1,1,1,1] ∧
    row N9 none 28 [6,6,6,6,2,2,2,2,2,2,2,2] :=
  ⟨square,threeHit,twoHit,five,sixCross,six,seven,sevenOpposite,eight,eightCorners,nine⟩

#print axioms weight_eq
#print axioms weight_pos
#print axioms all

/-- The label in the first figure, calculated by one anticlockwise turn
from every point other than the centre. -/
def degree (L : Shape) (p : Z) : ℕ :=
  (L.filter fun x => x ≠ p ∧ arc p x ∈ L).card

theorem degree_eq (L : Shape) (p : Z) : degree L p = gain (plane L) {emb p} := by
  unfold degree gain
  refine card_bij (fun x _ => (emb x,emb (arc p x))) ?_ ?_ ?_
  · intro x h
    obtain ⟨m,ne,t⟩ := mem_filter.mp h
    have d : x ≠ arc p x := by
      intro e
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      simp only [arc] at a b
      exact ne (Prod.ext (by omega) (by omega))
    exact mem_edges.mpr ⟨emb_mem.mpr m,emb_mem.mpr t,emb.injective.ne d,
      mem_singleton.mpr (center_eq_iff.mpr (arc_real p x).symm)⟩
  · intro x _ y _ e
    exact emb.injective (congrArg Prod.fst e)
  · rintro ⟨x,y⟩ h
    obtain ⟨mx,my,ne,r⟩ := mem_edges.mp h
    obtain ⟨q,hq,rfl⟩ := mem_map.mp mx
    have eq : emb (arc p q) = y := (arc_real p q).trans (center_eq_iff.mp (mem_singleton.mp r))
    rw [← eq] at my
    refine ⟨q,mem_filter.mpr ⟨hq,?_,emb_mem.mp my⟩,Prod.ext rfl eq⟩
    rintro rfl
    have fix : arc q q = q := by ext <;> simp [arc]
    exact ne (by rwa [fix] at eq)

open scoped Classical in
theorem sum_degrees (L : Shape) : (∑ p ∈ L, degree L p) = (faces (plane L)).card := by
  have part (P : Cloud) {p : Point} (hp : p ∈ P) :
      (edges P P).filter (fun e => center e.1 e.2 = p) = edges P {p} := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_edges,mem_edges,mem_singleton]
    constructor
    · rintro ⟨⟨a,b,c,_⟩,d⟩
      exact ⟨a,b,c,d⟩
    · rintro ⟨a,b,c,d⟩
      exact ⟨⟨a,b,c,d.symm ▸ hp⟩,d⟩
  have s (P : Cloud) : (∑ p ∈ P, gain P {p}) = score P := by
    have t := sum_card_fiberwise_eq_card_filter (edges P P) P (fun e => center e.1 e.2)
    rw [filter_eq_self.mpr (by
      rintro ⟨x,y⟩ h
      exact (mem_edges.mp h).2.2.2)] at t
    exact (sum_congr rfl (fun p hp => congrArg Finset.card (part P hp).symm)).trans t
  rw [← score_eq,← s]
  unfold plane
  rw [sum_map]
  exact sum_congr rfl fun p _ => degree_eq L p

/-- Labels in the printed figure, from the top row downwards. -/
def labels : Finset (Z × ℕ) :=
  {((-1,2),4),((1,2),4),
   ((-2,1),4),((0,1),9),((2,1),4),
   ((-3,0),2),((-1,0),10),((0,0),14),((1,0),10),((3,0),2),
   ((-2,-1),5),((0,-1),11),((2,-1),5),
   ((-1,-2),5),((1,-2),5),
   ((0,-3),3)}

theorem point_counts : diamond.image (fun p => (p, degree diamond p)) = labels := by
  decide +kernel

theorem only_miss :
    (diamond.filter fun p => p ≠ (0,0) ∧ arc (0,0) p ∉ diamond) = {(3,0)} := by
  decide +kernel

def row_sum (y : ℤ) : ℕ := ∑ p ∈ diamond.filter (fun p => p.2 = y), degree diamond p

theorem row_totals :
    [2,1,0,-1,-2,-3].map row_sum = [8,17,38,21,10,3] := by decide +kernel

/-- Summing the vertex labels row by row counts every triangle of W. -/
theorem figure : (faces W).card = 8+17+38+21+10+3 ∧ (faces W).card = 97 := by
  rw [W,← sum_degrees]
  have rows : (∑ p ∈ diamond, degree diamond p) = ([2,1,0,-1,-2,-3].map row_sum).sum := by
    decide +kernel
  rw [rows,row_totals]
  decide +kernel

#print axioms degree_eq
#print axioms sum_degrees
#print axioms point_counts
#print axioms only_miss
#print axioms row_totals
#print axioms figure

end Triangles16.Parity.Profiles
