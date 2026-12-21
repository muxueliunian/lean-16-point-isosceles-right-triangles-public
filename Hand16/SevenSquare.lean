import Hand16.Force
import Hand16.LaterExamples
import Hand16.Tiny
import Hand16.Support

/-! The square in the high-scoring branches of §6. One hit beyond four
forces the centre of the square when there are at most four outside points. -/
namespace Triangles16.Hand
open Finset
namespace MidSquare
variable {S C U V : Cloud}

/-- Take all four rotations of the displayed set of points, with a
common denominator to allow for the doubled coordinates of the centres. -/
def turns (d : ℤ) : List Motion :=
  [⟨1,0,0,0,false,d⟩, ⟨0,1,0,0,false,d⟩, ⟨-1,0,0,0,false,d⟩, ⟨0,-1,0,0,false,d⟩]

def rotates (d : ℤ) (L R : Shape) : Bool :=
  (turns d).any fun m => m.matchesShape L R

theorem matched {d : ℤ} {L R : Shape} (h : rotates d L R = true) : Fits (plane L) R := by
  obtain ⟨m,_,ok⟩ := List.any_eq_true.mp h
  exact Motion.sound ok

theorem origin (s : Apart (plane Q) C) (size : C.card ≤ 4) (hi : 9 ≤ total (plane Q) C) :
    emb (0,0) ∈ C := by
  have lone : ∀ z ∈ locations Q, z ≠ (0,0) → mult Q z ≤ 1 := by decide +kernel
  have h : score (plane Q) = 4 := by rw [inside_real]; decide +kernel
  obtain ⟨K,sub,mem,k,count⟩ := tally s
  by_contra miss
  have no (z) (hz : z ∈ K) : z ≠ (0,0) := by
    rintro rfl
    have m := mem (emb_mem.mpr hz)
    have hit : double.emb (emb (0,0)) ∈ C.map double.emb := by
      rw [double_emb]
      exact m
    exact miss ((mem_map' double.emb).mp hit)
  have cut : (∑ z ∈ K, mult Q z) ≤ K.card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun z hz => lone z (sub hz) (no z hz)
  rw [total,h,count] at hi
  omega

/-- If an external pair has both centres in the square then its endpoints
belong to the five positions allowed by the square. -/
private theorem inverse_hit {x y : Point} (e : SimMap) (ne : x ≠ y) (out : e.emb x ∉ plane Q)
    (p : e.emb (center x y) ∈ plane Q) (q : e.emb (center y x) ∈ plane Q) :
    double.emb (e.emb x) ∈ plane (allowed Q 1) := by
  have cover : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → mid u v ∈ allowed Q 1 ∨ mid u v ∈ twice Q := by decide +kernel
  have both {a b : Point} (ma : a ∈ plane Q) (mb : b ∈ plane Q) (diff : a ≠ b)
      (miss : center a b ∉ plane Q) :
      double.emb (center a b) ∈ plane (allowed Q 1) := by
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ma
    obtain ⟨v,hv,rfl⟩ := mem_map.mp mb
    rw [double_center,emb_mem]
    refine (cover u hu v hv (fun eq => diff (congrArg emb eq))).resolve_right ?_
    intro bad
    apply miss
    rw [← mem_map' double.emb, double_plane,double_center,emb_mem]
    exact bad
  have diff := center_ne_swap (e.emb.injective.ne ne)
  rcases mapped_centers e ne with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a] at p
    rw [b] at q
    simpa only [center_diagonal] using both q p diff.symm (by simpa only [center_diagonal] using out)
  · rw [a] at p
    rw [b] at q
    simpa only [center_diagonal] using both p q diff.symm (by simpa only [center_diagonal] using out)

private theorem triple_ends (s : Side C U) (n : C.card = 3) (hi : 5 ≤ total C U)
    (e : SimMap) (eq : U.map e.emb = plane Q) :
    (C.map e.emb).map double.emb ⊆ plane (allowed Q 1) := by
  obtain ⟨A,B,h,g⟩ := s.decompose (by omega)
  have pos := card_pos.mpr h.left
  have sz := h.size
  have le := h.le
  have score3 := score_at_most_triples C
  rw [n] at score3
  change score C ≤ 1 at score3
  have u : A.card = 1 := by omega
  have v : B.card = 2 := by omega
  have full : candidates A B ⊆ U := by
    apply (mixed_eq_all_iff _ _ _).mp
    have t := mixed_le_pairs A B U
    rw [u,v] at t ⊢
    rw [total,g] at hi
    omega
  have hits {a b : Point} (ha : a ∈ A) (hb : b ∈ B) :
      e.emb (center a b) ∈ plane Q ∧ e.emb (center b a) ∈ plane Q := by
    rw [← eq,mem_map',mem_map']
    exact ⟨full (mem_union_left _ (mem_image.mpr ⟨(a,b), mk_mem_product ha hb,rfl⟩)),
      full (mem_union_right _ (mem_image.mpr ⟨(b,a), mk_mem_product hb ha,rfl⟩))⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  have out : e.emb x ∉ plane Q := by
    rw [← eq, mem_map']
    exact disjoint_left.mp s.apart.1 hx
  rcases h.cover hx with l|r
  · obtain ⟨y,hy⟩ := h.right
    exact inverse_hit e (disjoint_iff_ne.mp h.disj _ l _ hy) out (hits l hy).1 (hits l hy).2
  · obtain ⟨y,hy⟩ := h.left
    exact inverse_hit e (disjoint_iff_ne.mp h.disj.symm _ r _ hy) out (hits hy r).2 (hits hy r).1

set_option maxHeartbeats 2000000 in
private theorem triple_shape (cv : C.card = 3)
    (low : emb (0,0) ∈ C)
    (high : C.map double.emb ⊆ plane (allowed Q 1)) :
    Fits (plane Q ∪ C) P7 ∨ Fits (plane Q ∪ C) L7 := by
  classical
  let K := (allowed Q 1).filter fun z => emb z ∈ C.map double.emb
  have eq : C.map double.emb = plane K := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩ := mem_map.mp (high hx)
      exact emb_mem.mpr (mem_filter.mpr ⟨hw,hx⟩)
    intro hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hw).2
  have size := congrArg card eq
  rw [card_map,cv,plane_card] at size
  have pos : emb (0,0) ∈ C.map double.emb := by
    have := mem_map_of_mem double.emb low
    rw [double_emb] at this
    exact this
  rw [eq,emb_mem] at pos
  have heavySub : heavy Q 1 ⊆ K := by
    rw [show heavy Q 1 = {(0,0)} by decide +kernel,singleton_subset_iff]
    exact pos
  have sel : K ∈ selections Q 1 3 :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,size.symm⟩,heavySub⟩
  have all : ∀ J ∈ selections Q 1 3,
      rotates 2 (twice Q ∪ J) P7 = true ∨ rotates 2 (twice Q ∪ J) L7 = true := by
    decide +kernel
  rw [← fits_map double,← fits_map double (plane Q ∪ C) L7,map_union,double_plane,
    eq,← plane_union]
  exact (all _ sel).imp matched matched

/-- The two remaining corners are either adjacent or opposite. -/
theorem seven_shapes (h : Split S U V) (u : U.card = 3) (v : V.card = 4)
    (hi : 14 ≤ score S) : Fits S P7 ∨ Fits S L7 := by
  rw [h.score_eq] at hi
  have t : total U V ≤ 5 := tiny 3 4 (by decide) (by decide) (by decide) _ _ h.side_left u v
  have high : 9 ≤ total V U := by omega
  have sq : Fits V Q := by
    by_contra no
    have b := nonsquare h.side_right v no (by omega)
    rw [u] at b
    exact (by decide : ¬ 9 ≤ 8) (high.trans b)
  obtain ⟨e,eq⟩ := sq
  have ap := h.apart_right.map e
  rw [eq] at ap
  have k : (U.map e.emb).card = 3 := by rw [card_map,u]
  have originU := origin ap (by omega) (by rw [← eq,total_map]; exact high)
  have sub : (U.map e.emb).map double.emb ⊆ plane (allowed Q 1) := by
    by_cases strong : 10 ≤ total V U
    · refine (bill_tight ap (r := 1) (by decide) ?_).2
      rw [k,← eq,total_map]
      exact (by decide +kernel : bill Q 1 3 ≤ 10).trans strong
    exact triple_ends h.side_left u (by omega) e eq
  have united : S.map e.emb = plane Q ∪ U.map e.emb := by
    rw [← h.union,map_union,eq,union_comm]
  rw [← fits_map e,← fits_map e S L7,united]
  exact triple_shape k originU sub

#print axioms origin
#print axioms seven_shapes
end MidSquare
end Triangles16.Hand
