import Hand16.Midpoint

/-! Section 8. Recover the centre by summing the three pairs of opposite
points in P7. The single leftover vertex is determined modulo three. -/
namespace Triangles16.Parity
open Triangles16.Hand Finset

namespace Midpoint
open Triangles16.Hand.Midpoint

/-- Removing a pair of opposite points preserves the fixed-point-free
involution. Each pair contributes its common sum m. -/
theorem pair_sum (m : Z) (S : Shape)
    (h : ∀ p ∈ S, m - p ∈ S ∧ m - p ≠ p) :
    ∃ k : ℕ, S.card = 2*k ∧
      (∑ p ∈ S, p.1) = (k : ℤ) * m.1 ∧ (∑ p ∈ S, p.2) = (k : ℤ) * m.2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨0,by simp⟩
    obtain ⟨hy,ne⟩ := h x hx
    have hy' : m-x ∈ S.erase x := mem_erase.mpr ⟨ne,hy⟩
    let R := (S.erase x).erase (m-x)
    have sub : R ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    have rest : ∀ p ∈ R, m-p ∈ R ∧ m-p ≠ p := by
      intro p hp
      obtain ⟨py,r⟩ := mem_erase.mp hp
      obtain ⟨px,ps⟩ := mem_erase.mp r
      obtain ⟨ms,mn⟩ := h p ps
      refine ⟨mem_erase.mpr ⟨fun e => px (sub_right_injective e),mem_erase.mpr ⟨?_,ms⟩⟩,mn⟩
      intro e
      exact py (by rw [← e,sub_sub_cancel])
    obtain ⟨k,count,sx,sy⟩ := ih R sub rest
    refine ⟨k+1,?_,?_,?_⟩
    · unfold R at count
      rw [card_erase_of_mem hy',card_erase_of_mem hx] at count
      have := card_pos.mpr (show (S.erase x).Nonempty from ⟨_,hy'⟩)
      rw [card_erase_of_mem hx] at this
      omega
    · rw [← sum_erase_add S Prod.fst hx,← sum_erase_add (S.erase x) Prod.fst hy',sx,
        Prod.fst_sub,Nat.cast_add,Nat.cast_one]
      ring
    · rw [← sum_erase_add S Prod.snd hx,← sum_erase_add (S.erase x) Prod.snd hy',sy,
        Prod.snd_sub,Nat.cast_add,Nat.cast_one]
      ring

/-- Writing m = 2c and p for the point left over gives 3m + p = (2,0). -/
theorem three_pairs {m : Z} {S : Shape} (sub : S ⊆ P7) (lo : 6 ≤ S.card)
    (h : ∀ p ∈ S, m - p ∈ S ∧ m - p ≠ p) :
    ∃ p ∈ P7, 3*m.1 + p.1 = 2 ∧ 3*m.2 + p.2 = 0 := by
  obtain ⟨k,n,sx,sy⟩ := pair_sum m S h
  have size : P7.card = 7 := by decide +kernel
  have upper := card_le_card sub
  have eq : k = 3 := by omega
  subst k
  have one : (P7 \ S).card = 1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨p,r⟩ := card_eq_one.mp one
  have mem : p ∈ P7 := (mem_sdiff.mp (r.symm ▸ mem_singleton_self p : p ∈ P7 \ S)).1
  have x := sum_sdiff sub (f := Prod.fst)
  have y := sum_sdiff sub (f := Prod.snd)
  rw [r,sum_singleton,sx,show (∑ q ∈ P7, q.1) = 2 by decide +kernel] at x
  rw [r,sum_singleton,sy,show (∑ q ∈ P7, q.2) = 0 by decide +kernel] at y
  norm_num at x y
  exact ⟨p,mem,by omega,by omega⟩

/-- Each coordinate of (2,0) - p must be divisible by three. -/
theorem leftover_unique {m p : Z} (hp : p ∈ P7)
    (x : 3*m.1 + p.1 = 2) (y : 3*m.2 + p.2 = 0) :
    p = (-1,0) ∧ m = (1,0) := by
  have bounds : ∀ q ∈ P7, -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := bounds p hp
  constructor <;> apply Prod.ext <;> simp only <;> omega

private theorem emb_sum (x y : Z) : emb (x+y) = emb x + emb y := by
  ext <;> simp [emb_apply]

private theorem emb_diff (x y : Z) : emb (x-y) = emb x - emb y := by
  ext <;> simp [emb_apply]

/-- Lift the paired points to integer coordinates. Doubling the centre
gives an integer point as soon as there is one pair. -/
theorem centre {a : Point} (outside : a ∉ plane P7)
    (lo : 6 ≤ (mates (plane P7) a).card) : double.emb a = emb (1,0) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (mates (plane P7) a).card by omega)
  obtain ⟨u,v⟩ := mem_filter.mp hp
  obtain ⟨x,_,rfl⟩ := mem_map.mp u
  obtain ⟨y,_,eq⟩ := mem_map.mp v
  let m := x+y
  have mid : emb m = a+a := by
    rw [show m = x+y from rfl,emb_sum,eq,add_comm,sub_add_cancel]
  let S := P7.filter fun q => m-q ∈ P7
  have inc : mates (plane P7) a ⊆ plane S := by
    intro z hz
    obtain ⟨l,r⟩ := mem_filter.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_map.mp l
    apply emb_mem.mpr
    refine mem_filter.mpr ⟨hq,emb_mem.mp ?_⟩
    rwa [emb_diff,mid]
  have bound := lo.trans (card_le_card inc)
  rw [plane_card] at bound
  have inv : ∀ q ∈ S, m-q ∈ S ∧ m-q ≠ q := by
    intro q hq
    obtain ⟨hq,opp⟩ := mem_filter.mp hq
    refine ⟨mem_filter.mpr ⟨opp,by rwa [sub_sub_cancel]⟩,?_⟩
    intro fixed
    have e := congrArg emb fixed
    rw [emb_diff,mid] at e
    have same : a = emb q := by
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      simp only [Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add] at e₁ e₂
      exact Prod.ext (by linarith) (by linarith)
    exact outside (same.symm ▸ emb_mem.mpr hq)
  obtain ⟨q,hq,s,t⟩ := three_pairs (filter_subset _ _) bound inv
  rw [(leftover_unique hq s t).2] at mid
  rw [mid,double_apply]
  ext <;> simp [two_mul]

/-- The two sets in §8 after applying z ↦ 2z - 1. -/
def seven : Shape := {(-1,0),(1,0),(-3,0),(-1,-2),(-1,2),(1,-2),(1,2)}
def eight : Shape := {(0,-1),(0,1),(0,-3),(0,3),(-2,-1),(-2,1),(2,-1),(2,1)}

def shift (p : Z) : Z := p - (1,0)

theorem normalize_seven : (twice P7).image shift = seven := by decide +kernel

theorem normalize_eight : forcedEight.image shift = eight := by decide +kernel

private theorem match_pattern :
    Motion.matchesShape ⟨0,1,0,-1,false,1⟩ ((twice P7 ∪ forcedEight) ∪ {(1,0)}) diamond = true := by
  let turn (q : Z) : Z := (-q.2,q.1)
  have rot : ((seven ∪ eight) ∪ {(0,0)}).image turn = diamond := by decide +kernel
  let r : Motion := ⟨0,1,0,-1,false,1⟩
  have act : r.act = turn ∘ shift := by
    funext q
    ext <;> simp [r,Motion.act,turn,shift]
    ring
  change r.matchesShape _ _ = true
  unfold Motion.matchesShape
  apply decide_eq_true
  refine ⟨by decide,by decide,?_⟩
  have parts : ((twice P7 ∪ forcedEight) ∪ {(1,0)}).image shift =
      (seven ∪ eight) ∪ {(0,0)} := by
    rw [image_union,image_union,normalize_seven,normalize_eight,image_singleton]
    rfl
  rw [act,← image_image,parts,rot]
  decide +kernel

theorem finish {V : Cloud} {a : Point} (v : V.card = 8)
    (outside : a ∉ plane P7) (both : Both (plane P7) V a) :
    Fits ((plane P7 ∪ V) ∪ {a}) diamond := by
  have size : (plane P7).card = 7 := by rw [plane_card]; decide +kernel
  have ha := Parity.Midpoint.centre outside (six_mates size v both)
  have eq : ((plane P7 ∪ V) ∪ {a}).map double.emb =
      plane ((twice P7 ∪ forcedEight) ∪ {(1,0)}) := by
    rw [map_union,map_union,double_plane,exact_eight v both ha,map_singleton,ha,
      plane_union,plane_union]
    simp [plane]
  exact Fits.by_motion eq ⟨0,1,0,-1,false,1⟩ match_pattern

end Midpoint

theorem close_seven {U V C : Cloud} (fit : Fits U P7) (v : V.card = 8) (c : C.card = 1)
    (dj : Disjoint U V) (dc : Disjoint (U ∪ V) C) (high : 14 ≤ mixed U V C) :
    Fits ((U ∪ V) ∪ C) diamond := by
  obtain ⟨e,rep⟩ := fit
  obtain ⟨a,rfl⟩ := card_eq_one.mp c
  rw [mixed,sum_singleton] at high
  have u := congrArg Finset.card rep
  rw [card_map,plane_card,show P7.card = 7 by decide +kernel] at u
  have both := (Hand.Midpoint.both_of_high u high).map dj e
  rw [rep] at both
  have away : e.emb a ∉ plane P7 := by
    rw [← rep,mem_map']
    exact fun h => disjoint_left.mp dc (mem_union_left V h) (mem_singleton_self a)
  rw [← fits_map e,map_union,map_union,map_singleton,rep]
  exact Parity.Midpoint.finish (by rw [card_map,v]) away both

#print axioms Midpoint.pair_sum
#print axioms Midpoint.three_pairs
#print axioms Midpoint.leftover_unique
#print axioms Midpoint.centre
#print axioms close_seven
end Triangles16.Parity
