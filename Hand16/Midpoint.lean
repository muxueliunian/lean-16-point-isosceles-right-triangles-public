import Hand16.MidpointBase
import Hand16.Profile
import Hand16.Match

/-! Last case of §8. Only the pair sums of the seven specified points
enter the midpoint check. The two rotated copies determine the other part. -/
namespace Triangles16.Hand
open Finset

namespace Midpoint

/-- The partners in the seven-point shape at doubled centre m. -/
def paired (m : Z) : Shape := P7.filter fun x => m-x ∈ P7 ∧ dbl x ≠ m

private theorem unique_sum : ∀ x ∈ P7, ∀ y ∈ P7,
    6 ≤ (paired (x+y)).card → x+y = (1,0) := by
  decide +kernel

private theorem emb_sum (x y : Z) : emb (x+y) = emb x + emb y := by
  ext <;> simp [emb_apply]

private theorem emb_diff (x y : Z) : emb (x-y) = emb x - emb y := by
  ext <;> simp [emb_apply]

theorem centre {a : Point} (outside : a ∉ plane P7)
    (lo : 6 ≤ (mates (plane P7) a).card) : double.emb a = emb (1,0) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (mates (plane P7) a).card by omega)
  obtain ⟨u,v⟩ := mem_filter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_map.mp u
  obtain ⟨y,hy,eq⟩ := mem_map.mp v
  have mid : emb (x+y) = a+a := by
    rw [emb_sum,eq,add_comm,sub_add_cancel]
  have inc : mates (plane P7) a ⊆ plane (paired (x+y)) := by
    intro z hz
    obtain ⟨l,r⟩ := mem_filter.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_map.mp l
    apply emb_mem.mpr
    refine mem_filter.mpr ⟨hq,?_,?_⟩
    · apply emb_mem.mp
      rwa [emb_diff,mid]
    · intro e
      have same : double.emb (emb q) = double.emb a := by
        rw [double_emb,e,mid,double_apply]
        ext <;> simp [two_mul]
      exact outside (double.emb.injective same ▸ emb_mem.mpr hq)
  have bound := lo.trans (card_le_card inc)
  rw [plane_card] at bound
  rw [unique_sum _ hx _ hy bound] at mid
  rw [mid,double_apply]
  ext <;> simp [two_mul]

/-- The two rotated copies of the doubled seven-point shape. -/
def forcedEight : Shape :=
  ((twice P7).image (arc (1,0))) ∪ ((twice P7).image (back (1,0)))

private theorem back_real (u v : Z) : emb (back u v) = backTurn (emb u) (emb v) := by
  ext <;> simp [backTurn,back,emb_apply]

private theorem double_plus (u v : Point) :
    double.emb (quarter u v) = quarter (double.emb u) (double.emb v) := by
  simp only [double_apply,quarter]
  ext <;> ring

private theorem double_minus (u v : Point) :
    double.emb (backTurn u v) = backTurn (double.emb u) (double.emb v) := by
  simp only [double_apply,backTurn]
  ext <;> ring

theorem exact_eight {V : Cloud} {a : Point} (v : V.card = 8)
    (both : Both (plane P7) V a) (ha : double.emb a = emb (1,0)) :
    V.map double.emb = plane forcedEight := by
  have inc : plane forcedEight ⊆ V.map double.emb := by
    intro z hz
    obtain ⟨p,mp,rfl⟩ := mem_map.mp hz
    rcases mem_union.mp mp with left|right
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp left
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      rw [arc_real,← ha,← double_emb,← double_plus]
      exact mem_map_of_mem _ (both _ (emb_mem.mpr hx)).1
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp right
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      rw [back_real,← ha,← double_emb,← double_minus]
      exact mem_map_of_mem _ (both _ (emb_mem.mpr hx)).2
  exact (eq_of_subset_of_card_le inc (by rw [card_map,v,plane_card]; decide +kernel)).symm

theorem finish {V : Cloud} {a : Point} (v : V.card = 8)
    (outside : a ∉ plane P7) (both : Both (plane P7) V a) :
    Fits ((plane P7 ∪ V) ∪ {a}) diamond := by
  have size : (plane P7).card = 7 := by rw [plane_card]; decide +kernel
  have ha := centre outside (six_mates size v both)
  have eq : ((plane P7 ∪ V) ∪ {a}).map double.emb =
      plane ((twice P7 ∪ forcedEight) ∪ {(1,0)}) := by
    rw [map_union,map_union,double_plane,exact_eight v both ha,map_singleton,ha,
      plane_union,plane_union]
    simp [plane]
  exact Fits.by_motion eq ⟨0,1,0,-1,false,1⟩ (by decide +kernel)

end Midpoint

theorem close_seven {U V C : Cloud} (fit : Fits U P7) (v : V.card = 8) (c : C.card = 1)
    (dj : Disjoint U V) (dc : Disjoint (U ∪ V) C) (high : 14 ≤ mixed U V C) :
    Fits ((U ∪ V) ∪ C) diamond := by
  obtain ⟨e,rep⟩ := fit
  obtain ⟨a,rfl⟩ := card_eq_one.mp c
  rw [mixed,sum_singleton] at high
  have u := congrArg Finset.card rep
  rw [card_map,plane_card,show P7.card = 7 by decide +kernel] at u
  have both := (Midpoint.both_of_high u high).map dj e
  rw [rep] at both
  have away : e.emb a ∉ plane P7 := by
    rw [← rep,mem_map']
    exact fun h => disjoint_left.mp dc (mem_union_left V h) (mem_singleton_self a)
  rw [← fits_map e,map_union,map_union,map_singleton,rep]
  exact Midpoint.finish (by rw [card_map,v]) away both

#print axioms Midpoint.centre
#print axioms Midpoint.finish
#print axioms close_seven
end Triangles16.Hand
