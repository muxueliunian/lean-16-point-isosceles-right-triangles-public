import Hand16.Five

/-! An internal score of ten in the two-plus-four split forces the centre
of the square and one of its four external corners. -/
namespace Triangles16.Hand
open Finset
open scoped Classical
namespace SixSquare
variable {S U V C : Cloud}

private theorem origin_two (s : Apart (plane Q) C) (size : C.card = 2)
    (hi : 8 ≤ total (plane Q) C) : emb (0,0) ∈ C := by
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

private theorem external {z : Point} (ne : emb (0,0) ≠ z)
    (h : 1 ≤ total {emb (0,0),z} (plane Q)) : z ∈ plane corners := by
  have test : ∀ a ∈ Q, arc a (0,0) ∈ corners ∧ back a (0,0) ∈ corners := by
    decide +kernel
  rw [pair_total ne] at h
  have active : center (emb (0,0)) z ∈ plane Q ∨ center z (emb (0,0)) ∈ plane Q := by
    by_contra! miss
    simp [miss.1,miss.2] at h
  rcases active with a|a
  · obtain ⟨p,hp,e⟩ := mem_map.mp a
    have f := (arc_real p (0,0)).trans (center_eq_iff.mp e.symm)
    rw [← f,emb_mem]
    exact (test p hp).1
  · obtain ⟨p,hp,e⟩ := mem_map.mp a
    have back_eq : emb (back p (0,0)) = backTurn (emb p) (emb (0,0)) := by
      simp [back,backTurn,emb_apply]
    have f := back_eq.trans (center_eq_iff_back.mp e.symm)
    rw [← f,emb_mem]
    exact (test p hp).2

private theorem fit (s : Apart (plane Q) C) (size : C.card = 2)
    (hi : 8 ≤ total (plane Q) C) (one : 1 ≤ total C (plane Q)) : Fits (C ∪ plane Q) Q6 := by
  obtain ⟨z,ne,m⟩ := pair_with size (origin_two s size hi)
  rw [m] at one ⊢
  obtain ⟨p,hp,rfl⟩ := mem_map.mp (external ne one)
  rw [show ({emb (0,0),emb p} : Cloud) = plane {(0,0),p} by simp [plane],← plane_union]
  simp only [corners,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact Motion.sound (t := ⟨1,0,0,0,false,1⟩) (by decide +kernel)
  · exact Motion.sound (t := ⟨1,0,0,0,true,1⟩) (by decide +kernel)
  · exact Motion.sound (t := ⟨-1,0,0,0,true,1⟩) (by decide +kernel)
  · exact Motion.sound (t := ⟨-1,0,0,0,false,1⟩) (by decide +kernel)

theorem classify (h : Split S U V) (u : U.card = 2) (v : V.card = 4)
    (hi : 10 ≤ score S) : Fits S Q6 := by
  have l : total U V ≤ 2 := tiny 2 4 (by decide) (by decide) (by decide) _ _ h.side_left u v
  have r : total V U ≤ 9 := tiny 4 2 (by decide) (by decide) (by decide) _ _ h.side_right v u
  rw [h.score_eq] at hi
  have sq : Fits V Q := by
    by_contra no
    have b := nonsquare h.side_right v no (by omega)
    rw [u] at b
    change total V U ≤ 7 at b
    omega
  have one : 1 ≤ total U V := by omega
  have high : 8 ≤ total V U := by omega
  obtain ⟨e,eq⟩ := sq
  have apart := h.apart_right.map e
  rw [eq] at apart
  rw [← total_map e,eq] at one high
  rw [← fits_map e,← h.union,map_union,eq]
  exact fit apart (by rwa [card_map]) high one

#print axioms classify
end SixSquare
end Triangles16.Hand
