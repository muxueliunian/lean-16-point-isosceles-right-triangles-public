import Hand16.TinyPairs
import Hand16.Profile
import Hand16.Match

/-! When the three-point part reaches its bound at two or three centres,
its triangle and the other part are forced by the three multiplicities. -/
namespace Triangles16.Hand
open Finset
namespace SmallTriangle
variable {S U V : Cloud}

theorem forced (s : Side U V) (n : U.card = 3)
    (k : V.card = 2 ∨ V.card = 3) (high : V.card + 2 ≤ total U V) : Fits U tri := by
  obtain ⟨A,B,h,g⟩ := s.decompose (by omega)
  have sz := h.size
  have pos := card_pos.mpr h.left
  have le := h.le
  have b := h.basic_bound V
  rw [show A.card = 1 by omega,show B.card = 2 by omega] at b
  have small : mixed A B V ≤ V.card+1 := by
    rcases k with e|e <;> rw [e] at b ⊢ <;> exact b.trans (by decide)
  rw [total,g,score_eq] at high
  obtain ⟨T,m⟩ := card_pos.mp (show 0 < (faces U).card by omega)
  obtain ⟨sub,t⟩ := mem_faces.mp m
  have eq : T = U := eq_of_subset_of_card_le sub (by rw [n,t.1])
  exact fits_tri (eq ▸ t)

private theorem two_positions (s : Apart (plane tri) V) (k : V.card = 2)
    (high : 4 ≤ total (plane tri) V) :
    Fits (plane tri ∪ V) P5 := by
  have cost : bill tri 1 2 ≤ 4 := by decide +kernel
  obtain ⟨a,b⟩ := bill_tight s (r := 1) (by decide) (by rw [k]; exact cost.trans high)
  have hh : heavy tri 1 = {(1,1)} := by decide +kernel
  have al : allowed tri 1 = {(1,1),(1,-1),(-1,1)} := by decide +kernel
  rw [hh,plane,map_singleton,singleton_subset_iff] at a
  rw [al,plane,map_insert,map_insert,map_singleton] at b
  obtain ⟨z,ne,eq⟩ := pair_with (by rw [card_map,k]) a
  have hz := b (show z ∈ V.map double.emb by rw [eq]; simp)
  rw [mem_insert,mem_insert,mem_singleton] at hz
  rw [← fits_map double,map_union,double_plane,eq]
  have pair (x y : Z) : ({emb x,emb y} : Cloud) = plane {x,y} := by simp [plane]
  rcases hz.resolve_left ne.symm with rfl|rfl
  · rw [pair,← plane_union]
    exact Motion.sound (t := ⟨0,-1,0,1,false,1⟩) (by decide +kernel)
  · rw [pair,← plane_union]
    exact Motion.sound (t := ⟨1,0,0,1,true,1⟩) (by decide +kernel)

theorem two (s : Side U V) (n : U.card = 3) (k : V.card = 2)
    (high : 4 ≤ total U V) : Fits (U ∪ V) P5 := by
  obtain ⟨e,eq⟩ := forced s n (.inl k) (by rw [k]; exact high)
  have apart := s.apart.map e
  rw [← total_map e,eq] at high
  rw [eq] at apart
  rw [← fits_map e,map_union,eq]
  exact two_positions apart (by rwa [card_map]) high

theorem three (s : Side U V) (n : U.card = 3) (k : V.card = 3)
    (high : 5 ≤ total U V) : Fits (U ∪ V) P6 := by
  obtain ⟨e,eq⟩ := forced s n (.inr k) (by rw [k]; exact high)
  have apart := s.apart.map e
  rw [← total_map e,eq] at high
  rw [eq] at apart
  have t : bill tri 1 3 ≤ 5 := by decide +kernel
  have m := bill_force apart (r := 1) (by decide)
    (by rw [card_map,k]; exact t.trans high) (by rw [card_map,k]; decide +kernel)
  rw [← fits_map e,map_union,eq,← fits_map double,map_union,double_plane,m,← plane_union]
  exact Motion.sound (t := ⟨1,0,0,0,false,1⟩) (by decide +kernel)

#print axioms two
#print axioms three
end SmallTriangle
end Triangles16.Hand
