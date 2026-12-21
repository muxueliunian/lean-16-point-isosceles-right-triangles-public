import Hand16.SevenSquare
import Hand16.Hits44

/-! The dense four-by-four split. For two square parts each centre
belongs to the other square. This determines both squares from one
of them and one of its four vertices. -/
namespace Triangles16.Hand
open Finset
namespace MidSquare
variable {S C U V : Cloud}

private theorem apex_in_Q {x y : Point} (m : x ∈ plane Q)
    (t : Apex (emb (0,0)) x y) : y ∈ plane Q := by
  obtain ⟨z,hz,rfl⟩ := mem_map.mp m
  rcases apex_quarter t with h|h
  · rw [← h,← arc_real,emb_mem]
    exact (show ∀ v ∈ Q, arc (0,0) v ∈ Q by decide +kernel) z hz
  have eq := congrArg (backTurn (emb (0,0))) h
  rw [backTurn_quarter] at eq
  have rev : backTurn (emb (0,0)) (emb z) = emb (back (0,0) z) := by
    simp [emb_apply,backTurn,back]
  rw [eq,rev,emb_mem]
  exact (show ∀ v ∈ Q, back (0,0) v ∈ Q by decide +kernel) z hz

private theorem turn_inside {e : SimMap} (rep : C.map e.emb = plane Q)
    {z : Point} (center : e.emb z = emb (0,0)) {x : Point} (m : x ∈ C) :
    quarter z x ∈ C := by
  by_cases same : x = quarter z x
  · rwa [← same]
  have t := (e.apex _ _ _).mpr (apex_of_turn rfl same)
  rw [center] at t
  have h := apex_in_Q (show e.emb x ∈ plane Q by rw [← rep,mem_map']; exact m) t
  rwa [← rep,mem_map'] at h

/-- Generate the second square around its centre p from the origin. -/
private def orbit (p : Z) : Shape :=
  let x := arc p (0,0)
  let y := arc p x
  {(0,0),x,y,arc p y}

private theorem determined (s : Apart C (plane Q)) (sq : Fits C Q) (n : C.card = 4)
    (high : 9 ≤ total C (plane Q)) (zero : emb (0,0) ∈ C) :
    Fits (plane Q ∪ C) B8 := by
  obtain ⟨e,rep⟩ := sq
  have ap := s.map e
  rw [rep] at ap
  have m := origin ap (by rw [card_map,plane_card]; decide +kernel)
    (by rw [← total_map e C (plane Q),rep] at high; exact high)
  obtain ⟨z,hz,eq⟩ := mem_map.mp m
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
  have next (v : Z) (h : emb v ∈ C) : emb (arc p v) ∈ C := by
    rw [arc_real]
    exact turn_inside rep eq h
  have sub : plane (orbit p) ⊆ C := by
    have t := next _ zero
    have u := next _ t
    simp only [orbit,plane,map_insert,map_singleton,insert_subset_iff,singleton_subset_iff]
    exact ⟨zero,t,u,next _ u⟩
  have all : ∀ q ∈ Q, (orbit q).card = 4 ∧ rotates 1 (Q ∪ orbit q) B8 = true := by
    decide +kernel
  obtain ⟨four,fit⟩ := all p hp
  have same := eq_of_subset_of_card_le sub (by rw [n,plane_card,four])
  rw [← same,← plane_union]
  exact matched fit

private theorem two_squares (s : Side U V) (_u : U.card = 4) (v : V.card = 4)
    (l : Fits U Q) (r : Fits V Q) (a : 9 ≤ total U V) (b : 9 ≤ total V U) :
    Fits (U ∪ V) B8 := by
  obtain ⟨e,rep⟩ := l
  have ap := s.apart.map e
  have bp := (s.symm (card_pos.mp (by omega))).apart.map e
  rw [rep] at ap bp
  have n : (V.map e.emb).card = 4 := by rw [card_map,v]
  have zero := origin ap n.le (by rw [← rep,total_map]; exact a)
  rw [← fits_map e,map_union,rep]
  exact determined bp ((fits_map _ _ _).mpr r) n (by rw [← rep,total_map]; exact b) zero

private theorem tee_union (s : Side U V) (u : U.card = 4) (v : V.card = 4)
    (no : ¬ Fits U Q) (high : 9 ≤ total U V) : Fits (U ∪ V) D8 := by
  have tri : Fits U tee := by
    rcases nonsquare_cases s u no with t|⟨e,eq⟩|h
    · exact t
    · have a := s.apart.map e
      rw [eq] at a
      have b := zig_four _ a (by rw [card_map,v])
      rw [← eq,total_map] at b
      omega
    have := h.2 v
    omega
  exact force_union tri s.apart v (r := 1) (by decide)
    ((show bill tee 1 4 ≤ 9 by decide +kernel).trans high)
    ⟨-1,1,0,0,true,2⟩ (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem three_corners (s : Side U V) (v : V.card = 4) (sq : Fits U Q)
    (high : 11 ≤ total U V) : Fits (U ∪ V) D8 := by
  obtain ⟨L,m,e,p,q⟩ := tight_shape sq s.apart v (r := 1) (by decide)
    ((show bill Q 1 4 ≤ 11 by decide +kernel).trans high)
  have all : ∀ A ∈ selections Q 1 4, rotates 2 (twice Q ∪ A) D8 = true := by
    decide +kernel
  rw [← fits_map e,map_union,p,q,← plane_union]
  exact matched (all _ m)

private theorem dense_ordered (s : Side U V) (u : U.card = 4) (v : V.card = 4)
    (a : 10 ≤ total U V) (high : 19 ≤ total U V + total V U) :
    Fits (U ∪ V) B8 ∨ Fits (U ∪ V) D8 := by
  have sq : Fits U Q := by
    by_contra no
    have b := nonsquare s u no (by omega)
    rw [v] at b
    exact (by decide : ¬ 10 ≤ 9) (a.trans b)
  by_cases full : 11 ≤ total U V
  · exact .inr (three_corners s v sq full)
  have b : 9 ≤ total V U := by omega
  by_cases other : Fits V Q
  · exact .inl (two_squares s u v sq other (by omega) b)
  right
  rw [union_comm]
  exact tee_union (s.symm (card_pos.mp (by omega))) v u other b

theorem eight_shapes (h : Split S U V) (u : U.card = 4) (v : V.card = 4)
    (high : 19 ≤ score S) : Fits S B8 ∨ Fits S D8 := by
  rw [h.score_eq] at high
  rw [← h.union]
  by_cases a : 10 ≤ total U V
  · exact dense_ordered h.side_left u v a high
  rw [union_comm]
  exact dense_ordered h.side_right v u (by omega) (by omega)

/-- A split scoring at least 17 has a square on one side. -/
theorem four_support (h : Split S U V) (u : U.card = 4) (v : V.card = 4)
    (high : 17 ≤ score S) : 10 ≤ (candidates U V).card := by
  by_cases sq : Fits V Q
  · exact support44 h.disj u v sq
  have left : 9 ≤ total U V ∨ 9 ≤ total V U := by rw [h.score_eq] at high; omega
  have other : Fits U Q := by
    rcases left with a|b
    · by_contra no
      exact sq (tee_forced h.side_left u v no a)
    exact tee_forced h.side_right v u sq b
  rw [show candidates U V = candidates V U from union_comm _ _]
  exact support44 h.disj.symm v u other

#print axioms eight_shapes
#print axioms four_support
end MidSquare
end Triangles16.Hand
