import Hand16.FiveTriangle

/-! A two-point part providing both of its centres is one diagonal of
a square. With a fifth point, a further triangle specifies that point. -/
namespace Triangles16.Hand
open Finset
open scoped Classical
namespace SmallPair
variable {S U V : Cloud}

private def horizontal : Shape := {(1,0),(-1,0)}
private def vertical : Shape := {(0,1),(0,-1)}
private def tips : Shape := {(2,1),(2,-1),(-2,1),(-2,-1)}

private theorem nominal (z : Point) (m : z ∈ plane tips) : Fits (insert z (plane Q)) P5 := by
  obtain ⟨p,hp,rfl⟩ := mem_map.mp m
  rw [show insert (emb p) (plane Q) = plane (insert p Q) by simp [plane]]
  simp only [tips,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact Motion.sound (t := ⟨1,0,0,0,false,1⟩) (by decide +kernel)
  · exact Motion.sound (t := ⟨1,0,0,0,true,1⟩) (by decide +kernel)
  · exact Motion.sound (t := ⟨-1,0,0,0,true,1⟩) (by decide +kernel)
  · exact Motion.sound (t := ⟨-1,0,0,0,false,1⟩) (by decide +kernel)

private theorem tip {a y z : Point} (ha : a ∈ plane Q) (hy : y ∈ plane vertical)
    (fresh : z ∉ plane Q) (p : center y z = a ∨ center z y = a) : z ∈ plane tips := by
  have test : ∀ x ∈ Q, ∀ u ∈ vertical,
      (arc x u ∈ Q ∨ arc x u ∈ tips) ∧ (back x u ∈ Q ∨ back x u ∈ tips) := by
    decide +kernel
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
  rcases p with p|p
  · have eq := (arc_real x u).trans (center_eq_iff.mp p)
    rw [← eq,emb_mem] at fresh ⊢
    exact (test x hx u hu).1.resolve_left fresh
  · have turn : emb (back x u) = backTurn (emb x) (emb u) := by
      simp [backTurn,emb_apply,back]
    have eq := turn.trans (center_eq_iff_back.mp p)
    rw [← eq,emb_mem] at fresh ⊢
    exact (test x hx u hu).2.resolve_left fresh

private theorem ends_of_square {z : Point} (fresh : z ∉ plane Q)
    (big : 3 ≤ (edges (insert z (plane vertical)) (insert z (plane Q))).card) :
    z ∈ plane tips := by
  by_contra miss
  let a : Point := (0,1)
  let b : Point := (0,-1)
  have sub : edges (insert z (plane vertical)) (insert z (plane Q)) ⊆
      {(a,b),(b,a)} := by
    rintro ⟨x,y⟩ m
    obtain ⟨hx,hy,ne,c⟩ := mem_edges.mp m
    have avoid := apex_ne (center_apex ne)
    rcases mem_insert.mp hx with rfl|mx
    · have hz := (mem_insert.mp hy).resolve_left ne.symm
      exact (miss (tip ((mem_insert.mp c).resolve_left avoid.1) hz fresh (.inr rfl))).elim
    rcases mem_insert.mp hy with rfl|my
    · exact (miss (tip ((mem_insert.mp c).resolve_left avoid.2.1) mx fresh (.inl rfl))).elim
    have verts : plane vertical = {a,b} := by norm_num [vertical,a,b,plane,emb_apply]
    rw [verts] at mx my
    simp only [mem_insert,mem_singleton] at mx my
    rcases mx with rfl|rfl <;> rcases my with rfl|rfl <;> first | contradiction | simp
  have le := card_le_card sub
  have ab : (a,b) ≠ (b,a) := by norm_num [a,b]
  rw [card_pair ab] at le
  omega

private theorem all_edges (d : Disjoint V U) :
    total V U = (edges V (U ∪ V)).card := by
  have add : edges V (U ∪ V) = edges V V ∪ edges V U := by
    ext ⟨x,y⟩
    rw [mem_union,mem_edges,mem_edges,mem_edges,mem_union]
    tauto
  have sep : Disjoint (edges V V) (edges V U) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h g
    exact disjoint_left.mp d (mem_edges.mp h).2.2.2 (mem_edges.mp g).2.2.2
  rw [add,card_union_of_disjoint sep]
  rfl

private theorem normalize (h : Split S U V) (u : U.card = 2)
    (v : V.card = 3) (full : 2 ≤ total U V) (big : 3 ≤ total V U) : Fits S P5 := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp u
  have both : center x y ∈ V ∧ center y x ∈ V := by
    rw [pair_total ne] at full
    split at full <;> split at full <;> first | omega | exact ⟨by assumption,by assumption⟩
  obtain ⟨e,hx,hy,_⟩ := pair_frame ne (by norm_num : ((1,0) : Point) ≠ (-1,0))
  have hor : ({x,y} : Cloud).map e.emb = plane horizontal := by
    rw [map_insert,map_singleton,hx,hy]
    norm_num [horizontal,plane,emb_apply]
  have sub : plane vertical ⊆ V.map e.emb := by
    have a := mem_map_of_mem e.emb both.1
    have b := mem_map_of_mem e.emb both.2
    rcases mapped_centers e ne with ⟨p,q⟩|⟨p,q⟩ <;>
      rw [p,hx,hy] at a <;> rw [q,hx,hy] at b <;>
      norm_num [center] at a b <;>
      norm_num [vertical,plane,emb_apply,insert_subset_iff,a,b]
  have rem : (V.map e.emb \ plane vertical).card = 1 := by
    rw [card_sdiff_of_subset sub,card_map,plane_card,v]
    decide +kernel
  obtain ⟨z,rz⟩ := card_eq_one.mp rem
  have union : V.map e.emb = insert z (plane vertical) := by
    have t := sdiff_union_of_subset sub
    rwa [rz,singleton_union,eq_comm] at t
  have whole : plane horizontal ∪ V.map e.emb = insert z (plane Q) := by
    rw [union,union_insert,← plane_union]
    rw [show horizontal ∪ vertical = Q by decide +kernel]
  have apart := (h.apart_right.map e).1
  rw [hor] at apart
  have fresh : z ∉ plane Q := by
    have out : z ∈ V.map e.emb \ plane vertical := by rw [rz]; simp
    rw [← show horizontal ∪ vertical = Q by decide +kernel,plane_union]
    exact fun m => (mem_sdiff.mp out).2 ((mem_union.mp m).resolve_left
      (disjoint_left.mp apart (mem_sdiff.mp out).1))
  rw [← total_map e,hor,all_edges apart,whole,union] at big
  rw [← fits_map e,← h.union,map_union,hor,whole]
  exact nominal z (ends_of_square fresh big)

theorem five_pair (h : Split S U V) (u : U.card = 2) (v : V.card = 3)
    (high : 5 ≤ score S) : Fits S P5 := by
  have l : total U V ≤ 2 := tiny_three 2 3 (by decide) (by decide) (by decide) _ _ h.side_left u v
  rw [h.score_eq] at high
  by_cases big : 4 ≤ total V U
  · rw [← h.union,union_comm]
    exact SmallTriangle.two h.side_right v u big
  exact normalize h u v (by omega) (by omega)

#print axioms five_pair
end SmallPair
end Triangles16.Hand
