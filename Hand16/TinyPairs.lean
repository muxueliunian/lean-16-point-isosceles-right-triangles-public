import Hand16.TinyBase

/-! A split into two pairs with at least two triangles is a square
or the two-triangle zigzag. -/
namespace Triangles16.Hand
open Finset
open scoped Classical

/-- Orient a segment so a prescribed right angle lies above the real axis. -/
theorem apex_frame {x y a : Point} (xy : x ≠ y) (h : Apex a x y) :
    ∃ e : SimMap, e.emb x = (1,0) ∧ e.emb y = (-1,0) ∧ e.emb a = (0,1) := by
  have ne : ((1,0) : Point) ≠ (-1,0) := by norm_num
  rcases apex_quarter h with p|p
  · obtain ⟨e,hx,hy,rot⟩ := pair_reflected xy ne
    have q := rot a x
    rw [p] at q
    have eq := (center_eq_iff.mpr q).symm
    refine ⟨e,hx,hy,?_⟩
    rw [eq,hx,hy]; norm_num [center]
  · obtain ⟨e,hx,hy,rot⟩ := pair_frame xy ne
    have q := rot a y
    rw [p] at q
    have eq := (center_eq_iff.mpr q.symm).symm
    refine ⟨e,hx,hy,?_⟩
    rw [eq,hx,hy]; norm_num [center]

theorem pair_full {x y : Point} {V : Cloud} (xy : x ≠ y) (v : V.card = 2)
    (h : 2 ≤ total {x,y} V) : V = {center x y,center y x} := by
  rw [pair_total xy] at h
  have p : center x y ∈ V ∧ center y x ∈ V := by
    split at h <;> split at h <;> first | omega | exact ⟨by assumption,by assumption⟩
  exact (eq_of_subset_of_card_le (show ({center x y,center y x} : Cloud) ⊆ V by
    simp [insert_subset_iff,p.1,p.2]) (by rw [v,card_pair (center_ne_swap xy)])).symm

theorem square_of_full {U V : Cloud} (u : U.card = 2) (v : V.card = 2)
    (h : 2 ≤ total U V) : Fits (U ∪ V) Q := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp u
  obtain ⟨e,hx,hy,_⟩ := pair_frame ne (by norm_num : ((1,0) : Point) ≠ (-1,0))
  refine ⟨e,?_⟩
  rw [pair_full ne v h,map_union,map_insert,map_singleton,map_insert,map_singleton,hx,hy]
  rcases mapped_centers e ne with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rw [a,b,hx,hy] <;> norm_num [center,Q,plane,emb_apply] <;>
    ext p <;> simp only [mem_insert,mem_singleton] <;> tauto

theorem pair_apex {x y a : Point} (xy : x ≠ y)
    (m : a = center x y ∨ a = center y x) : Apex a x y := by
  rcases m with rfl|rfl
  · exact center_apex xy
  · obtain ⟨pos,eq,ort⟩ := center_apex xy.symm
    exact ⟨eq ▸ pos,eq.symm,by linarith only [ort]⟩

private theorem active_pair {U V : Cloud} (u : U.card = 2) (h : 1 ≤ total U V) :
    ∃ a ∈ V, ∀ x y : Point, x ≠ y → U = {x,y} → Apex a x y := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp u
  rw [pair_total ne] at h
  have one : center x y ∈ V ∨ center y x ∈ V := by
    by_contra! bad
    simp [bad.1,bad.2] at h
  obtain ⟨a,m,e⟩ : ∃ a ∈ V, a = center x y ∨ a = center y x := by
    rcases one with m | m
    · exact ⟨_,m,.inl rfl⟩
    · exact ⟨_,m,.inr rfl⟩
  refine ⟨a,m,?_⟩
  intro p q pq id
  have hp : p ∈ ({x,y} : Cloud) := by rw [id]; simp
  have hq : q ∈ ({x,y} : Cloud) := by rw [id]; simp
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    first | contradiction | exact pair_apex pq e | exact pair_apex pq e.symm

theorem pair_with {U : Cloud} {x : Point} (u : U.card = 2) (m : x ∈ U) :
    ∃ y, x ≠ y ∧ U = {x,y} := by
  have he : (U.erase x).card = 1 := by rw [card_erase_of_mem m,u]
  obtain ⟨y,hy⟩ := card_eq_one.mp he
  refine ⟨y,?_,?_⟩
  · have h : y ∈ U.erase x := by rw [hy]; simp
    exact (mem_erase.mp h).1.symm
  · rw [← hy,insert_erase m]

theorem split_pairs {S U V : Cloud} (h : Split S U V) (u : U.card = 2)
    (v : V.card = 2) (no : ¬ Fits S Q) (large : 2 ≤ score S) : Fits S zig := by
  have l : total U V ≤ 1 := by
    by_contra! two
    apply no
    rw [← h.union]
    exact square_of_full u v two
  have r : total V U ≤ 1 := by
    by_contra! two
    apply no
    rw [← h.union,union_comm]
    exact square_of_full v u two
  rw [h.score_eq] at large
  obtain ⟨z,hz,apz⟩ := active_pair u (V := V) (by omega)
  obtain ⟨x,hx,apx⟩ := active_pair v (V := U) (by omega)
  obtain ⟨y,xy,eu⟩ := pair_with u hx
  obtain ⟨w,zw,ev⟩ := pair_with v hz
  obtain ⟨e,ex,ey,ez⟩ := apex_frame xy (apz x y xy eu)
  have ap := (e.apex x z w).mpr (apx z w zw ev)
  rw [ex,ez] at ap
  have image : S.map e.emb = {(1,0),(-1,0),(0,1),e.emb w} := by
    rw [← h.union,eu,ev,map_union,map_insert,map_singleton,map_insert,map_singleton,ex,ey,ez]
    ext p
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  rcases apex_quarter ap with p|p
  · exfalso
    apply no
    refine ⟨e,?_⟩
    rw [image,← p]
    norm_num [quarter,Q,plane,emb_apply]
  have ew : e.emb w = (2,1) := by
    simp only [quarter,Prod.mk.injEq] at p
    exact Prod.ext (by linarith [p.2]) (by linarith [p.1])
  refine ⟨e,?_⟩
  rw [image,ew]
  norm_num [zig,plane,emb_apply]

#print axioms apex_frame
#print axioms square_of_full
#print axioms split_pairs
end Triangles16.Hand
