import Triangles16.Exchange

/-!
四个三角形共享一对顶点时，它们的六个顶点可逐点生成。
若只保留其中三个补点，双生点界仍强制存在不同时含两个端点的三角形。
先找一个这样的三角形，再移走它的一个补点，就能找到第二个。
-/
namespace Triangles16
open Finset

namespace DenseSix

variable {A : Finset Point} {y z : Point}

private theorem away (ne : y ≠ z) (sub : A ⊆ sixThirds y z) {x : Point}
    (hx : x ∈ A) : x ≠ y ∧ x ≠ z := by
  obtain ⟨h,k,_⟩ := card_triple_eq_three_iff.mp (completion_triangle ne (sub hx)).1
  exact ⟨h,k⟩

private theorem generated (ne : y ≠ z) (sub : A ⊆ sixThirds y z) (pos : A.Nonempty) :
    Generated (insert y (insert z A)) := by
  induction A using Finset.induction_on with
  | empty => simp at pos
  | @insert x S fresh ih =>
    have hx : x ∈ insert x S := mem_insert_self _ _
    have h := away ne sub hx
    rw [insert_comm z x, insert_comm y x]
    by_cases empty : S = ∅
    · rw [empty]
      simpa using Generated.triangle (completion_triangle ne (sub hx))
    have old := ih ((subset_insert x S).trans sub) (nonempty_iff_ne_empty.mpr empty)
    exact old.grow (by simp [h.1,h.2,fresh])
      ⟨y,by simp,z,by simp,ne,sub hx⟩

private theorem count (ne : y ≠ z) (sub : A ⊆ sixThirds y z) :
    A.card ≤ codegree (triangles (insert y (insert z A))) y z := by
  refine card_le_card_of_injOn (fun x => ({x,y,z} : Finset Point)) ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_triangles _ _).mpr
      ⟨by simp [insert_subset_iff,show x ∈ A from hx],completion_triangle ne (sub hx)⟩,
      by simp⟩
  · intro x hx w _ eq
    change ({x,y,z} : Finset Point) = {w,y,z} at eq
    have h := away ne sub hx
    have hx' : x ∈ ({w,y,z} : Finset Point) := by rw [← eq]; simp
    exact (mem_insert.mp hx').resolve_right (by simp [h.1,h.2])

private theorem extra (ne : y ≠ z) (sub : A ⊆ sixThirds y z) (many : 3 ≤ A.card) :
    ∃ T ∈ triangles (insert y (insert z A)), ¬ (y ∈ T ∧ z ∈ T) := by
  let D := insert y (insert z A)
  by_contra bad
  have all (T) (ht : T ∈ triangles D) : y ∈ T ∧ z ∈ T :=
    Classical.byContradiction fun miss => bad ⟨T,ht,miss⟩
  have bound := twin_bound (mem_triangles D)
    (show y ∈ D by simp [D]) (show z ∈ D by simp [D]) ne
    (fun T ht => iff_of_true (all T ht).1 (all T ht).2)
  have low : A.card ≤ degree (triangles D) y := by
    refine (count ne sub).trans (card_le_card ?_)
    intro T ht
    obtain ⟨m,h,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨m,h⟩
  omega

private theorem score (ne : y ≠ z) (sub : A ⊆ sixThirds y z) (four : A.card = 4) :
    6 ≤ (triangles (insert y (insert z A))).card := by
  let D := insert y (insert z A)
  let C := (triangles D).filter fun T => y ∈ T ∧ z ∈ T
  have cap : 4 ≤ C.card := four.ge.trans (count ne sub)
  obtain ⟨T,ht,miss⟩ := extra ne sub (by omega)
  obtain ⟨st,tri⟩ := (mem_triangles D T).mp ht
  have outside : ¬ T ⊆ ({y,z} : Finset Point) := by
    intro incl
    have h := card_le_card incl
    rw [tri.1,card_pair ne] at h
    omega
  obtain ⟨x,hx,nx⟩ := not_subset.mp outside
  have xa : x ∈ A := by
    have h := st hx
    simp only [D,mem_insert] at h
    simp only [mem_insert,mem_singleton,not_or] at nx
    exact (h.resolve_left nx.1).resolve_left nx.2
  have diff := away ne sub xa
  have three : (A.erase x).card = 3 := by rw [card_erase_of_mem xa,four]
  obtain ⟨U,hu,skip⟩ := extra ne ((erase_subset x A).trans sub) three.ge
  obtain ⟨su,tu⟩ := (mem_triangles _ _).mp hu
  have smaller : insert y (insert z (A.erase x)) ⊆ D :=
    insert_subset (by simp [D]) (insert_subset (by simp [D])
      ((erase_subset x A).trans ((subset_insert z A).trans (subset_insert y _))))
  have inD : U ∈ triangles D := (mem_triangles _ _).mpr ⟨su.trans smaller,tu⟩
  have neq : T ≠ U := by
    intro e
    have m := su (e ▸ hx)
    simp [diff.1,diff.2] at m
  have fresh : U ∉ C := fun m => skip (mem_filter.mp m).2
  have fresh' : T ∉ insert U C := fun m =>
    miss (mem_filter.mp ((mem_insert.mp m).resolve_left neq)).2
  have total : insert T (insert U C) ⊆ triangles D :=
    insert_subset ht (insert_subset inD (filter_subset _ _))
  have h := card_le_card total
  rw [card_insert_of_notMem fresh',card_insert_of_notMem fresh] at h
  change 6 ≤ (triangles D).card
  omega

end DenseSix

/-- 四个共享同一对顶点的三角形给出一个至少六分的可生成六点集。 -/
theorem dense_six_of_codegree {P : Finset Point} {y z : Point}
    (hy : y ∈ P) (hz : z ∈ P) (ne : y ≠ z)
    (many : 4 ≤ codegree (triangles P) y z) :
    ∃ D ⊆ P, Generated D ∧ D.card = 6 ∧ 6 ≤ (triangles D).card := by
  have enough : 4 ≤ (P ∩ sixThirds y z).card := by
    have sub : (triangles P).filter (fun T => y ∈ T ∧ z ∈ T) ⊆
        (P ∩ sixThirds y z).image (fun x => ({x,y,z} : Finset Point)) := by
      intro T ht
      obtain ⟨m,u,v⟩ := mem_filter.mp ht
      obtain ⟨s,t⟩ := (mem_triangles P T).mp m
      obtain ⟨x,hx,rfl⟩ := pair_completion t u v ne
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨s (mem_insert_self _ _),hx⟩,rfl⟩
    exact many.trans ((card_le_card sub).trans card_image_le)
  obtain ⟨A,hA,four⟩ := exists_subset_card_eq enough
  have sub : A ⊆ sixThirds y z := hA.trans inter_subset_right
  have ny : y ∉ A := fun h => (DenseSix.away ne sub h).1 rfl
  have nz : z ∉ A := fun h => (DenseSix.away ne sub h).2 rfl
  refine ⟨insert y (insert z A),insert_subset hy (insert_subset hz (hA.trans inter_subset_left)),
    DenseSix.generated ne sub (card_pos.mp (by omega)),?_,DenseSix.score ne sub four⟩
  rw [card_insert_of_notMem (by simp [ne,ny]),card_insert_of_notMem nz,four]

#print axioms dense_six_of_codegree
end Triangles16
