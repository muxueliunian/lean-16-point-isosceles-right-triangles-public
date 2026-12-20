import Triangles16.SquareCorner
import Triangles16.OuterMinimum

/-!
换掉并列最低度点，避开共同锚点。若换删后仍为共同锚点，
原来的五点核仍在，两个四点满分集将共用同一个三角形。
-/
namespace Triangles16
open Finset

namespace Exchange

variable {P B D Q : Finset Point} {x y z : Point}

private theorem full_erase (four : D.card = 4) (full : (triangles D).card = 4)
    (hx : x ∈ D) : IsRightIsosceles (D.erase x) := by
  classical
  have eq : triangles D = D.powersetCard 3 :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_powersetCard,four,full]; decide)
  suffices m : D.erase x ∈ triangles D from ((mem_triangles D _).mp m).2
  rw [eq]
  exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hx,four]⟩

private theorem max_three (four : D.card = 4) (full : (triangles D).card = 4)
    (x : Point) : degree (triangles D) x ≤ 3 := by
  by_cases hx : x ∈ D
  · have tri := full_erase four full hx
    have pos := card_pos.mpr (show (triangles (D.erase x)).Nonempty from
      ⟨_,(mem_triangles _ _).mpr ⟨Subset.refl _,tri⟩⟩)
    have e := drop_card (triangles D) x
    rw [erase_triangles] at e
    omega
  · have e := drop_card (triangles D) x
    rw [erase_triangles,erase_eq_of_notMem hx] at e
    omega

/-- 满分五点核内的每个点至少参加四个三角形。 -/
private theorem min_four (five : B.card = 5) (score : (triangles B).card = 8)
    (hx : x ∈ B) : 4 ≤ degree (triangles B) x := by
  have cap := upper_four_to_eight.1 _ _ (mem_triangles (B.erase x))
    (by rw [card_erase_of_mem hx,five])
  have e := drop_card (triangles B) x
  rw [erase_triangles] at e
  omega

/-- 全部十二个三角形恰好由五点核与四点满分集贡献。 -/
private theorem split_block (size : P.card = 8) (h : CommonAnchor P B) :
    ∃ D ⊆ P, P \ B ⊆ D ∧ D.card = 4 ∧ (triangles D).card = 4 ∧
      ∀ T ∈ triangles P, ¬ T ⊆ B → T ⊆ D := by
  obtain ⟨sub,_,_,five,eight,total,o,ho,full⟩ := h
  let S := insert o (P \ B)
  have inc : S ⊆ P := insert_subset (sub ho) sdiff_subset
  have fresh : o ∉ P \ B := fun m => (mem_sdiff.mp m).2 ho
  have four : S.card = 4 := by
    rw [show S = insert o (P \ B) from rfl,card_insert_of_notMem fresh,
      card_sdiff_of_subset sub,size,five]
  have sep : Disjoint (triangles B) (triangles S) := by
    apply disjoint_left.mpr
    intro T m n
    obtain ⟨t,tri⟩ := (mem_triangles _ _).mp m
    have r := ((mem_triangles _ _).mp n).1
    have cap : T ⊆ {o} := by
      intro w hw
      exact mem_singleton.mpr ((mem_insert.mp (r hw)).resolve_right
        (fun a => (mem_sdiff.mp a).2 (t hw)))
    have := card_le_card cap
    rw [tri.1,card_singleton] at this
    omega
  have mono {U : Finset Point} (s : U ⊆ P) : triangles U ⊆ triangles P := by
    intro T ht
    obtain ⟨i,j⟩ := (mem_triangles U T).mp ht
    exact (mem_triangles _ _).mpr ⟨i.trans s,j⟩
  have eq : triangles B ∪ triangles S = triangles P :=
    eq_of_subset_of_card_le (union_subset (mono sub) (mono inc)) (by
      rw [card_union_of_disjoint sep,eight,total,show (triangles S).card = 4 from full])
  refine ⟨S,inc,subset_insert _ _,four,full,?_⟩
  intro T ht miss
  rw [← eq] at ht
  exact ((mem_triangles _ _).mp ((mem_union.mp ht).resolve_left
    (fun m => miss ((mem_triangles _ _).mp m).1))).1

/-- 在这种八点集中，任何满分五点子集都与原核相同。 -/
private theorem core_unique {B' : Finset Point} (size : P.card = 8)
    (h : CommonAnchor P B') (sub : B ⊆ P) (five : B.card = 5)
    (score : (triangles B).card = 8) : B = B' := by
  obtain ⟨D,_,_,four,full,out⟩ := split_block size h
  refine eq_of_subset_of_card_le ?_ (by rw [five,h.2.2.2.1])
  intro w hw
  by_contra miss
  have cmp : degree (triangles B) w ≤ degree (triangles D) w := by
    apply card_le_card
    intro T ht
    obtain ⟨m,n⟩ := mem_filter.mp ht
    obtain ⟨s,t⟩ := (mem_triangles _ _).mp m
    have i := out T ((mem_triangles P T).mpr ⟨s.trans sub,t⟩) (fun j => miss (j n))
    exact mem_filter.mpr ⟨(mem_triangles _ _).mpr ⟨i,t⟩,n⟩
  have := min_four five score hw
  have := max_three four full w
  omega

theorem no_second (size : Q.card = 9) (hy : y ∈ Q) (h : CommonAnchor (Q.erase y) B)
    (hz : z ∈ (Q.erase y) \ B) : ¬ ∃ B', CommonAnchor (Q.erase z) B' := by
  rintro ⟨B',other⟩
  obtain ⟨zy,zq⟩ := mem_erase.mp (mem_sdiff.mp hz).1
  have nq : (Q.erase z).card = 8 := by rw [card_erase_of_mem zq,size]
  have sub : B ⊆ Q.erase z := by
    intro x hx
    exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hz).2 (eq ▸ hx),(mem_erase.mp (h.1 hx)).2⟩
  have eq := core_unique nq other sub h.2.2.2.1 h.2.2.2.2.1
  subst B'
  obtain ⟨D,inc,inside,four,full,_⟩ := split_block (by rw [card_erase_of_mem hy,size]) h
  obtain ⟨E,_,ext,four',full',out⟩ := split_block nq other
  have zd := inside hz
  have tri := full_erase four full zd
  have ya : y ∉ D.erase z := fun m => (mem_erase.mp (inc (mem_erase.mp m).2)).1 rfl
  have outside : ¬ D.erase z ⊆ B := by
    intro bad
    have le : ((Q.erase y) \ B).card ≤ ({z} : Finset Point).card := by
      apply card_le_card
      intro x hx
      exact mem_singleton.mpr (Classical.byContradiction fun ne =>
        (mem_sdiff.mp hx).2 (bad (mem_erase.mpr ⟨ne,inside hx⟩)))
    rw [card_sdiff_of_subset h.1,card_erase_of_mem hy,size,h.2.2.2.1,card_singleton] at le
    omega
  have mem : D.erase z ⊆ Q.erase z := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_erase.mp (inc (mem_erase.mp hx).2)).2⟩
  have s := out _ ((mem_triangles _ _).mpr ⟨mem,tri⟩) outside
  have ye := ext (mem_sdiff.mpr ⟨mem_erase.mpr ⟨zy.symm,hy⟩,
    fun m => (mem_erase.mp (h.1 m)).1 rfl⟩)
  have same : insert y (D.erase z) = E :=
    eq_of_subset_of_card_le (insert_subset ye s) (by
      rw [card_insert_of_notMem ya,tri.1,four'])
  exact zy (square_corner_unique tri (notMem_erase _ _) ya
    (by rw [insert_erase zd,full]) (by rw [same,full']))

/-- 一个共同锚点八点集补成至少十七分的九点集后，全部点的度都至少为三。 -/
theorem common_min_degree (n : Q.card = 9) (high : 17 ≤ (triangles Q).card)
    (hy : y ∈ Q) (h : CommonAnchor (Q.erase y) B) (z : Point) (hz : z ∈ Q) :
    3 ≤ degree (triangles Q) z := by
  by_cases zy : z = y
  · subst z
    have e := drop_card (triangles Q) y
    rw [erase_triangles,h.2.2.2.2.2.1] at e
    omega
  have mono {U : Finset Point} (s : U ⊆ Q.erase y) :
      degree (triangles U) z ≤ degree (triangles Q) z := by
    apply card_le_card
    intro T ht
    obtain ⟨m,tz⟩ := mem_filter.mp ht
    obtain ⟨inc,tri⟩ := (mem_triangles U T).mp m
    exact mem_filter.mpr ⟨(mem_triangles _ _).mpr
      ⟨(inc.trans s).trans (erase_subset _ _),tri⟩,tz⟩
  by_cases zb : z ∈ B
  · exact (show 3 ≤ 4 by decide).trans
      ((min_four h.2.2.2.1 h.2.2.2.2.1 zb).trans (mono h.1))
  obtain ⟨D,sub,out,four,full,_⟩ := split_block (by rw [card_erase_of_mem hy,n]) h
  have zd := out (mem_sdiff.mpr ⟨mem_erase.mpr ⟨zy,hz⟩,zb⟩)
  have cap := Coverage.upper_three _ _ (mem_triangles (D.erase z))
    (by rw [card_erase_of_mem zd,four])
  have e := drop_card (triangles D) z
  rw [erase_triangles] at e
  exact le_trans (by omega) (mono sub)

end Exchange

/-- 九点至少十七分时，可以选择一次最低度删除，避开共同锚点分支。 -/
theorem choose_minimum_nine {Q : Finset Point} (size : Q.card = 9)
    (high : 17 ≤ (triangles Q).card) :
    ∃ z ∈ Q, (∀ w ∈ Q, degree (triangles Q) z ≤ degree (triangles Q) w) ∧
      (¬ ∃ B, CommonAnchor (Q.erase z) B) ∧ 12 ≤ (triangles (Q.erase z)).card := by
  obtain ⟨y,hy,hm,avg⟩ := exists_drop (mem_triangles Q) (by omega)
  rw [size,erase_triangles] at avg
  by_cases h : ∃ B, CommonAnchor (Q.erase y) B
  · obtain ⟨B,h⟩ := h
    obtain ⟨z,hz,tie⟩ := outer_minimum size high hy hm h
    refine ⟨z,(mem_erase.mp (mem_sdiff.mp hz).1).2,fun w hw => tie.le.trans (hm w hw),
      Exchange.no_second size hy h hz,?_⟩
    have a := drop_card (triangles Q) y
    have b := drop_card (triangles Q) z
    rw [erase_triangles] at a b
    omega
  exact ⟨y,hy,hm,h,by omega⟩

#print axioms Exchange.no_second
#print axioms choose_minimum_nine
end Triangles16
