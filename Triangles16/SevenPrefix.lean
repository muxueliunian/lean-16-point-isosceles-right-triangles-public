import Triangles16.DenseSix

/-!
可生成八点集的高分七点前缀。若末两点的两种顺序都过不了七分，
它们的共度至少为四，改从这对点及四个补点生成一个新的六点核。
-/
namespace Triangles16
open Finset

theorem Generated.score_floor {P : Finset Point} (g : Generated P) :
    P.card ≤ (triangles P).card + 2 := by
  induction g with
  | @triangle P ht =>
    have one := card_pos.mpr (show (triangles P).Nonempty from
      ⟨_,(mem_triangles _ _).mpr ⟨Subset.refl _,ht⟩⟩)
    rw [ht.1]
    omega
  | @grow P v old fresh pair ih =>
    have pos := (old.grow fresh pair).reduced v (mem_insert_self _ _)
    have eq := drop_card (triangles (insert v P)) v
    rw [erase_triangles,erase_insert fresh] at eq
    rw [card_insert_of_notMem fresh]
    omega

/-- 这个前缀不必来自一开始选择的生成顺序。 -/
def SevenPrefix (P : Finset Point) : Prop :=
  ∃ S ⊆ P, Generated S ∧ S.card = 7 ∧ 7 ≤ (triangles S).card

namespace SevenPrefix
variable {P B S : Finset Point}

/-- 若两种出口均被排除，任何可生成的六点子集至多有五分。 -/
private theorem six_bound (size : P.card = 8) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) (bad : ¬ SevenPrefix P) (no : ¬ ∃ D, DoubleAnchor P D)
    (sub : B ⊆ P) (g : Generated B) (n : B.card = 6) :
    (triangles B).card ≤ 5 := by
  have openCore : ¬ CoreClosed P B := fun h =>
    no ⟨B,closed_six_double size score grow sub g n h⟩
  unfold CoreClosed at openCore
  push Not at openCore
  obtain ⟨T,mem,low,miss⟩ := openCore
  obtain ⟨inc,tri⟩ := (mem_triangles _ _).mp mem
  have tight : (T ∩ B).card = 2 := by
    have lt : (T ∩ B).card < T.card := Nat.lt_of_not_ge fun ge =>
      miss (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left ge))
    have := tri.1
    omega
  have big := g.extend tri tight
  have len : (B ∪ T).card = 7 := by
    have h := card_union_add_card_inter B T
    rw [inter_comm,n,tri.1,tight] at h
    omega
  have add : insert T (triangles B) ⊆ triangles (B ∪ T) := by
    refine insert_subset ((mem_triangles _ _).mpr ⟨subset_union_right,tri⟩) ?_
    intro U hu
    obtain ⟨s,t⟩ := (mem_triangles B U).mp hu
    exact (mem_triangles _ _).mpr ⟨s.trans subset_union_left,t⟩
  have fresh : T ∉ triangles B := fun m => miss ((mem_triangles _ _).mp m).1
  have h := card_le_card add
  rw [card_insert_of_notMem fresh] at h
  by_contra! many
  exact bad ⟨_,union_subset sub inc,big,len,by omega⟩

private theorem single_bound {v : Point} (bad : ¬ SevenPrefix P) (sub : S ⊆ P)
    (n : S.card = 7) (hv : v ∈ S) (g : Generated (S.erase v))
    (low : (triangles (S.erase v)).card ≤ 5) : (triangles S).card ≤ 6 := by
  by_contra! many
  have eq := drop_card (triangles S) v
  rw [erase_triangles] at eq
  have pos : 0 < degree (triangles S) v := by omega
  have built := g.grow (notMem_erase _ _) (recover_vertex (mem_triangles S) pos)
  rw [insert_erase hv] at built
  exact bad ⟨S,sub,built,n,many⟩

private theorem last_two (g : Generated P) (n : P.card = 8) :
    ∃ x ∈ P, ∃ y ∈ P.erase x, Generated ((P.erase x).erase y) := by
  obtain ⟨x,hx,h⟩ : ∃ x ∈ P, Generated (P.erase x) := by
    cases g with
    | triangle ht => have := ht.1; omega
    | @grow B x old fresh _ => exact ⟨x,mem_insert_self _ _,by rwa [erase_insert fresh]⟩
  refine ⟨x,hx,?_⟩
  have seven : (P.erase x).card = 7 := by rw [card_erase_of_mem hx,n]
  generalize P.erase x = S at seven h ⊢
  cases h with
  | triangle ht => have := ht.1; omega
  | @grow B y old fresh _ => exact ⟨y,mem_insert_self _ _,by rwa [erase_insert fresh]⟩

end SevenPrefix

/-- 总能改选至少七分的可生成七点集，或者转到已有的双锚路径。 -/
theorem seven_or_double {P : Finset Point} (size : P.card = 8)
    (score : 12 ≤ (triangles P).card) (grow : CanGrow P) (g : Generated P) :
    SevenPrefix P ∨ ∃ D, DoubleAnchor P D := by
  by_contra miss
  obtain ⟨bad,no⟩ := not_or.mp miss
  obtain ⟨x,hx,y,hy,base⟩ := SevenPrefix.last_two g size
  obtain ⟨ne,yp⟩ := mem_erase.mp hy
  have len : ((P.erase x).erase y).card = 6 := by
    rw [card_erase_of_mem hy,card_erase_of_mem hx,size]
  have floor := base.score_floor
  have cap := SevenPrefix.six_bound size score grow bad no
    ((erase_subset _ _).trans (erase_subset _ _)) base len
  have a := SevenPrefix.single_bound bad (erase_subset x P)
    (by rw [card_erase_of_mem hx,size]) hy base cap
  rw [erase_right_comm] at base cap
  have b := SevenPrefix.single_bound bad (erase_subset y P)
    (by rw [card_erase_of_mem yp,size]) (mem_erase.mpr ⟨ne.symm,hx⟩) base cap
  have dx := drop_card (triangles P) x
  have dy := drop_card (triangles P) y
  have dy' := drop_card (triangles (P.erase x)) y
  have d := drop_degree (triangles P) x y
  rw [erase_triangles] at dx dy dy' d
  have shared : 4 ≤ codegree (triangles P) x y := by omega
  obtain ⟨D,sub,gen,six,many⟩ := dense_six_of_codegree hx yp ne.symm shared
  have := SevenPrefix.six_bound size score grow bad no sub gen six
  omega

#print axioms Generated.score_floor
#print axioms seven_or_double
end Triangles16
