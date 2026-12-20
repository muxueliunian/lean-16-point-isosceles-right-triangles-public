import Triangles16.DoubleFrame
import Triangles16.CommonAnchor

/-!
普通生成与五、六点核的整数代表。普通生成按实际点数递推，不预设得分下界。
定位分支所需的小核复用已经通过内核验收的三至七点表。
-/
namespace Triangles16
open Finset Witness

theorem Generated.size {P : Finset Point} (g : Generated P) : 3 ≤ P.card := by
  induction g with
  | triangle t => exact t.1.ge
  | grow _ fresh _ ih =>
    rw [card_insert_of_notMem fresh]
    omega

theorem Generated.reduced {P : Finset Point} (g : Generated P) :
    Reduced P (triangles P) := by
  induction g with
  | @triangle P ht =>
    intro x hx
    exact card_pos.mpr ⟨P,mem_filter.mpr ⟨(mem_triangles P P).mpr ⟨Subset.refl _,ht⟩,hx⟩⟩
  | @grow P v _ _ pair ih =>
    intro x hx
    rcases mem_insert.mp hx with rfl | he
    · obtain ⟨b,hb,c,hc,ne,h⟩ := pair
      exact card_pos.mpr ⟨{x,b,c},mem_filter.mpr
        ⟨(mem_triangles _ _).mpr ⟨by simp [insert_subset_iff,hb,hc],completion_triangle ne h⟩,
          mem_insert_self _ _⟩⟩
    · obtain ⟨T,hT⟩ := card_pos.mp (ih x he)
      obtain ⟨ht,m⟩ := mem_filter.mp hT
      obtain ⟨s,t⟩ := (mem_triangles P T).mp ht
      exact card_pos.mpr ⟨T,mem_filter.mpr
        ⟨(mem_triangles _ _).mpr ⟨s.trans (subset_insert _ _),t⟩,m⟩⟩

namespace Cert

/-- 固定父构型的全部合法补点。同一坐标只扩展一次。 -/
def ordinaryStep (Q : List ZPoint) : List (List ZPoint) :=
  ((places Q).dedup.filter fun z => !(Q.map twice).contains z).map fun z => z :: Q.map twice

/-- 从一个固定三角形逐点生成。相似代表可以重复，不作分数剪枝。 -/
def ordinary : ℕ → List (List ZPoint)
  | 0 => []
  | n+1 => if n = 2 then [[(0,0),(1,-1),(2,0)]] else (ordinary n).flatMap ordinaryStep

theorem ordinary_list {P : Finset Point} (g : Generated P) :
    ∃ L ∈ ordinary P.card, ∃ e : SimMap, P.map e.emb = plane L := by
  induction g with
  | triangle ht =>
    obtain ⟨e,h⟩ := triangle_frame ht
    exact ⟨[(0,0),(1,-1),(2,0)],by rw [ht.1]; decide,e,h.trans initial_plane.symm⟩
  | @grow P v old fresh pair ih =>
    obtain ⟨Q,hQ,f,hf⟩ := ih
    have pos := (old.grow fresh pair).reduced
    obtain ⟨z,hz,free,e,he⟩ := complete_one pos (subset_insert _ _)
      (card_insert_of_notMem fresh).symm hf
    refine ⟨_,?_,e,he⟩
    rw [card_insert_of_notMem fresh,ordinary,if_neg (show P.card ≠ 2 by have := old.size; omega)]
    refine List.mem_flatMap.mpr ⟨Q,hQ,List.mem_map.mpr ⟨z,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr hz,by simp [free]⟩

/-- 仅从小表中选择点数相符且分数上界达到门槛的行。 -/
def cores (n t : ℕ) : List (List ZPoint) :=
  (small.filter (fun r => decide (r.pts.length = n ∧ t ≤ r.score))).map Row.pts

theorem core_list {B : Finset Point} {n t : ℕ}
    (g : Generated B) (size : B.card = n) (gate : t ≤ (triangles B).card)
    (params : (n = 5 ∧ 4 ≤ t) ∨ (n = 6 ∧ 8 ≤ t)) :
    ∃ L ∈ cores n t, L.Nodup ∧ ∃ e : SimMap, B.map e.emb = plane L := by
  have a5 : Covers 5 4 := Coverage.descend Coverage.at_four Coverage.upper_three
    (by decide) (by decide) (by decide) (by decide)
  have path : Reached B (triangles B) := by
    rcases params with ⟨h,low⟩ | ⟨h,low⟩
    · exact a5 _ _ (mem_triangles B) (size.trans h) g.reduced (low.trans gate)
    · have a6 : Covers 6 8 := Coverage.descend a5 upper_four_to_eight.1
        (by decide) (by decide) (by decide) (by decide)
      exact a6 _ _ (mem_triangles B) (size.trans h) g.reduced (low.trans gate)
  have start : Starts small := ⟨small0,List.mem_cons_self,initial_plane,by decide⟩
  obtain ⟨_,r,hr,e,he,bound⟩ := small_fit small_valid start (fun _ _ => le_rfl) path (by omega)
  have ok := List.all_eq_true.mp small_valid r hr
  have no := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have len := congrArg Finset.card he
  rw [card_map,size,plane,card_map,List.toFinset_card_of_nodup no] at len
  exact ⟨r.pts,List.mem_map.mpr ⟨r,List.mem_filter.mpr
    ⟨hr,decide_eq_true ⟨len.symm,gate.trans bound⟩⟩,rfl⟩,no,e,he⟩

theorem core_counts :
    (cores 5 5).length = 4 ∧ (cores 5 8).length = 1 ∧ (cores 6 10).length = 4 := by
  decide +kernel

#print axioms ordinary_list
#print axioms core_list
#print axioms core_counts

end Cert
end Triangles16
