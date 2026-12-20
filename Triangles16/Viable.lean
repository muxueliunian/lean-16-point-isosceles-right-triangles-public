import Triangles16.CoreList

/-!
在整数列表上精确统计三元组，检查第一次和第二次补回的点是否为正度的最低度点。
用 toFinset 处理重复坐标。补点重数仅作预筛，最终得分与度数均由无序三元组计算。
-/
namespace Triangles16

open Finset Witness

theorem SimMap.degree_eq (e : SimMap) (P : Finset Point) (v : Point) :
    degree (triangles (P.map e.emb)) (e.emb v) = degree (triangles P) v := by
  classical
  unfold degree triangles
  rw [powersetCard_map,filter_map,filter_map,card_map,filter_filter,filter_filter]
  congr 1
  exact filter_congr fun T _ => and_congr (e.triangle T) (mem_map' e.emb)

namespace Cert

def faces (L : List ZPoint) : Finset (Finset ZPoint) :=
  (L.toFinset.powersetCard 3).filter face

def uses (F : Finset (Finset ZPoint)) (z : ZPoint) : ℕ :=
  (F.filter fun T => z ∈ T).card

def minimum (Q : List ZPoint) (z : ZPoint) (goal : ℕ) : Bool :=
  let F := faces Q
  let d := uses F z
  decide (goal ≤ F.card ∧ 0 < d) && Q.all (fun w => decide (d ≤ uses F w))

def withNext (L : List ZPoint) (after : List ZPoint → Bool) : Bool :=
  let old := L.map twice
  let goal := threshold (L.toFinset.card + 1)
  let score := (faces L).card
  let bag := Bag.build (places L)
  (places L).dedup.any fun z =>
    !old.contains z && decide (goal ≤ score + bag.get z) &&
      minimum (z :: old) z goal && after (z :: old)

/-- 必须先达到八点门槛，再连续两次补回正度最低度点。 -/
def viable (L : List ZPoint) : Bool :=
  decide (L.toFinset.card = 8 ∧ 12 ≤ (faces L).card) &&
    withNext L (fun Q => withNext Q (fun _ => true))

theorem faces_eq (L : List ZPoint) :
    triangles (plane L) = (faces L).map (mapEmbedding embed).toEmbedding := by
  classical
  rw [triangles,plane,powersetCard_map,filter_map,faces]
  congr 1
  exact filter_congr fun T hT => transfer (mem_powersetCard.mp hT).2

theorem faces_score (L : List ZPoint) :
    (triangles (plane L)).card = (faces L).card := by rw [faces_eq,card_map]

theorem uses_eq (L : List ZPoint) (z : ZPoint) :
    degree (triangles (plane L)) (embed z) = uses (faces L) z := by
  rw [faces_eq,degree,filter_map,card_map,uses]
  congr 1
  exact filter_congr fun T _ => mem_map' embed

private theorem minimum_of_image {L : List ZPoint} {P : Finset Point} {e : SimMap}
    {v : Point} {z : ZPoint} {goal : ℕ}
    (shape : P.map e.emb = plane L) (hv : e.emb v = embed z)
    (gate : goal ≤ (triangles P).card) (pos : 0 < degree (triangles P) v)
    (hm : ∀ w ∈ P, degree (triangles P) v ≤ degree (triangles P) w) :
    minimum L z goal = true := by
  have total : (faces L).card = (triangles P).card := by
    rw [← faces_score,← shape,e.score]
  have d : uses (faces L) z = degree (triangles P) v := by
    rw [← uses_eq,← shape,← hv,e.degree_eq]
  simp only [minimum,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro w hw
  have inside : embed w ∈ P.map e.emb := by
    rw [shape]
    exact mem_map_of_mem _ (List.mem_toFinset.mpr hw)
  obtain ⟨u,hu,eq⟩ := mem_map.mp inside
  rw [d,← uses_eq,← shape,← eq,e.degree_eq]
  exact hm u hu

theorem withNext_of_hasNext {L : List ZPoint} {P : Finset Point} {e : SimMap}
    {rest : Finset Point → Prop} {after : List ZPoint → Bool}
    (shape : P.map e.emb = plane L) (ext : HasNext P rest)
    (ok : ∀ {R : Finset Point} {K : List ZPoint} {g : SimMap},
      R.map g.emb = plane K → rest R → after K = true) :
    withNext L after = true := by
  obtain ⟨v,fresh,score,pos,hm,keep⟩ := ext
  let f := e.thenMap scale2
  have old : P.map f.emb = plane (L.map twice) := by
    rw [← plane_twice,← shape,map_map]
    rfl
  have child : insert (f.emb v) (plane (L.map twice)) = (insert v P).map f.emb := by
    rw [← old,map_insert]
  have new : f.emb v ∉ plane (L.map twice) := by rw [← old]; simp [fresh]
  have live : 0 < degree (triangles (insert (f.emb v) (plane (L.map twice)))) (f.emb v) := by
    rw [child,f.degree_eq]
    exact pos
  obtain ⟨z,hz,he,bound⟩ := increment new live
  have distinct : z ∉ L.map twice := by
    intro inside
    exact new (he ▸ (show embed z ∈ plane (L.map twice) from
      mem_map_of_mem _ (List.mem_toFinset.mpr inside)))
  have rep : (insert v P).map f.emb = plane (z :: L.map twice) := by
    rw [← child,← he]
    simp [plane]
  have len := congrArg Finset.card shape
  rw [card_map,plane,card_map] at len
  have cap : threshold (L.toFinset.card + 1) ≤ (faces L).card + (Bag.build (places L)).get z := by
    rw [child,f.score,faces_score] at bound
    rw [← len,Bag.get_build]
    exact score.trans bound
  unfold withNext
  refine List.any_eq_true.mpr ⟨z,List.mem_dedup.mpr hz,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [← len] at cap ⊢
  exact ⟨⟨⟨by simp [distinct],cap⟩,minimum_of_image rep he.symm score pos hm⟩,ok rep keep⟩

theorem viable_of_two {L : List ZPoint} {P : Finset Point} {e : SimMap}
    (shape : P.map e.emb = plane L) (size : P.card = 8)
    (gate : 12 ≤ (triangles P).card) (ext : TwoSteps P) : viable L = true := by
  have len := congrArg Finset.card shape
  rw [card_map,plane,card_map] at len
  have score : (faces L).card = (triangles P).card := by rw [← faces_score,← shape,e.score]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨len.symm.trans size,score.symm ▸ gate⟩,?_⟩
  refine withNext_of_hasNext shape ext ?_
  intro R K g eq h
  exact withNext_of_hasNext eq h (fun _ _ => rfl)

#print axioms faces_score
#print axioms uses_eq
#print axioms viable_of_two

end Cert
end Triangles16
