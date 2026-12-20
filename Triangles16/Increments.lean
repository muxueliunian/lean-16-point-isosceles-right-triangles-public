import Triangles16.IntegerSix

/-! 一次扩展的增量上界。不同点对可以补出同一新点，计数时保留这些重复。 -/
namespace Triangles16.Cert
open Finset Witness

def pairs : List ZPoint → List (ZPoint × ZPoint)
  | [] => []
  | a :: xs => xs.map (fun b => (a,b)) ++ pairs xs

private theorem has_pair {P : List ZPoint} {a b : ZPoint} (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) : (a,b) ∈ pairs P ∨ (b,a) ∈ pairs P := by
  induction P with
  | nil => simp at ha
  | cons c P ih =>
    rw [pairs]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨_, (List.mem_cons.mp hb).resolve_left ne.symm, rfl⟩)))
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,ha',rfl⟩)))
    exact (ih ha' hb').imp (fun h => List.mem_append.mpr (Or.inr h))
      (fun h => List.mem_append.mpr (Or.inr h))

/-- 候选坐标和对应旧点对。 -/
def tagged (P : List ZPoint) : List (ZPoint × ZPoint × ZPoint) :=
  (pairs P).flatMap fun ab => (six ab.1 ab.2).map fun z => (z,ab)

/-- 计数时只需保留候选点本身。 -/
def places (P : List ZPoint) : List ZPoint :=
  (pairs P).flatMap fun ab => six ab.1 ab.2

private theorem forget (P : List ZPoint) : (tagged P).map Prod.fst = places P := by
  simp [tagged, places, List.map_flatMap, Function.comp_def]

noncomputable section

def plane (P : List ZPoint) : Finset Point := P.toFinset.map embed

theorem plane_twice (P : List ZPoint) : (plane P).map scale2.emb = plane (P.map twice) := by
  induction P with
  | nil => simp [plane]
  | cons a P ih =>
    simp only [plane, List.toFinset_cons, map_insert, scale2_embed, List.map_cons] at ih ⊢
    rw [ih]

private def faceOf (x : ZPoint × ZPoint × ZPoint) : Finset Point :=
  {embed x.1, embed (twice x.2.1), embed (twice x.2.2)}

private theorem tagged_face {P : List ZPoint} {T : Finset Point} {v : Point}
    (ht : IsRightIsosceles T) (hv : v ∈ T)
    (sub : T.erase v ⊆ plane (P.map twice)) :
    ∃ x ∈ tagged P, embed x.1 = v ∧ faceOf x = T := by
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp
    (show 1 < (T.erase v).card by rw [card_erase_of_mem hv, ht.1]; decide)
  have lift (p) (hp : p ∈ T.erase v) : ∃ a ∈ P, embed (twice a) = p := by
    obtain ⟨d,hd,rfl⟩ := mem_map.mp (sub hp)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨a,ha,rfl⟩
  obtain ⟨a,ha,rfl⟩ := lift b hb
  obtain ⟨d,hd,rfl⟩ := lift c hc
  have via (i j : ZPoint) (hi : embed (twice i) ∈ T.erase v)
      (hj : embed (twice j) ∈ T.erase v) (ne : embed (twice i) ≠ embed (twice j))
      (hp : (i,j) ∈ pairs P) : ∃ x ∈ tagged P, embed x.1 = v ∧ faceOf x = T := by
    obtain ⟨ni,mi⟩ := mem_erase.mp hi
    obtain ⟨nj,mj⟩ := mem_erase.mp hj
    obtain ⟨p,hp',eq⟩ := pair_completion ht mi mj ne
    obtain ⟨z,hz,rfl⟩ := cover_six _ _ _ hp'
    rw [eq] at hv
    have vz := (mem_insert.mp hv).resolve_right (by simp [ni.symm,nj.symm])
    exact ⟨(z,i,j), List.mem_flatMap.mpr ⟨(i,j),hp,List.mem_map.mpr ⟨z,hz,rfl⟩⟩,
      vz.symm,eq.symm⟩
  rcases has_pair ha hd (fun e => bc (by rw [e])) with h | h
  · exact via _ _ hb hc bc h
  · exact via _ _ hc hb bc.symm h

/-- 若新点参与了三角形，它必是程序列出的候选，其新三角形数至多是出现次数。 -/
theorem increment {P : List ZPoint} {v : Point} (fresh : v ∉ plane (P.map twice))
    (pos : 0 < degree (triangles (insert v (plane (P.map twice)))) v) :
    ∃ z ∈ places P, embed z = v ∧
      (triangles (insert v (plane (P.map twice)))).card ≤
        (triangles (plane P)).card + (places P).count z := by
  let Q := plane (P.map twice)
  let F := triangles (insert v Q)
  let G := F.filter (fun T => v ∈ T)
  have lift (T) (hT : T ∈ G) : ∃ x ∈ tagged P, embed x.1 = v ∧ faceOf x = T := by
    obtain ⟨ht,hv⟩ := mem_filter.mp hT
    obtain ⟨sub,tri⟩ := (mem_triangles _ _).mp ht
    exact tagged_face tri hv fun i hi =>
      (mem_insert.mp (sub (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < G.card from pos)
  obtain ⟨x,hx,hv,_⟩ := lift T hT
  let M := (tagged P).filter (fun y => y.1 == x.1)
  have sub : G ⊆ M.toFinset.image faceOf := by
    intro U hU
    obtain ⟨y,hy,he,eq⟩ := lift U hU
    have e : y.1 = x.1 := embed.injective (he.trans hv.symm)
    exact mem_image.mpr ⟨y,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hy,by simp [e]⟩),eq⟩
  have len : M.length = (places P).count x.1 := by
    rw [← forget, List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  have old : dropPoint F v = triangles Q := by
    apply Finset.ext
    intro U
    rw [drop_complete (mem_triangles (insert v Q)) v U, erase_insert fresh, mem_triangles]
  have orig : (triangles Q).card = (triangles (plane P)).card := by
    unfold Q
    rw [← plane_twice, SimMap.score]
  have bd : degree F v ≤ (places P).count x.1 :=
    (card_le_card sub).trans (card_image_le.trans ((List.toFinset_card_le M).trans_eq len))
  have eq := drop_card F v
  rw [old, orig] at eq
  refine ⟨x.1,by rw [← forget]; exact List.mem_map.mpr ⟨x,hx,rfl⟩,hv,?_⟩
  exact eq.symm.le.trans (Nat.add_le_add_left bd _)

end
end Triangles16.Cert
