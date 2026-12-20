import Triangles16.PinSeed
import Triangles16.DoubleFrame

/-! 把单位点对的逐轮补点转成全整数计算。三轮后坐标统一乘 8。 -/
namespace Triangles16.Cert
open Finset Witness Frame

def pool (L : List ZPoint) : List ZPoint := (L.map twice ++ places L).dedup

def pinCodes : ℕ → List ZPoint
  | 0 => [(0,0),(1,0)]
  | i+1 => pool (pinCodes i)

noncomputable section

private theorem old_pool {x : Point} {L : List ZPoint} (h : x ∈ plane L) :
    scale2.emb x ∈ plane (pool L) := by
  have hx := mem_map_of_mem scale2.emb h
  rw [plane_twice] at hx
  obtain ⟨z,hz,e⟩ := mem_map.mp hx
  exact mem_map.mpr ⟨z,List.mem_toFinset.mpr (by simp [pool,List.mem_toFinset.mp hz]),e⟩

private theorem new_pool {x : Point} {L : List ZPoint} {u v : ZPoint}
    (h : x ∈ sixThirds (embed u) (embed v)) (ne : embed u ≠ embed v)
    (pair : (u,v) ∈ pairs L) : scale2.emb x ∈ plane (pool L) := by
  have c := scale2.complete_pair ne h
  rw [scale2_embed,scale2_embed] at c
  obtain ⟨z,hz,e⟩ := cover_six _ _ _ c
  have p : z ∈ places L := List.mem_flatMap.mpr ⟨(u,v),pair,hz⟩
  exact mem_map.mpr ⟨z,List.mem_toFinset.mpr (by simp [pool,p]),e⟩

theorem step_pool (L : List ZPoint) :
    (step (plane L)).map scale2.emb ⊆ plane (pool L) := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  rcases mem_union.mp hx with h | h
  · exact old_pool h
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp h
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hv
  by_cases eq : p = q
  · subst q
    have same : x = embed p := by
      have e1 : quarter (embed p) (embed p) = embed p := by simp [quarter]
      have e2 : clockwise (embed p) (embed p) = embed p := by simp [clockwise]
      have e3 : rotationCenter (embed p) (embed p) = embed p := by
        apply Prod.ext <;> simp [rotationCenter]
      simpa [sixThirds,e1,e2,e3] using h
    rw [same]
    exact old_pool (mem_map_of_mem _ hp)
  rcases DoubleFrame.order (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) eq with o | o
  · exact new_pool h (embed.injective.ne eq) o
  · have rev : x ∈ sixThirds (embed q) (embed p) := by
      simpa only [sixThirds,mem_insert,mem_singleton,or_comm,or_assoc,or_left_comm] using h
    exact new_pool rev (embed.injective.ne (Ne.symm eq)) o

theorem reach_code (n : ℕ) :
    ∃ f : SimMap, (∀ x : Point, f.emb x = ((2:ℝ)^n * x.1, (2:ℝ)^n * x.2)) ∧
      (reach unitPair n).map f.emb ⊆ plane (pinCodes n) := by
  induction n with
  | zero =>
    let idMap : SimMap := ⟨Function.Embedding.refl _, 1, by norm_num, by simp⟩
    refine ⟨idMap, fun x => ?_, ?_⟩
    · simp [idMap]
    · simp [reach,unitPair,pinCodes,idMap,plane,DoubleFrame.embed_pair]
  | succ n ih =>
    obtain ⟨f,he,h⟩ := ih
    refine ⟨f.thenMap scale2, fun x => ?_, ?_⟩
    · change (2 * (f.emb x).1,2 * (f.emb x).2) = _
      rw [he,pow_succ]
      apply Prod.ext <;> dsimp <;> ring
    · have first := carry f h
      have second := (map_subset_map.mpr first : _ ⊆ (step (plane (pinCodes n))).map scale2.emb)
      rw [map_map] at second
      exact second.trans (step_pool _)

theorem get_code {a u b : Point} (r : b ∈ reach {a,u} 3) :
    ∃ m ∈ pinCodes 3, DoubleFrame.prod (DoubleFrame.diff u a) (embed m) =
      (8*(b.1-a.1),8*(b.2-a.2)) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (local_coordinates a u 3 r)
  obtain ⟨f,hf,h⟩ := reach_code 3
  obtain ⟨m,hm,e⟩ := mem_map.mp (h (mem_map_of_mem _ hz))
  refine ⟨m,List.mem_toFinset.mp hm,?_⟩
  rw [e,hf]
  apply Prod.ext <;> simp only [DoubleFrame.prod,DoubleFrame.diff,place] <;> ring

theorem get_code_two {a u b : Point} (r : b ∈ reach {a,u} 2) :
    ∃ m ∈ (pinCodes 2).map twice, DoubleFrame.prod (DoubleFrame.diff u a) (embed m) =
      (8*(b.1-a.1),8*(b.2-a.2)) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (local_coordinates a u 2 r)
  obtain ⟨f,hf,h⟩ := reach_code 2
  obtain ⟨m,hm,e⟩ := mem_map.mp (h (mem_map_of_mem _ hz))
  refine ⟨twice m,List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩,?_⟩
  rw [← scale2_embed,e,hf]
  have double (p : Point) : scale2.emb p = (2*p.1,2*p.2) := rfl
  rw [double]
  apply Prod.ext <;> simp only [DoubleFrame.prod,DoubleFrame.diff,place] <;> ring

#print axioms step_pool
#print axioms get_code

end
end Triangles16.Cert
