import Triangles16.Coverage
import Triangles16.Similarity

/-! 用一张有限代表表证明逐层上界所需的条件。表的实际内容及其核验尚未给出。 -/
namespace Triangles16
open Finset
noncomputable section
open scoped Classical

def triangles (P : Finset Point) : Family :=
  (P.powersetCard 3).filter IsRightIsosceles

theorem mem_triangles (P T : Finset Point) :
    T ∈ triangles P ↔ T ⊆ P ∧ IsRightIsosceles T := by
  rw [triangles, mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

theorem SimMap.score (e : SimMap) (P : Finset Point) :
    (triangles (P.map e.emb)).card = (triangles P).card := by
  rw [triangles, powersetCard_map, filter_map, card_map]
  unfold triangles
  congr 1
  exact filter_congr fun T _ => e.triangle T

/-- 六补点集合中的任意新点在相似映射下仍是合法补点，允许镜像。 -/
theorem SimMap.complete_pair (e : SimMap) {a b v : Point} (hne : a ≠ b)
    (h : v ∈ sixThirds a b) : e.emb v ∈ sixThirds (e.emb a) (e.emb b) := by
  have ht := (e.triangle _).mpr (completion_triangle hne h)
  simp only [map_insert, map_singleton] at ht
  have ne := e.emb.injective.ne hne
  obtain ⟨z,hz,eq⟩ := pair_completion ht (show e.emb a ∈ ({e.emb v,e.emb a,e.emb b} :
    Finset Point) by simp) (by simp) ne
  obtain ⟨va,vb,_⟩ := card_triple_eq_three_iff.mp ht.1
  have mem : e.emb v ∈ ({z,e.emb a,e.emb b} : Finset Point) := by rw [← eq]; simp
  have vz : e.emb v = z := (mem_insert.mp mem).resolve_right (by simp [va,vb])
  exact vz.symm ▸ hz

/-- C 中保留一个相似代表即可。 -/
def Represented (C : Finset (Finset Point)) (P : Finset Point) : Prop :=
  ∃ e : SimMap, P.map e.emb ∈ C

/-- 两个起点条件、一条有限扩展检查，以及各代表的实际得分检查。 -/
structure CatalogueChecks (C : Finset (Finset Point)) : Prop where
  start : initialTriangle ∈ C
  nine : ∀ P : Finset Point, P.card = 9 → Reduced P (triangles P) →
    17 ≤ (triangles P).card → Represented C P
  step : ∀ Q ∈ C, Q.card < 16 → ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
    ∀ z ∈ sixThirds a b, z ∉ Q →
      threshold (Q.card + 1) ≤ (triangles (insert z Q)).card → Represented C (insert z Q)
  bound : ∀ Q ∈ C, (triangles Q).card ≤ layerLimit Q.card

namespace CatalogueChecks
variable {C : Finset (Finset Point)} {P : Finset Point} {F : Family}

private theorem count_eq (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) :
    F = triangles P := Finset.ext fun T => (hf T).trans (mem_triangles P T).symm

private theorem add (checks : CatalogueChecks C) {v : Point}
    (rep : Represented C (P.erase v)) (hv : v ∈ P) (limit : P.card ≤ 16)
    (byPair : ∃ b ∈ P.erase v, ∃ c ∈ P.erase v, b ≠ c ∧ v ∈ sixThirds b c)
    (score : threshold P.card ≤ (triangles P).card) : Represented C P := by
  obtain ⟨e,he⟩ := rep
  obtain ⟨a,ha,b,hb,ne,hv'⟩ := byPair
  let Q := (P.erase v).map e.emb
  have old : Q.card + 1 = P.card := by
    unfold Q
    rw [card_map, card_erase_of_mem hv]
    have := card_pos.mpr (show P.Nonempty from ⟨v,hv⟩)
    omega
  have eq : insert (e.emb v) Q = P.map e.emb := by
    unfold Q
    rw [← map_insert,insert_erase hv]
  have fresh : e.emb v ∉ Q := by simp [Q]
  have hi : threshold (Q.card + 1) ≤ (triangles (insert (e.emb v) Q)).card := by
    rw [old,eq,e.score]
    exact score
  obtain ⟨f,hf⟩ := checks.step Q he (by omega) _ (mem_map_of_mem _ ha) _
    (mem_map_of_mem _ hb) (e.emb.injective.ne ne) _ (e.complete_pair ne hv') fresh hi
  rw [eq,map_map] at hf
  exact ⟨e.thenMap f,hf⟩

theorem covers (checks : CatalogueChecks C) (h : Reached P F) :
    F = triangles P ∧ Represented C P := by
  induction h with
  | @triangle P F size all score =>
    obtain ⟨T,hT⟩ := card_pos.mp score
    obtain ⟨sub,ht⟩ := (all T).mp hT
    have eq := eq_of_subset_of_card_le sub (by rw [size,ht.1])
    obtain ⟨e,he⟩ := triangle_frame (show IsRightIsosceles P from eq ▸ ht)
    exact ⟨count_eq all,e,by rw [he]; exact checks.start⟩
  | @nine P F size all red score =>
    have eq := count_eq all
    exact ⟨eq,checks.nine P size (eq ▸ red) (eq ▸ score)⟩
  | grow _ mem limit byPair all score ih =>
    have eq := count_eq all
    exact ⟨eq,checks.add ih.2 mem limit byPair (eq ▸ score)⟩

theorem search_bound (checks : CatalogueChecks C) : SearchBound := by
  intro P F h
  obtain ⟨eq,e,he⟩ := checks.covers h
  have bound := checks.bound _ he
  rw [e.score,card_map,← eq] at bound
  exact bound

/-- 从经过检查的代表表得到原题。此定理保留 checks 作为显式前提。 -/
theorem conjecture (checks : CatalogueChecks C) : Conjecture :=
  conjecture_of_layers checks.search_bound

/-- 若表中达到 97 分的十六点代表只有 Q，则一切达到 97 分的十六点集都可相似到 Q。 -/
theorem extremal (checks : CatalogueChecks C) {Q : Finset Point}
    (last : ∀ R ∈ C, R.card = 16 → 97 ≤ (triangles R).card → R = Q)
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) (hn : P.card = 16) (ht : 97 ≤ F.card) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = Q := by
  have ck := checks.search_bound
  obtain ⟨upper,cover⟩ := Coverage.upper_and_coverage (Coverage.upper_eight ck) ck
  obtain ⟨eq,e,he⟩ := checks.covers (cover P F hf hn ht)
  refine ⟨Nat.le_antisymm (upper P F hf hn) ht,e,last _ he (by rw [card_map,hn]) ?_⟩
  rw [e.score,← eq]
  exact ht

end CatalogueChecks
end
end Triangles16
