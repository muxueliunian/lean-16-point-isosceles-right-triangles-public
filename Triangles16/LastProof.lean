import Triangles16.LastBound
import Triangles16.LastCheck
import Triangles16.Filtered

/-! 任意加一点的上界，以及只剩十五点覆盖条件的归约。 -/
namespace Triangles16

def Listed15 (P : Finset Point) : Prop :=
  ∃ r ∈ Cert.lastRows, ∃ e : SimMap, P.map e.emb = Cert.plane r.1

/-- 这里不对所加点的坐标、度数或旋转方向作任何限制。 -/
theorem upper_of_listed_deletion {P : Finset Point} {F : Family} {v : Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hv : v ∈ P) (listed : Listed15 (P.erase v)) : F.card ≤ 97 := by
  obtain ⟨r,hr,e,he⟩ := listed
  rw [Cert.family_eq hf]
  exact Cert.last_bound (List.all_eq_true.mp Cert.last_checked r hr) hv he

/-- 只为排除 98 个以上时，最低度删除后至少还剩 80 个。 -/
theorem conjecture_of_fifteen
    (cover : ∀ Q : Finset Point, Q.card = 15 → 80 ≤ (triangles Q).card → Listed15 Q) :
    Conjecture := by
  refine ⟨attainable_97, ?_⟩
  rintro n ⟨P,F,hn,hf,rfl⟩
  by_contra! high
  obtain ⟨v,hv,_,bound⟩ := exists_drop hf (by omega)
  rw [hn, Cert.family_eq (drop_complete hf v)] at bound
  have old := cover (P.erase v) (by rw [Finset.card_erase_of_mem hv,hn]) (by omega)
  exact high.not_ge (upper_of_listed_deletion hf hv old)

/-- 等号分类包括实际坐标。任意达标实点集经允许镜像的相似变换映到下界见证。 -/
def ExtremalUnique : Prop :=
  ∀ (P : Finset Point) (F : Family), P.card = 16 →
    (∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T) → F.card = 97 →
    ∃ e : SimMap, P.map e.emb = Witness.sample.map Witness.embed

/-- 不限定新点是最低度点，任意一次删除命中清单就能判定上界和等号。 -/
theorem classify_of_listed_deletion {P : Finset Point} {F : Family} {v : Point}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hv : v ∈ P) (listed : Listed15 (P.erase v)) (high : 97 ≤ F.card) :
    F.card = 97 ∧ ∃ e : SimMap, P.map e.emb = Witness.sample.map Witness.embed := by
  obtain ⟨r,hr,e,he⟩ := listed
  rw [Cert.family_eq hf] at high ⊢
  exact Cert.last_classify (List.all_eq_true.mp Cert.last_checked r hr) hv he high

/-- 覆盖 79 分以上十五点即可同时推出最大值与唯一性。 -/
theorem both_of_fifteen
    (cover : ∀ Q : Finset Point, Q.card = 15 → 79 ≤ (triangles Q).card → Listed15 Q) :
    Conjecture ∧ ExtremalUnique := by
  refine ⟨conjecture_of_fifteen fun Q hn ht => cover Q hn (by omega), ?_⟩
  intro P F hn hf score
  obtain ⟨v,hv,_,bound⟩ := exists_drop hf (by omega)
  rw [hn,score,Cert.family_eq (drop_complete hf v)] at bound
  have listed := cover (P.erase v) (by rw [Finset.card_erase_of_mem hv,hn]) (by omega)
  exact (classify_of_listed_deletion hf hv listed score.ge).2

#print axioms classify_of_listed_deletion
#print axioms both_of_fifteen
#print axioms upper_of_listed_deletion
#print axioms conjecture_of_fifteen
end Triangles16
