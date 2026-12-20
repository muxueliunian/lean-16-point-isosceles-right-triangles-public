import Triangles16.FiniteRun

/-! 允许分别验算任意重叠的子表。只要每个输入点集被覆盖，就能合并结论。 -/
namespace Triangles16.Cert
open Finset Witness

theorem run_cover {k : ℕ} {C : Shapes}
    (h : ∀ L ∈ C, ∃ D, L ∈ D ∧ run k D = true) : run k C = true := by
  induction k generalizing C with
  | zero =>
    rw [run]
    apply List.all_eq_true.mpr
    intro L m
    obtain ⟨D,hd,ok⟩ := h L m
    rw [run] at ok
    exact List.all_eq_true.mp ok L hd
  | succ k ih =>
    rw [run]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro L m
      obtain ⟨D,hd,ok⟩ := h L m
      rw [run] at ok
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 L hd
    · apply ih
      intro Q mq
      obtain ⟨R,mr,eq⟩ := mem_compact.mp mq
      obtain ⟨L,ml,gen⟩ := List.mem_flatMap.mp mr
      obtain ⟨D,hd,ok⟩ := h L ml
      rw [run] at ok
      exact ⟨_,mem_compact.mpr ⟨R,List.mem_flatMap.mpr ⟨L,hd,gen⟩,eq⟩,
        (Bool.and_eq_true_iff.mp ok).2⟩

theorem run_subset {k : ℕ} {C D : Shapes} (ok : run k D = true)
    (incl : ∀ L ∈ C, L ∈ D) : run k C = true :=
  run_cover fun L m => ⟨D,incl L m,ok⟩

theorem run_append {k : ℕ} {C D : Shapes}
    (a : run k C = true) (b : run k D = true) : run k (C ++ D) = true := by
  apply run_cover
  intro L m
  rcases List.mem_append.mp m with h|h
  · exact ⟨C,h,a⟩
  · exact ⟨D,h,b⟩

/-- 独立检查一个块，只需验证该块上界以及所有达标子行在已验收层中出现。 -/
def intoNext (k : ℕ) (C D : Shapes) : Bool :=
  C.all below && (compact (C.flatMap (rise (threshold (15-k))))).all D.contains

theorem run_step {k : ℕ} {C D : Shapes} (edge : intoNext k C D = true)
    (next : run k D = true) : run (k+1) C = true := by
  rw [run]
  obtain ⟨cap,sub⟩ := Bool.and_eq_true_iff.mp edge
  exact Bool.and_eq_true_iff.mpr ⟨cap,run_subset next fun L m =>
    List.contains_iff_mem.mp (List.all_eq_true.mp sub L m)⟩

def finalTable : Shapes := lastRows.map Prod.fst

set_option maxRecDepth 6000 in
private theorem row_limits : lastRows.all (fun r => decide (r.2 ≤ 85)) = true := by
  decide +kernel

/-- 复用 138 次内核检查中的重数和，不再重新展开补点树。 -/
theorem terminal_run : run 0 finalTable = true := by
  rw [run]
  apply List.all_eq_true.mpr
  intro L m
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  have check := List.all_eq_true.mp last_checked r hr
  simp only [lastOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
  obtain ⟨⟨⟨nodup,len,_⟩,mass⟩,_⟩ := check
  have lim : r.2 ≤ 85 := of_decide_eq_true (List.all_eq_true.mp row_limits r hr)
  have no := List.Nodup.of_map twice nodup
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.any_eq_true.mpr ⟨r,hr,by simp⟩⟩
  unfold below cap
  simp only [nodup,↓reduceIte,mass,List.toFinset_card_of_nodup no,len,decide_eq_true_eq]
  change 3 * r.2 / 3 ≤ 85
  omega

/-- 三个来源可以分别提交证明，合并时不要求来源之间互斥。 -/
theorem both_of_blocks
    (ordinaryOK : run 7 (compact (normalGrowth 5)) = true)
    (doubleOK : run 7 (compact (selectSeeds doubleSeeds)) = true)
    (sharedOK : run 7 (compact (selectSeeds sharedSeeds)) = true) :
    Conjecture ∧ ExtremalUnique := by
  apply both_of_audit
  apply run_cover
  intro L m
  obtain ⟨R,hR,eq⟩ := mem_compact.mp m
  rcases List.mem_append.mp hR with h|h
  · exact ⟨_,mem_compact.mpr ⟨R,h,eq⟩,ordinaryOK⟩
  rcases List.mem_append.mp h with h|h
  · exact ⟨_,mem_compact.mpr ⟨R,h,eq⟩,doubleOK⟩
  · exact ⟨_,mem_compact.mpr ⟨R,h,eq⟩,sharedOK⟩

#print axioms terminal_run
#print axioms run_step
#print axioms both_of_blocks
end Triangles16.Cert
