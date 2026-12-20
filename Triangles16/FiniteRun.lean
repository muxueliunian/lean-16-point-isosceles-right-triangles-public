import Triangles16.Advance
import Triangles16.LastProof

/-! 只使用确定的整数列表和布尔运算作为最后的验算任务。 -/
namespace Triangles16.Cert
open Finset Witness

/-- 排除重合点以及上界不足十二的候选。 -/
def preselect (L : List ZPoint) : Bool :=
  decide (L.toFinset.card = 8 ∧ 12 ≤ cap L (Bag.build (places L)))

theorem Listed.preselected {C : Shapes} {P : Finset Point} (h : Listed C P)
    (size : P.card = 8) (gate : 12 ≤ (triangles P).card) :
    Listed (C.filter preselect) P := by
  obtain ⟨L,mem,e,he⟩ := h
  have n := congrArg Finset.card he
  rw [card_map,plane,card_map,size] at n
  have hi := cap_upper L
  rw [← he,e.score] at hi
  exact ⟨L,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨n.symm,gate.trans hi⟩⟩,e,he⟩

def selectSeeds (C : Shapes) : Shapes :=
  compact (C.filter preselect)

/-- 两步条件已用于证明共同锚点可定位。之后保留所有高分起点即可，
无须对每个八点集重复执行两轮最低度判定。 -/
def seeds : Shapes :=
  compact (normalGrowth 5 ++ (selectSeeds doubleSeeds ++ selectSeeds sharedSeeds))

theorem seeds_cover {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) (ext : TwoSteps P) : Listed seeds P := by
  apply Listed.compacted
  rcases exceptional_list size red score grow ext with g | ⟨L,m,e,he⟩
  · exact (ordinary_eight g size score).mono
      fun _ mem => List.mem_append.mpr (Or.inl mem)
  have usePart (C : Shapes) (h : L ∈ C) : Listed (selectSeeds C) P :=
    ((show Listed C P from ⟨L,h,e,he⟩).preselected size score).compacted
  rcases List.mem_append.mp m with m|m
  · exact (usePart doubleSeeds m).mono fun _ mh =>
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl mh)))
  · exact (usePart sharedSeeds m).mono fun _ mh =>
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr mh)))

def below (L : List ZPoint) : Bool :=
  decide (cap L (Bag.build (places L)) ≤ layerLimit L.toFinset.card)

def terminal (L : List ZPoint) : Bool :=
  below L && lastRows.any (fun r => r.1 == L)

/-- 参数是还需加几次点才能到十五点。最后只比对已验收的终层清单。 -/
def run : ℕ → Shapes → Bool
  | 0, C => C.all terminal
  | k+1, C => C.all below && run k (compact (C.flatMap (rise (threshold (15-k)))))

/-- 没有外部参数。此项的运行结果与其内核证明应当分开记录。 -/
def audit : Bool := run 7 seeds

private def Covered (P : Finset Point) : Prop :=
  (P.card ≤ 15 ∧ ∃ C, Listed C P ∧ run (15-P.card) C = true) ∨
  (P.card = 16 ∧ (triangles P).card = 97 ∧
    ∃ e : SimMap, P.map e.emb = sample.map embed)

theorem run_bound {C : Shapes} {P : Finset Point} {k : ℕ} (h : Listed C P)
    (ok : run k C = true) : (triangles P).card ≤ layerLimit P.card := by
  obtain ⟨L,m,e,r⟩ := h
  have b : below L = true := by
    cases k with
    | zero =>
      rw [run] at ok
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok L m)).1
    | succ k =>
      rw [run] at ok
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 L m
  have len := congrArg Finset.card r
  rw [card_map,plane,card_map] at len
  have capL := cap_upper L
  rw [← r,e.score] at capL
  rw [len]
  exact capL.trans (of_decide_eq_true b)

theorem final_row {C : Shapes} {P : Finset Point} (h : Listed C P)
    (ok : run 0 C = true) : Listed15 P := by
  obtain ⟨L,m,e,he⟩ := h
  rw [run] at ok
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok L m)).2
  obtain ⟨r,hr,hL⟩ := List.any_eq_true.mp test
  exact ⟨r,hr,e,by rw [eq_of_beq hL]; exact he⟩

private theorem checks (all : audit = true) : FilteredChecks Covered where
  seed P size red score grow ext := by
    exact Or.inl ⟨by omega,seeds,seeds_cover size red score grow ext,by rw [size]; exact all⟩
  step P v hv _ high gate _ pair old _ := by
    have sz := card_erase_of_mem hv
    rcases old with ⟨_,C,h,ok⟩ | ⟨big,_⟩
    · by_cases last : P.card = 16
      · rw [show 15 - (P.erase v).card = 0 by omega] at ok
        rw [last] at gate
        exact Or.inr ⟨last,classify_of_listed_deletion (mem_triangles P) hv
          (final_row h ok) gate⟩
      · rw [show 15 - (P.erase v).card = (15 - P.card) + 1 by omega,run,
          show 15 - (15 - P.card) = P.card by omega] at ok
        exact Or.inl ⟨by omega,_,h.advance hv pair gate,(Bool.and_eq_true_iff.mp ok).2⟩
    · omega
  bound P h := by
    rcases h with ⟨_,_,m,ok⟩ | ⟨n,s,_⟩
    · exact run_bound m ok
    · rw [n,s]; decide

/-- 这个定理保留一个封闭的布尔等式作为前提。没有假设任何实点集的覆盖定理。 -/
theorem both_of_audit (ok : audit = true) : Conjecture ∧ ExtremalUnique := by
  have c := checks ok
  refine ⟨c.conjecture,?_⟩
  intro P F size hf score
  rw [family_eq hf] at score
  rcases (c.sixteen P size score.ge).1 with ⟨small,_⟩ | ⟨_,_,rep⟩
  · omega
  · exact rep

#print axioms seeds_cover
#print axioms both_of_audit
end Triangles16.Cert
