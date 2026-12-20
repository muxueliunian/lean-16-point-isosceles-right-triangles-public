import Triangles16.Viable
import Triangles16.SharedFrame

/-! 八点种子的无条件覆盖。无须假设起点在格点上，无须九点例外清单。 -/
namespace Triangles16.Cert
open Finset Witness

abbrev Shapes := List (List ZPoint)

def Listed (C : Shapes) (P : Finset Point) : Prop :=
  ∃ L ∈ C, ∃ e : SimMap, P.map e.emb = plane L

theorem Listed.mono {C D : Shapes} {P : Finset Point} (h : Listed C P)
    (incl : ∀ L ∈ C, L ∈ D) : Listed D P := by
  obtain ⟨L,mem,e,rep⟩ := h
  exact ⟨L,incl L mem,e,rep⟩

def doubleSeeds : Shapes :=
  (cores 5 5 ++ cores 6 10).flatMap doubleCandidates

def sharedSeeds : Shapes := (cores 5 8).flatMap SharedFrame.candidates

def exceptionalSeeds : Shapes := doubleSeeds ++ sharedSeeds

theorem exceptional_list {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) (ext : TwoSteps P) :
    Generated P ∨ Listed exceptionalSeeds P := by
  rcases core_cases size red score grow with g | ⟨B,h⟩ | ⟨B,h⟩
  · exact Or.inl g
  · have core : ∃ L ∈ cores 5 5 ++ cores 6 10, L.Nodup ∧ ∃ e : SimMap, B.map e.emb = plane L := by
      rcases h.2.2.2.1 with ⟨n,s⟩|⟨n,s⟩
      · obtain ⟨L,m,t⟩ := core_list h.2.1 n s (by decide)
        exact ⟨L,List.mem_append.mpr (Or.inl m),t⟩
      · obtain ⟨L,m,t⟩ := core_list h.2.1 n s (by decide)
        exact ⟨L,List.mem_append.mpr (Or.inr m),t⟩
    obtain ⟨L,m,no,e,r⟩ := core
    obtain ⟨Q,mem,f,eq⟩ := double_cover size red h no r
    exact Or.inr ⟨Q,List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨L,m,mem⟩)),f,eq⟩
  · obtain ⟨L,m,_,e,r⟩ := core_list h.2.1 h.2.2.2.1 h.2.2.2.2.1.ge (by decide)
    obtain ⟨Q,mem,f,eq⟩ := SharedFrame.cover size h ext r
    exact Or.inr ⟨Q,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨L,m,mem⟩)),f,eq⟩

/-- 按原始逐点路径列出，不作相似去重。本定义用于证明生成范围。 -/
def rawSeeds : Shapes := (ordinary 8 ++ exceptionalSeeds).filter viable

theorem Listed.viable {P : Finset Point} {C : Shapes} (h : Listed C P)
    (size : P.card = 8) (score : 12 ≤ (triangles P).card) (ext : TwoSteps P) :
    Listed (C.filter Cert.viable) P := by
  obtain ⟨L,m,e,r⟩ := h
  exact ⟨L,List.mem_filter.mpr ⟨m,viable_of_two r size score ext⟩,e,r⟩

/-- 八点的实坐标量词已由具体的整数列表覆盖。没有将列表的长度或得分视作已知。 -/
theorem seed_list {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) (ext : TwoSteps P) : Listed rawSeeds P := by
  apply Listed.viable _ size score ext
  rcases exceptional_list size red score grow ext with g | h
  · have start : Listed (ordinary P.card) P := ordinary_list g
    rw [size] at start
    exact start.mono fun _ m => List.mem_append.mpr (Or.inl m)
  · exact h.mono fun _ m => List.mem_append.mpr (Or.inr m)

#print axioms exceptional_list
#print axioms seed_list
end Triangles16.Cert
