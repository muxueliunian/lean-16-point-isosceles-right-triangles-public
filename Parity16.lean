import Parity16.Closing
import Parity16.Projection
import Parity16.Details
import Parity16.Sums

/-! Isosceles right triangles on sixteen points. The proof follows
docs/PARITY-en.md. The lattice reduction, free maxima, three terminal
splits and the count for the displayed set are connected here. -/
namespace Triangles16.Parity
open Hand Finset

/-- The lower bound, by summing the labels in the figure. -/
theorem lower : 97 ∈ attainableCounts :=
  ⟨W,faces W,W_card,fun _ => mem_faces,Profiles.figure.2⟩

/-- Every sixteen-point real set reaching the threshold is forced. -/
theorem at_least (S : Cloud) (n : S.card = 16) (high : 97 ≤ score S) :
    Fits S diamond :=
  reduce_to_lattice lattice_case S n high

theorem classify (S : Cloud) (n : S.card = 16) :
    (faces S).card = 97 ↔ ∃ e : SimMap, S.map e.emb = W := by
  constructor
  · intro t
    exact at_least S n (by rw [score_eq,t])
  rintro ⟨e,he⟩
  rw [← score_eq,← score_map e,he,score_eq]
  exact Profiles.figure.2

theorem upper_sixteen (S : Cloud) (n : S.card = 16) : (faces S).card ≤ 97 := by
  by_contra! high
  have fit := at_least S n (by rw [score_eq]; exact high.le)
  exact high.ne ((classify S n).mpr fit).symm

theorem maximum_sixteen_unique : Conjecture ∧ Unique := by
  refine ⟨⟨lower,?_⟩, fun S n sc => at_least S n sc.ge⟩
  rintro _ ⟨S,F,n,hF,rfl⟩
  have e : F = faces S := by ext T; rw [hF,mem_faces]
  rw [e]
  exact upper_sixteen S n

theorem similar_extremizers {S T : Cloud} (s : S.card = 16) (t : T.card = 16)
    (x : (faces S).card = 97) (y : (faces T).card = 97) :
    ∃ e : SimMap, S.map e.emb = T := by
  obtain ⟨a,ha⟩ := (classify S s).mp x
  obtain ⟨b,hb⟩ := (classify T t).mp y
  exact SimMap.of_common_image a b (ha.trans hb.symm)

#check maximum_sixteen_unique
#print axioms maximum_sixteen_unique
#print axioms classify
#print axioms similar_extremizers
end Triangles16.Parity
