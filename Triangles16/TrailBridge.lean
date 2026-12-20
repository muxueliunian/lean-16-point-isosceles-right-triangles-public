import Triangles16.ElevenProof
import Triangles16.GridExtension
import Triangles16.SevenPrefix

/-!
十二点以前的门槛路径以一个带 Safe 证明的十二点代表为终点。
普通分支从一个三角形出发，双锚分支只定位到七点或八点，不展开整张种子表。
-/
namespace Triangles16.Cert.Trail
open Finset Witness

abbrev Finish := Backed 3
abbrev gates : List ℕ := [17,23,30,40]

def leaf (r : Grid.Checked 3) : Row Finish [] where
  pts := r.pts
  proof _ e eq := by
    rw [Valid]
    exact ⟨_,r.safe,e,eq⟩

private theorem add {P S : Finset Point} {v : Point} {k : ℕ} (old : Backed (k+1) P)
    (hv : v ∈ S) (eq : S.erase v = P) (pos : 0 < degree (triangles S) v)
    (gate : threshold (15-k) ≤ (triangles S).card) : Backed k S := by
  obtain ⟨L,ok,e,rep⟩ := old
  rw [← eq] at rep
  exact ok.advance rep hv (recover_vertex (mem_triangles S) pos) gate

/-- 旧的八至十一点分块仍可原样使用，包括不在快速网格内的八点行。 -/
def fromEight (r : Grid.Checked 7) : Row Finish gates where
  pts := r.pts
  proof P e eq := by
    have h8 : Backed 7 P := ⟨_,r.safe,e,eq⟩
    unfold gates
    rw [Valid]
    intro A a ha ea da sa
    have h9 := add (k := 6) h8 ha ea da sa
    rw [Valid]
    intro B b hb eb db sb
    have h10 := add (k := 5) h9 hb eb db sb
    rw [Valid]
    intro C c hc ec dc sc
    have h11 := add (k := 4) h10 hc ec dc sc
    rw [Valid]
    intro D d hd ed dd sd
    rw [Valid]
    exact add (k := 3) h11 hd ed dd sd

/-- 每个互异点数符合要求的候选都要交给一条已证明的路径。 -/
def Covered (n : ℕ) (cuts : List ℕ) (C : Shapes) : Prop :=
  ∀ L ∈ C, L.toFinset.card = n →
    ∃ r : Row Finish cuts, ∃ t : Transform, t.check L r.pts = true

theorem Covered.use {n : ℕ} {cuts : List ℕ} {C : Shapes} (all : Covered n cuts C)
    {P : Finset Point} (size : P.card = n) (h : Listed C P) : Valid Finish cuts P := by
  obtain ⟨L,m,e,eq⟩ := h
  have card := congrArg Finset.card eq
  rw [card_map,size,plane,card_map] at card
  obtain ⟨r,t,ok⟩ := all L m card.symm
  obtain ⟨f,hf⟩ := Transform.sound ok
  apply r.proof P (e.thenMap f)
  change P.map (e.emb.trans f.emb) = _
  rw [← map_map,eq]
  exact hf

/-- 通过九点换删后，仅需三类入口，无须共同锚点表。 -/
structure Roots : Prop where
  normal : ∀ P, IsRightIsosceles P → Valid Finish ([0,0,0,0,12] ++ gates) P
  five : ∀ L ∈ cores 5 5, Covered 7 (12 :: gates) (DoubleFrame.frames L)
  six : ∀ L ∈ cores 6 10, Covered 8 gates (DoubleFrame.frames L)

/-- 七点时保留至少七分。五核和六核的两种双锚入口不变。 -/
structure DenseRoots : Prop where
  normal : ∀ P, IsRightIsosceles P → Valid Finish ([0,0,0,7,12] ++ gates) P
  five : ∀ L ∈ cores 5 5, Covered 7 (12 :: gates) (DoubleFrame.frames L)
  six : ∀ L ∈ cores 6 10, Covered 8 gates (DoubleFrame.frames L)

theorem Roots.dense (cover : Roots) : DenseRoots where
  five := cover.five
  six := cover.six
  normal P tri := by
    have path := cover.normal P tri
    simp only [List.cons_append,List.nil_append,Valid] at path ⊢
    intro A a ha ea pa sa B b hb eb pb sb C c hc ec pc sc D d hd ed pd _
    exact path A a ha ea pa sa B b hb eb pb sb C c hc ec pc sc D d hd ed pd (Nat.zero_le _)

/-- 保留旧的四项输入接口。 -/
structure Sources : Prop extends Roots where
  shared : Covered 8 gates sharedSeeds

private theorem early (cover : DenseRoots) {P : Finset Point} (g : Generated P)
    (size : P.card ≤ 6) :
    Valid Finish (List.replicate (6 - P.card) 0 ++ (7 :: 12 :: gates)) P := by
  induction g with
  | triangle ht => rw [ht.1]; exact cover.normal _ ht
  | @grow P v old fresh pair ih =>
    rw [card_insert_of_notMem fresh] at size ⊢
    have prev := ih (by omega)
    rw [show 6 - P.card = 6 - (P.card + 1) + 1 by omega,
        List.replicate_succ,List.cons_append,Valid] at prev
    exact prev _ v (mem_insert_self _ _) (erase_insert fresh)
      ((old.grow fresh pair).reduced v (mem_insert_self _ _)) (Nat.zero_le _)

private theorem finish_eight {P S : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (sub : S ⊆ P) (n : S.card = 7) (ready : Valid Finish (12 :: gates) S) :
    Valid Finish gates P := by
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (P \ S).card = 1 by rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨vp,vs⟩ := mem_sdiff.mp (show v ∈ P \ S by rw [hv]; simp)
  have total := union_sdiff_of_subset sub
  rw [hv,union_comm,singleton_union] at total
  rw [Valid] at ready
  exact ready P v vp (by rw [← total,erase_insert vs]) (red v vp) score

private theorem direct (cover : DenseRoots) {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) (skip : ¬ ∃ B, CommonAnchor P B) : Valid Finish gates P := by
  have select : SevenPrefix P ∨ ∃ B, DoubleAnchor P B := by
    rcases core_cases size red score grow with g | dbl | common
    · exact seven_or_double size score grow g
    · exact Or.inr dbl
    · exact (skip common).elim
  rcases select with ⟨S,sub,g,n,high⟩ | ⟨B,h⟩
  · apply finish_eight size red score sub n
    clear sub
    cases g with
    | triangle ht => have := ht.1; omega
    | @grow Q x old fresh pair =>
      rw [card_insert_of_notMem fresh] at n
      have len : Q.card = 6 := by omega
      have prev := early cover old len.le
      rw [len] at prev
      change Valid Finish (7 :: 12 :: gates) Q at prev
      rw [Valid] at prev
      exact prev _ x (mem_insert_self _ _) (erase_insert fresh)
        ((old.grow fresh pair).reduced x (mem_insert_self _ _)) high
  · rcases h.2.2.2.1 with ⟨b,s⟩ | ⟨b,s⟩
    · obtain ⟨L,m,_,e,eq⟩ := core_list h.2.1 b s (by decide)
      obtain ⟨S,sub,len,Q,mq,f,hf⟩ := DoubleFrame.frame_cover h eq
      exact finish_eight size red score sub (by omega)
        ((cover.five L m).use (by omega) ⟨Q,mq,f,hf⟩)
    · obtain ⟨L,m,_,e,eq⟩ := core_list h.2.1 b s (by decide)
      obtain ⟨S,sub,len,Q,mq,f,hf⟩ := DoubleFrame.frame_cover h eq
      rw [eq_of_subset_of_card_le sub (by omega)] at hf
      exact (cover.six L m).use size ⟨Q,mq,f,hf⟩

/-- 共同锚点八点集的每一个达标九点扩张都可换成另一条路径。
这里的原加点不必在九点集中度数最小。 -/
theorem DenseRoots.eight (cover : DenseRoots) {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) : Valid Finish gates P := by
  by_cases h : ∃ B, CommonAnchor P B
  · obtain ⟨B,h⟩ := h
    unfold gates
    rw [Valid]
    intro Q y hy eq _ high
    have n : Q.card = 9 := by
      rw [← eq,card_erase_of_mem hy] at size
      omega
    rw [← eq] at h
    obtain ⟨z,hz,hm,skip,good⟩ := choose_minimum_nine n high
    have low := Exchange.common_min_degree n high hy h z hz
    have safe := reduced_drop (m := 15) (mem_triangles Q) hz hm
      (fun _ hw ne => twin_bound (mem_triangles Q) hz hw ne) (Or.inl low)
    rw [erase_triangles] at safe
    have old := direct cover (by rw [card_erase_of_mem hz,n]) safe good
      (canGrow_erase hz hm (by rw [n]; exact high)) skip
    unfold gates at old
    rw [Valid] at old
    exact old Q z hz rfl (by omega) high
  exact direct cover size red score grow h

theorem Roots.eight (cover : Roots) {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) : Valid Finish gates P :=
  cover.dense.eight size red score grow

theorem Sources.eight (cover : Sources) {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) (_ext : TwoSteps P) : Valid Finish gates P :=
  cover.toRoots.eight size red score grow

private def Prepared (P : Finset Point) : Prop :=
  (8 ≤ P.card ∧ P.card ≤ 11 ∧ Valid Finish (gates.drop (P.card-8)) P) ∨
  (12 ≤ P.card ∧ P.card ≤ 15 ∧ Backed (15-P.card) P) ∨
  (P.card = 16 ∧ (triangles P).card = 97 ∧ ∃ e : SimMap, P.map e.emb = sample.map embed)

private theorem checks (cover : DenseRoots) : FilteredChecks Prepared where
  seed P size red score grow _ := by
    exact Or.inl ⟨size.ge,by omega,by rw [size]; exact cover.eight size red score grow⟩
  step P v hv low high gate _ pair old _ := by
    have sz := card_erase_of_mem hv
    rcases old with ⟨_,lim,path⟩ | ⟨_,_,L,ok,e,rep⟩ | ⟨big,_⟩
    · have pos : 0 < degree (triangles P) v := by
        obtain ⟨b,hb,c,hc,ne,p⟩ := pair
        exact card_pos.mpr ⟨{v,b,c},mem_filter.mpr ⟨(mem_triangles _ _).mpr
          ⟨by simp [insert_subset_iff,hv,(mem_erase.mp hb).2,(mem_erase.mp hc).2],
           completion_triangle ne p⟩,by simp⟩⟩
      have cut : gates.drop ((P.erase v).card-8) =
          threshold P.card :: gates.drop (P.card-8) := by
        rw [sz]
        have cases : P.card = 9 ∨ P.card = 10 ∨ P.card = 11 ∨ P.card = 12 := by omega
        rcases cases with n|n|n|n <;> rw [n] <;> rfl
      rw [cut,Valid] at path
      have ready := path P v hv rfl pos gate
      by_cases n : P.card = 12
      · rw [n] at ready
        change Valid Finish [] _ at ready
        rw [Valid] at ready
        exact Or.inr (Or.inl ⟨n.ge,by omega,by rw [n]; exact ready⟩)
      exact Or.inl ⟨by omega,by omega,ready⟩
    · by_cases last : P.card = 16
      · rw [show 15 - (P.erase v).card = 0 by omega,Safe] at ok
        rw [last] at gate
        have listed : Listed finalTable (P.erase v) := ⟨L,ok,e,rep⟩
        exact Or.inr (Or.inr ⟨last,classify_of_listed_deletion (mem_triangles P) hv
          (final_row listed terminal_run) gate⟩)
      rw [show 15 - (P.erase v).card = (15 - P.card) + 1 by omega] at ok
      refine Or.inr (Or.inl ⟨by omega,by omega,ok.advance rep hv pair ?_⟩)
      rw [show 15 - (15 - P.card) = P.card by omega]
      exact gate
    · omega
  bound P h := by
    rcases h with ⟨lo,hi,_⟩ | ⟨_,hi,L,ok,e,rep⟩ | ⟨n,s,_⟩
    · have cases : P.card = 8 ∨ P.card = 9 ∨ P.card = 10 ∨ P.card = 11 := by omega
      rcases cases with n|n|n|n <;> rw [n]
      · exact upper_eight _ _ (mem_triangles P) n
      · exact upper_nine _ _ (mem_triangles P) n
      · exact upper_ten _ _ (mem_triangles P) n
      · exact upper_eleven _ _ (mem_triangles P) n
    · cases hk : 15 - P.card with
      | zero =>
        rw [hk,Safe] at ok
        exact run_bound (show Listed finalTable P from ⟨L,ok,e,rep⟩) terminal_run
      | succ k =>
        rw [hk,Safe,← rep,e.score,show 14-k = P.card by omega] at ok
        exact ok.1
    · rw [n,s]; decide

theorem both_of_dense (cover : DenseRoots) : Conjecture ∧ ExtremalUnique := by
  have c := checks cover
  refine ⟨c.conjecture,?_⟩
  intro P F size hf score
  rw [family_eq hf] at score
  rcases (c.sixteen P size score.ge).1 with ⟨_,lim,_⟩ | ⟨_,lim,_⟩ | ⟨_,_,rep⟩
  · omega
  · omega
  · exact rep

theorem both_of_roots (cover : Roots) : Conjecture ∧ ExtremalUnique :=
  both_of_dense cover.dense

theorem both_of_sources (cover : Sources) : Conjecture ∧ ExtremalUnique :=
  both_of_roots cover.toRoots

#print axioms DenseRoots.eight
#print axioms both_of_dense
#print axioms Roots.eight
#print axioms both_of_roots
#print axioms Sources.eight
#print axioms both_of_sources
end Triangles16.Cert.Trail
