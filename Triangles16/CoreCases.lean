import Triangles16.CoreFive
import Triangles16.EightStart
import Triangles16.SmallProof

/-!
由八点生成核得到几何定位的三种分支。核外点对在核中至多有两个补点。
若这项上界从未取等，核只能有五点，另外三个点与核内同一个锚点形成四个三角形。
-/
namespace Triangles16
open Finset

/-- 核外一对点有两个不同的核内补点。 -/
def DoubleAnchor (P B : Finset Point) : Prop :=
  B ⊆ P ∧ Generated B ∧ CoreClosed P B ∧
  ((B.card = 5 ∧ 5 ≤ (triangles B).card) ∨ (B.card = 6 ∧ 10 ≤ (triangles B).card)) ∧
  ∃ u ∈ P \ B, ∃ v ∈ P \ B, u ≠ v ∧
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a ∈ sixThirds u v ∧ b ∈ sixThirds u v

/-- 核外的三个点与同一个核内点形成四个三角形。 -/
def CommonAnchor (P B : Finset Point) : Prop :=
  B ⊆ P ∧ Generated B ∧ CoreClosed P B ∧ B.card = 5 ∧
    (triangles B).card = 8 ∧ (triangles P).card = 12 ∧
    ∃ o ∈ B, (triangles (insert o (P \ B))).card = 4

namespace CoreCases

variable {P B E T : Finset Point}

/-- 对一个核外点对 E，记录恰好用它作为核外部分的三角形。 -/
noncomputable def fiber (P B E : Finset Point) :=
  (triangles P).filter fun T => T \ B = E

private theorem outside (closed : CoreClosed P B) (ht : T ∈ triangles P) (nb : ¬ T ⊆ B) :
    T \ B ⊆ P \ B ∧ 2 ≤ (T \ B).card := by
  obtain ⟨s,t⟩ := (mem_triangles P T).mp ht
  have low : ¬ 2 ≤ (T ∩ B).card := fun two => nb (closed T ht two)
  have := card_sdiff_add_card_inter T B
  have := t.1
  exact ⟨sdiff_subset_sdiff s (Subset.refl _),by omega⟩

private theorem outer_pair (n : E.card = 2) :
    ∃ u ∈ E, ∃ v ∈ E, u ≠ v ∧ E = {u,v} := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  have s : ({u,v} : Finset Point) ⊆ E := insert_subset hu (singleton_subset_iff.mpr hv)
  exact ⟨u,hu,v,hv,ne,(eq_of_subset_of_card_le s (by rw [n,card_pair ne])).symm⟩

private theorem fiber_bound (sub : B ⊆ P) (closed : CoreClosed P B)
    (he : E ∈ (P \ B).powersetCard 2) : (fiber P B E).card ≤ 2 := by
  obtain ⟨se,n⟩ := mem_powersetCard.mp he
  obtain ⟨u,hu,v,hv,ne,_⟩ := outer_pair n
  let Q := B ∪ E
  have sq : Q ⊆ P := union_subset sub (se.trans sdiff_subset)
  have small (T) (ht : T ∈ triangles Q) (nb : ¬ T ⊆ B) : T \ B = E := by
    obtain ⟨s,t⟩ := (mem_triangles Q T).mp ht
    have two := (outside closed ((mem_triangles P T).mpr ⟨s.trans sq,t⟩) nb).2
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    exact (mem_union.mp (s (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have twins (T) (ht : T ∈ triangles Q) : u ∈ T ↔ v ∈ T := by
    by_cases h : T ⊆ B
    · exact iff_of_false (fun a => (mem_sdiff.mp (se hu)).2 (h a))
        (fun b => (mem_sdiff.mp (se hv)).2 (h b))
    have inc : E ⊆ T := by rw [← small T ht h]; exact sdiff_subset
    exact iff_of_true (inc hu) (inc hv)
  have bound := twin_bound (mem_triangles Q) (mem_union_right B hu) (mem_union_right B hv) ne twins
  refine le_trans (card_le_card ?_) bound
  intro T ht
  obtain ⟨hT,h⟩ := mem_filter.mp ht
  have inc : E ⊆ T := by rw [← h]; exact sdiff_subset
  refine mem_filter.mpr ⟨(mem_triangles Q T).mpr ⟨?_,((mem_triangles P T).mp hT).2⟩,inc hu⟩
  intro x hx
  by_cases hb : x ∈ B
  · exact mem_union_left _ hb
  · exact mem_union_right _ (by rw [← h]; exact mem_sdiff.mpr ⟨hx,hb⟩)

private theorem two_anchors (he : E ∈ (P \ B).powersetCard 2)
    (many : 2 ≤ (fiber P B E).card) :
    ∃ u ∈ P \ B, ∃ v ∈ P \ B, u ≠ v ∧
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a ∈ sixThirds u v ∧ b ∈ sixThirds u v := by
  obtain ⟨se,n⟩ := mem_powersetCard.mp he
  obtain ⟨u,hu,v,hv,ne,_⟩ := outer_pair n
  have point (T) (ht : T ∈ fiber P B E) : ∃ a ∈ B, a ∈ sixThirds u v ∧ T = {a,u,v} := by
    obtain ⟨hT,h⟩ := mem_filter.mp ht
    have inc : E ⊆ T := by rw [← h]; exact sdiff_subset
    obtain ⟨a,ha,rfl⟩ := pair_completion ((mem_triangles P T).mp hT).2 (inc hu) (inc hv) ne
    refine ⟨a,?_,ha,rfl⟩
    by_contra bad
    have sub : ({a,u,v} : Finset Point) ⊆ ({a,u,v} : Finset Point) \ B := by
      have ban : ∀ x ∈ ({a,u,v} : Finset Point), x ∉ B := by
        simpa using And.intro bad (And.intro (mem_sdiff.mp (se hu)).2 (mem_sdiff.mp (se hv)).2)
      exact fun x hx => mem_sdiff.mpr ⟨hx,ban x hx⟩
    have := card_le_card sub
    rw [h,((mem_triangles P _).mp hT).2.1] at this
    omega
  obtain ⟨T,ht,U,hU,ne'⟩ := one_lt_card.mp (show 1 < (fiber P B E).card by omega)
  obtain ⟨a,ha,ca,ea⟩ := point T ht
  obtain ⟨b,hb,cb,eb⟩ := point U hU
  exact ⟨u,se hu,v,se hv,ne,a,ha,b,hb,fun ab => ne' (by rw [ea,eb,ab]),ca,cb⟩

private theorem score_bound (closed : CoreClosed P B) {m : ℕ}
    (limit : ∀ E ∈ (P \ B).powersetCard 2, (fiber P B E).card ≤ m) :
    (triangles P).card ≤ (triangles B).card + (triangles (P \ B)).card +
      (P \ B).card.choose 2 * m := by
  let C := P \ B
  let M := (C.powersetCard 2).biUnion (fiber P B)
  have sub : triangles P ⊆ triangles B ∪ triangles C ∪ M := by
    intro T ht
    obtain ⟨s,t⟩ := (mem_triangles P T).mp ht
    by_cases hb : T ⊆ B
    · exact mem_union_left _ (mem_union_left _ ((mem_triangles B T).mpr ⟨hb,t⟩))
    obtain ⟨sc,low⟩ := outside closed ht hb
    by_cases two : (T \ B).card = 2
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨T \ B,mem_powersetCard.mpr ⟨sc,two⟩,mem_filter.mpr ⟨ht,rfl⟩⟩)
    have := t.1
    have eq := eq_of_subset_of_card_le sdiff_subset (show T.card ≤ (T \ B).card by omega)
    exact mem_union_left _ (mem_union_right _ ((mem_triangles C T).mpr
      ⟨by rw [eq] at sc; exact sc,t⟩))
  have n : M.card ≤ (P \ B).card.choose 2 * m := by
    have h := sum_le_card_nsmul (C.powersetCard 2) (fun E => (fiber P B E).card) m limit
    rw [smul_eq_mul,card_powersetCard] at h
    exact card_biUnion_le.trans h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) n))

/-- 五核有八个内部三角形。若另一个闭集恰含两个核点，
则三个含这对核点的内部三元组都不可能是三角形。 -/
private theorem forbid_split {X : Finset Point} (sub : B ⊆ P) (n : B.card = 5)
    (many : (triangles B).card = 8) (closed : CoreClosed P X)
    (cut : (B ∩ X).card = 2) : False := by
  let bad := (B \ X).image fun z => insert z (B ∩ X)
  have bn : bad.card = 3 := by
    have inject : Set.InjOn (fun z => insert z (B ∩ X)) ↑(B \ X) := by
      intro z hz w _ e
      change insert z (B ∩ X) = insert w (B ∩ X) at e
      have h : z ∈ insert w (B ∩ X) := by rw [← e]; simp
      exact (mem_insert.mp h).resolve_right (fun hx => (mem_sdiff.mp hz).2 (mem_inter.mp hx).2)
    unfold bad
    rw [card_image_of_injOn inject]
    have := card_sdiff_add_card_inter B X
    omega
  have inc : bad ∪ triangles B ⊆ B.powersetCard 3 := by
    apply union_subset
    · intro T ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      obtain ⟨h,ne⟩ := mem_sdiff.mp hz
      exact mem_powersetCard.mpr ⟨insert_subset h inter_subset_left,by
        rw [card_insert_of_notMem (by simp [ne]),cut]⟩
    · intro T ht
      obtain ⟨s,t⟩ := (mem_triangles B T).mp ht
      exact mem_powersetCard.mpr ⟨s,t.1⟩
  have sep : Disjoint bad (triangles B) := by
    apply disjoint_left.mpr
    intro T ht hT
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨s,t⟩ := (mem_triangles B _).mp hT
    have h := (mem_triangles P _).mpr ⟨s.trans sub,t⟩
    have a : B ∩ X ⊆ insert z (B ∩ X) ∩ X :=
      subset_inter (subset_insert _ _) inter_subset_right
    have c := closed _ h (cut ▸ card_le_card a)
    exact (mem_sdiff.mp hz).2 (c (mem_insert_self _ _))
  have := card_le_card inc
  rw [card_union_of_disjoint sep,bn,many,card_powersetCard,n] at this
  exact (by decide : ¬ 3 + 8 ≤ (5 : ℕ).choose 3) this

/-- 一个可生成的四点集 D 已含三个外点。任何新的核点会产生与核交于两点的闭集。 -/
private theorem fixed_block {D : Finset Point} (sub : B ⊆ P) (n : B.card = 5)
    (many : (triangles B).card = 8) (closed : CoreClosed P B)
    (maximal : ∀ A ⊆ P, Generated A → A.card ≤ B.card)
    (cn : (P \ B).card = 3) (gd : Generated D) (sd : D ⊆ P)
    (dn : D.card = 4) (cd : P \ B ⊆ D) :
    triangles P ⊆ triangles B ∪ triangles D := by
  intro T ht
  obtain ⟨s,t⟩ := (mem_triangles P T).mp ht
  by_cases h : T ⊆ B
  · exact mem_union_left _ ((mem_triangles B T).mpr ⟨h,t⟩)
  apply mem_union_right
  apply (mem_triangles D T).mpr
  refine ⟨?_,t⟩
  by_contra miss
  obtain ⟨sc,two⟩ := outside closed ht h
  have i : T \ B ⊆ T ∩ D := subset_inter sdiff_subset (sc.trans cd)
  have low := two.trans (card_le_card i)
  have high : (T ∩ D).card < T.card :=
    Nat.lt_of_not_ge fun ge => miss (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left ge))
  have ts := t.1
  have cap : (T ∩ D).card = 2 := by omega
  have g := gd.extend t cap
  have q := union_subset sd s
  have five : (D ∪ T).card = 5 := by
    have hq := card_union_add_card_inter D T
    rw [inter_comm] at hq
    omega
  have close := g.closed q (fun A ha ga => (maximal A ha ga).trans (by omega))
  have eq : (D ∪ T) \ B = P \ B := by
    apply Subset.antisymm (sdiff_subset_sdiff q (Subset.refl _))
    intro x hx
    exact mem_sdiff.mpr ⟨mem_union_left _ (cd hx),(mem_sdiff.mp hx).2⟩
  have hq := card_sdiff_add_card_inter (D ∪ T) B
  rw [eq,inter_comm] at hq
  exact forbid_split sub n many close (by omega)

private theorem shared (sub : B ⊆ P) (g : Generated B) (closed : CoreClosed P B)
    (maximal : ∀ A ⊆ P, Generated A → A.card ≤ B.card)
    (n : B.card = 5) (cn : (P \ B).card = 3) (score : 12 ≤ (triangles P).card)
    (single : ∀ E ∈ (P \ B).powersetCard 2, (fiber P B E).card ≤ 1) :
    CommonAnchor P B := by
  let C := P \ B
  have lc := Coverage.upper_three _ _ (mem_triangles C) cn
  have lb := upper_four_to_eight.2.1 _ _ (mem_triangles B) n
  have ub := score_bound closed single
  rw [cn,show (3 : ℕ).choose 2 = 3 by decide] at ub
  change (triangles C).card ≤ 1 at lc
  change (triangles P).card ≤ (triangles B).card + (triangles C).card + 3 * 1 at ub
  have q : (triangles P).card = 12 := by omega
  have b : (triangles B).card = 8 := by omega
  have c : (triangles C).card = 1 := by omega
  have gc : Generated C := by
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (triangles C).card by omega)
    obtain ⟨s,t⟩ := (mem_triangles C T).mp ht
    have same := eq_of_subset_of_card_le s (by rw [t.1]; exact cn.le)
    exact same ▸ Generated.triangle t
  obtain ⟨T,ht,nb,nc⟩ : ∃ T ∈ triangles P, ¬ T ⊆ B ∧ ¬ T ⊆ C := by
    by_contra bad
    have cover : triangles P ⊆ triangles B ∪ triangles C := by
      intro T ht
      have t := ((mem_triangles P T).mp ht).2
      by_cases h : T ⊆ B
      · exact mem_union_left _ ((mem_triangles B T).mpr ⟨h,t⟩)
      exact mem_union_right _ ((mem_triangles C T).mpr
        ⟨Classical.byContradiction fun ne => bad ⟨T,ht,h,ne⟩,t⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    omega
  obtain ⟨s,t⟩ := (mem_triangles P T).mp ht
  obtain ⟨sc,low⟩ := outside closed ht nb
  have cut : (T ∩ C).card = 2 := by
    have le := low.trans (card_le_card (subset_inter (show T \ B ⊆ T from sdiff_subset) sc))
    have hi : (T ∩ C).card < T.card :=
      Nat.lt_of_not_ge fun ge => nc (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left ge))
    have := t.1
    change 2 ≤ (T ∩ C).card at le
    omega
  have one : (T \ C).card = 1 := by
    have := card_sdiff_add_card_inter T C
    have := t.1
    omega
  obtain ⟨o,ho⟩ := card_eq_one.mp one
  have oi : o ∈ T \ C := by rw [ho]; simp
  obtain ⟨ot,oc⟩ := mem_sdiff.mp oi
  have ob : o ∈ B := Classical.byContradiction fun no => oc (mem_sdiff.mpr ⟨s ot,no⟩)
  have gd := gc.extend t cut
  rw [← union_sdiff_self_eq_union,ho,union_comm,singleton_union] at gd
  have sd : insert o C ⊆ P := insert_subset (s ot) sdiff_subset
  have dn : (insert o C).card = 4 := by rw [card_insert_of_notMem oc]; exact congrArg (· + 1) cn
  have cov := fixed_block sub n b closed maximal cn gd sd dn (subset_insert _ _)
  have := (card_le_card cov).trans (card_union_le _ _)
  have := upper_four_to_eight.1 _ _ (mem_triangles (insert o C)) dn
  exact ⟨sub,g,closed,n,b,q,o,ob,show (triangles (insert o C)).card = 4 by omega⟩

private theorem no_tiny_outside (red : Reduced P (triangles P))
    (sub : B ⊆ P) (closed : CoreClosed P B) (diff : B ≠ P) :
    2 ≤ (P \ B).card := by
  have pos : 0 < (P \ B).card := by
    by_contra! bad
    exact diff (Subset.antisymm sub
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))))
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨xp,xb⟩ := mem_sdiff.mp hx
  obtain ⟨T,hT⟩ := card_pos.mp (red x xp)
  obtain ⟨ht,mem⟩ := mem_filter.mp hT
  obtain ⟨s,two⟩ := outside closed ht (fun inc => xb (inc mem))
  exact two.trans (card_le_card s)

private theorem six_two (closed : CoreClosed P B)
    (size : P.card = 8) (grow : CanGrow P) (n : B.card = 6) (cn : (P \ B).card = 2)
    (single : ∀ E ∈ (P \ B).powersetCard 2, (fiber P B E).card ≤ 1) : False := by
  have limit := single _ (mem_powersetCard.mpr ⟨Subset.refl _,cn⟩)
  have low (x) (hx : x ∈ P \ B) : degree (triangles P) x ≤ 1 := by
    refine le_trans (card_le_card ?_) limit
    intro T ht
    obtain ⟨hT,m⟩ := mem_filter.mp ht
    obtain ⟨s,two⟩ := outside closed hT (fun h => (mem_sdiff.mp hx).2 (h m))
    exact mem_filter.mpr ⟨hT,eq_of_subset_of_card_le s (by omega)⟩
  have tiny : (triangles (P \ B)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨s,t⟩ := (mem_triangles _ _).mp ht
    have := card_le_card s
    have := t.1
    omega
  have hi := upper_four_to_eight.2.2.1 _ _ (mem_triangles B) n
  have q := score_bound closed single
  rw [tiny,cn,show (2 : ℕ).choose 2 = 1 by decide] at q
  obtain ⟨u,hu,v,hv,ne,_⟩ := outer_pair cn
  have needed := grow u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 ne
  rw [size,show threshold (8 + 1) = 17 by rfl] at needed
  have := low u hu
  have := low v hv
  omega

end CoreCases
open CoreCases

/-- 八点层的三条定位路径。这里尚不需要实际的连续两次补点。 -/
theorem core_cases {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 12 ≤ (triangles P).card)
    (grow : CanGrow P) :
    Generated P ∨ (∃ B, DoubleAnchor P B) ∨ (∃ B, CommonAnchor P B) := by
  obtain ⟨B,sub,g,low,closed,maximal⟩ := maximal_core_eight size score
  by_cases eq : B = P
  · exact Or.inl (eq ▸ g)
  have pos := no_tiny_outside red sub closed eq
  have sz := card_sdiff_add_card_eq_card sub
  have sizes : (B.card = 5 ∧ (P \ B).card = 3) ∨ (B.card = 6 ∧ (P \ B).card = 2) := by omega
  right
  by_cases dbl : ∃ E ∈ (P \ B).powersetCard 2, 2 ≤ (fiber P B E).card
  · obtain ⟨E,he,h⟩ := dbl
    refine Or.inl ⟨B,sub,g,closed,?_,two_anchors he h⟩
    have cap := score_bound closed (fun _ he => fiber_bound sub closed he)
    have bare : (triangles (P \ B)).card ≤ (P \ B).card.choose 3 := by
      rw [← card_powersetCard]
      apply card_le_card
      intro T ht
      obtain ⟨s,t⟩ := (mem_triangles _ T).mp ht
      exact mem_powersetCard.mpr ⟨s,t.1⟩
    rcases sizes with ⟨b,c⟩ | ⟨b,c⟩
    · rw [c,show (3 : ℕ).choose 2 = 3 by decide] at cap
      rw [c,show (3 : ℕ).choose 3 = 1 by decide] at bare
      exact Or.inl ⟨b,by omega⟩
    · rw [c,show (2 : ℕ).choose 2 = 1 by decide] at cap
      rw [c,show (2 : ℕ).choose 3 = 0 by decide] at bare
      exact Or.inr ⟨b,by omega⟩
  · have single (E) (he : E ∈ (P \ B).powersetCard 2) : (fiber P B E).card ≤ 1 := by
      by_contra! bad
      exact dbl ⟨E,he,bad⟩
    rcases sizes with ⟨b,c⟩ | ⟨b,c⟩
    · exact Or.inr ⟨B,shared sub g closed maximal b c score single⟩
    · exact (six_two closed size grow b c single).elim

#print axioms core_cases

/-- 无孤点的八点集一旦达到十六分，整个集合都能从一个三角形逐点生成。
若最大生成核只含五点或六点，总分分别至多为十五或十三。 -/
theorem generated_sixteen_eight {P : Finset Point} (size : P.card = 8)
    (red : Reduced P (triangles P)) (score : 16 ≤ (triangles P).card) : Generated P := by
  obtain ⟨B,sub,g,low,closed,_⟩ := maximal_core_eight size (by omega)
  by_cases eq : B = P
  · exact eq ▸ g
  have pos := no_tiny_outside red sub closed eq
  have sz := card_sdiff_add_card_eq_card sub
  have sizes : (B.card = 5 ∧ (P \ B).card = 3) ∨ (B.card = 6 ∧ (P \ B).card = 2) := by omega
  have cap := score_bound closed (fun _ he => fiber_bound sub closed he)
  have bare : (triangles (P \ B)).card ≤ (P \ B).card.choose 3 := by
    rw [← card_powersetCard]
    apply card_le_card
    intro T ht
    obtain ⟨s,t⟩ := (mem_triangles _ T).mp ht
    exact mem_powersetCard.mpr ⟨s,t.1⟩
  rcases sizes with ⟨b,c⟩ | ⟨b,c⟩
  · have inner := upper_four_to_eight.2.1 _ _ (mem_triangles B) b
    rw [c,show (3 : ℕ).choose 2 = 3 by decide] at cap
    rw [c,show (3 : ℕ).choose 3 = 1 by decide] at bare
    omega
  · have inner := upper_four_to_eight.2.2.1 _ _ (mem_triangles B) b
    rw [c,show (2 : ℕ).choose 2 = 1 by decide] at cap
    rw [c,show (2 : ℕ).choose 3 = 0 by decide] at bare
    omega

#print axioms generated_sixteen_eight

/-- 六点核已经闭合时，不需要它在所有生成核中最大。 -/
theorem closed_six_double {P B : Finset Point} (size : P.card = 8)
    (score : 12 ≤ (triangles P).card) (grow : CanGrow P)
    (sub : B ⊆ P) (g : Generated B) (n : B.card = 6) (closed : CoreClosed P B) :
    DoubleAnchor P B := by
  have c : (P \ B).card = 2 := by rw [card_sdiff_of_subset sub,size,n]
  have high := score_bound closed (fun _ he => fiber_bound sub closed he)
  have small : (triangles (P \ B)).card ≤ (P \ B).card.choose 3 := by
    rw [← card_powersetCard]
    apply card_le_card
    intro T ht
    obtain ⟨s,t⟩ := (mem_triangles _ T).mp ht
    exact mem_powersetCard.mpr ⟨s,t.1⟩
  rw [c,show (2 : ℕ).choose 2 = 1 by decide] at high
  rw [c,show (2 : ℕ).choose 3 = 0 by decide] at small
  refine ⟨sub,g,closed,Or.inr ⟨n,by omega⟩,?_⟩
  by_contra miss
  apply six_two closed size grow n c
  intro E he
  by_contra! two
  exact miss (two_anchors he two)

#print axioms closed_six_double

end Triangles16
