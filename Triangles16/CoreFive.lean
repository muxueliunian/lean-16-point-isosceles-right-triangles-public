import Triangles16.Catalogue

/-!
八点起步的生成核。若每次用两个已有点补一点都只能走到四点，
则四点三角形密集时可在其余四点上计数，否则可对点对的出现次数作二次计数。
-/
namespace Triangles16
open Finset
noncomputable section

/-- 从一个三角形出发，逐次补回与两个已有点构成三角形的新点。 -/
inductive Generated : Finset Point → Prop
  | triangle {P : Finset Point} (h : IsRightIsosceles P) : Generated P
  | grow {P : Finset Point} {v : Point} (old : Generated P) (fresh : v ∉ P)
      (pair : ∃ b ∈ P, ∃ c ∈ P, b ≠ c ∧ v ∈ sixThirds b c) : Generated (insert v P)

/-- 闭性只相对于原点集 P 而言。 -/
def CoreClosed (P B : Finset Point) : Prop :=
  ∀ T ∈ triangles P, 2 ≤ (T ∩ B).card → T ⊆ B

variable {P B T U : Finset Point}

/-- 新三角形与已有点集共享两个点，且只增加一个点。 -/
theorem Generated.extend (old : Generated B) (ht : IsRightIsosceles T)
    (two : (T ∩ B).card = 2) : Generated (B ∪ T) := by
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (T \ B).card = 1 by
    have := card_sdiff_add_card_inter T B
    have := ht.1
    omega)
  have fresh := (mem_sdiff.mp (show v ∈ T \ B by rw [hv]; simp)).2
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (show 1 < (T ∩ B).card by omega)
  obtain ⟨z,hz,eq⟩ := pair_completion ht (mem_inter.mp hb).1 (mem_inter.mp hc).1 ne
  have mem := (mem_sdiff.mp (show v ∈ T \ B by rw [hv]; simp)).1
  rw [eq] at mem
  have vz : v = z := (mem_insert.mp mem).resolve_right (by
    intro h
    apply fresh
    rcases mem_insert.mp h with rfl | h
    · exact (mem_inter.mp hb).2
    · rw [mem_singleton.mp h]; exact (mem_inter.mp hc).2)
  rw [← union_sdiff_self_eq_union, hv, union_comm, singleton_union]
  exact old.grow fresh ⟨b,(mem_inter.mp hb).2,c,(mem_inter.mp hc).2,ne,vz.symm ▸ hz⟩

theorem Generated.closed (g : Generated B) (sub : B ⊆ P)
    (maximal : ∀ C ⊆ P, Generated C → C.card ≤ B.card) : CoreClosed P B := by
  intro T hT two
  obtain ⟨s,t⟩ := (mem_triangles P T).mp hT
  by_cases full : T.card ≤ (T ∩ B).card
  · exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left full)
  have size := t.1
  have h := maximal _ (union_subset sub s) (g.extend t (by omega))
  have := card_union_add_card_inter B T
  rw [inter_comm] at this
  omega

namespace CoreFive

def Short (P : Finset Point) : Prop :=
  ∀ B ⊆ P, Generated B → B.card ≤ 4

theorem Short.closed (short : Short P) (g : Generated B)
    (sub : B ⊆ P) (n : B.card = 4) : CoreClosed P B :=
  g.closed sub (by rw [n]; exact short)

private theorem size_three (h : T ∈ triangles P) : T.card = 3 :=
  ((mem_triangles P T).mp h).2.1

private theorem shared (ht : T ∈ triangles P) (hu : U ∈ triangles P) (ne : T ≠ U)
    (two : 2 ≤ (T ∩ U).card) : (T ∪ U).card = 4 ∧ Generated (T ∪ U) := by
  have ts := size_three ht
  have us := size_three hu
  have eq : (T ∩ U).card = 2 := by
    by_contra bad
    exact ne ((eq_of_subset_of_card_le inter_subset_left (show T.card ≤ (T ∩ U).card by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have := card_union_add_card_inter T U
  refine ⟨by omega, ?_⟩
  exact (Generated.triangle ((mem_triangles P T).mp ht).2).extend
    ((mem_triangles P U).mp hu).2 (by rw [inter_comm]; exact eq)

private theorem four_generated (n : B.card = 4) (many : 2 ≤ (triangles B).card) :
    Generated B := by
  obtain ⟨T,ht,U,hu,ne⟩ := one_lt_card.mp (show 1 < (triangles B).card by omega)
  have sub := union_subset ((mem_triangles B T).mp ht).1 ((mem_triangles B U).mp hu).1
  have bound := card_le_card sub
  have ts := size_three ht
  have us := size_three hu
  have := card_union_add_card_inter T U
  obtain ⟨four,g⟩ := shared ht hu ne (by omega)
  rw [eq_of_subset_of_card_le sub (by omega)] at g
  exact g

/-- 若 B 中恰有两个点在闭集 X 中，B 的每个内部三角形必含另两个点。 -/
private theorem split_bound {X : Finset Point} (sub : B ⊆ P) (n : B.card = 4)
    (closed : CoreClosed P X) (cut : (B ∩ X).card = 2) : (triangles B).card ≤ 2 := by
  have bn : (B \ X).card = 2 := by have := card_sdiff_add_card_inter B X; omega
  have key (T) (ht : T ∈ triangles B) : (T ∩ X).card = 1 ∧ T \ X = B \ X := by
    obtain ⟨s,t⟩ := (mem_triangles B T).mp ht
    have ts := t.1
    have low : (T ∩ X).card < 2 := by
      by_contra! big
      have tx := closed _ ((mem_triangles P T).mpr ⟨s.trans sub,t⟩) big
      have := card_le_card (subset_inter s tx)
      omega
    have outside : T \ X ⊆ B \ X := sdiff_subset_sdiff s (Subset.refl _)
    have := card_sdiff_add_card_inter T X
    have := card_le_card outside
    exact ⟨by omega, eq_of_subset_of_card_le outside (by omega)⟩
  have container : ((B ∩ X).powersetCard 1).card = 2 := by
    rw [card_powersetCard,cut]; decide
  rw [← container]
  refine card_le_card_of_injOn (fun T => T ∩ X) ?_ ?_
  · intro T ht
    exact mem_powersetCard.mpr ⟨inter_subset_inter ((mem_triangles B T).mp ht).1
      (Subset.refl _),(key T ht).1⟩
  · intro T ht U hu eq
    change T ∩ X = U ∩ X at eq
    calc
      T = T \ X ∪ (T ∩ X) := (sdiff_union_inter T X).symm
      _ = U \ X ∪ (U ∩ X) := by rw [(key T ht).2, (key U hu).2, eq]
      _ = U := sdiff_union_inter U X

private theorem dense_bound (short : Short P) (size : P.card = 8)
    (sub : B ⊆ P) (n : B.card = 4) (many : 3 ≤ (triangles B).card) :
    (triangles P).card ≤ 11 := by
  let C := P \ B
  let M := (triangles P).filter fun T => (T \ B).card = 2
  have cn : C.card = 4 := by rw [show C = P \ B from rfl, card_sdiff_of_subset sub, size,n]
  have closeB := short.closed (four_generated n (by omega)) sub n
  have out (T) (ht : T ∈ triangles P) : T \ B ⊆ C :=
    sdiff_subset_sdiff ((mem_triangles P T).mp ht).1 (Subset.refl _)
  have cover : triangles P ⊆ triangles B ∪ triangles C ∪ M := by
    intro T ht
    obtain ⟨s,t⟩ := (mem_triangles P T).mp ht
    have ts := t.1
    have := card_sdiff_add_card_inter T B
    by_cases full : 2 ≤ (T ∩ B).card
    · exact mem_union_left _ (mem_union_left _ ((mem_triangles B T).mpr ⟨closeB T ht full,t⟩))
    by_cases cross : (T \ B).card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,cross⟩)
    have eq := eq_of_subset_of_card_le sdiff_subset (show T.card ≤ (T \ B).card by omega)
    exact mem_union_left _ (mem_union_right _ ((mem_triangles C T).mpr
      ⟨by simpa only [eq] using out T ht, t⟩))
  have bound : (triangles P).card ≤ (triangles B).card + (triangles C).card + M.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have at_four (D : Finset Point) (sz : D.card = 4) : (triangles D).card ≤ 4 := by
    classical
    have h : triangles D ⊆ D.powersetCard 3 := filter_subset _ _
    have := card_le_card h
    rw [card_powersetCard,sz] at this
    exact this
  have b4 := at_four B n
  by_cases denseC : 2 ≤ (triangles C).card
  · have closeC := short.closed (four_generated cn denseC) (show C ⊆ P from sdiff_subset) cn
    have none : M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨hT, two⟩ := mem_filter.mp ht
      have big := card_le_card (subset_inter (show T \ B ⊆ T from sdiff_subset) (out T hT))
      have sc := closeC T hT (two ▸ big)
      have sb : T ⊆ T \ B := fun x hx => mem_sdiff.mpr ⟨hx,(mem_sdiff.mp (sc hx)).2⟩
      have := card_le_card sb
      have := size_three hT
      omega
    have := at_four C cn
    rw [none,card_empty] at bound
    omega
  have mixed : M.card ≤ (C.powersetCard 2).card := by
    refine card_le_card_of_injOn (fun T => T \ B) ?_ ?_
    · intro T ht
      obtain ⟨hT,two⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨out T hT,two⟩
    · intro T ht U hu eq
      obtain ⟨hT,two⟩ := mem_filter.mp ht
      have hU := (mem_filter.mp hu).1
      by_contra ne
      change T \ B = U \ B at eq
      have share : T \ B ⊆ T ∩ U := subset_inter sdiff_subset (by rw [eq]; exact sdiff_subset)
      obtain ⟨four,g⟩ := shared hT hU ne (two ▸ card_le_card share)
      have s := union_subset ((mem_triangles P T).mp hT).1 ((mem_triangles P U).mp hU).1
      have closed := short.closed g s four
      have cut : (B ∩ (T ∪ U)).card = 2 := by
        have h := card_sdiff_add_card_inter (T ∪ U) B
        rw [union_sdiff_distrib, ← eq,union_idempotent,inter_comm] at h
        omega
      have := split_bound sub n closed cut
      omega
  rw [card_powersetCard,cn] at mixed
  have : (4 : ℕ).choose 2 = 6 := by decide
  omega

private def neighbors (F : Family) (T : Finset Point) :=
  F.filter fun U => 2 ≤ (T ∩ U).card

/-- 每个三角形及与它共边的三角形都落在同一闭四点集内，除非它没有邻居。 -/
private theorem neighbors_small (short : Short P)
    (sparse : ∀ B ⊆ P, B.card = 4 → (triangles B).card ≤ 2)
    (ht : T ∈ triangles P) : (neighbors (triangles P) T).card ≤ 2 := by
  by_cases h : ∃ U ∈ neighbors (triangles P) T, T ≠ U
  · obtain ⟨U,hu,ne⟩ := h
    obtain ⟨hU,two⟩ := mem_filter.mp hu
    obtain ⟨four,g⟩ := shared ht hU ne two
    have sub := union_subset ((mem_triangles P T).mp ht).1 ((mem_triangles P U).mp hU).1
    have closed := short.closed g sub four
    refine le_trans (card_le_card ?_) (sparse _ sub four)
    intro V hv
    obtain ⟨hV,big⟩ := mem_filter.mp hv
    have s : T ∩ V ⊆ V ∩ (T ∪ U) :=
      subset_inter inter_subset_right (Subset.trans inter_subset_left subset_union_left)
    exact (mem_triangles _ V).mpr
      ⟨closed V hV (big.trans (card_le_card s)), ((mem_triangles P V).mp hV).2⟩
  · have sub : neighbors (triangles P) T ⊆ {T} := by
      intro U hu
      exact mem_singleton.mpr (Classical.byContradiction fun ne => h ⟨U,hu,Ne.symm ne⟩)
    have := card_le_card sub
    rw [card_singleton] at this
    omega

private def mult (F : Family) (e : Finset Point) := (F.filter fun T => e ⊆ T).card

private theorem pair_sum (P : Finset Point) (f : Finset Point → ℕ) :
    ∑ e ∈ P.powersetCard 2, mult (triangles P) e * f e =
      ∑ T ∈ triangles P, ∑ e ∈ T.powersetCard 2, f e := by
  simp only [mult,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_filter]
  have s := ((mem_triangles P T).mp ht).1
  have eq : (P.powersetCard 2).filter (fun e => e ⊆ T) = T.powersetCard 2 := by
    ext e
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans s,h.2⟩,h.1⟩⟩
  rw [eq]

private theorem row_bound (ht : T ∈ triangles P)
    (small : (neighbors (triangles P) T).card ≤ 2) :
    ∑ e ∈ T.powersetCard 2, mult (triangles P) e ≤ 4 := by
  simp only [mult,card_filter]
  rw [sum_comm]
  have pointwise (U) (hu : U ∈ triangles P) :
      (∑ e ∈ T.powersetCard 2, if e ⊆ U then 1 else 0 : ℕ)
        ≤ (if 2 ≤ (T ∩ U).card then 1 else 0) + (if T = U then 2 else 0) := by
    rw [← card_filter]
    have eq : (T.powersetCard 2).filter (fun e => e ⊆ U) = (T ∩ U).powersetCard 2 := by
      ext e
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨subset_inter h.1.1 h.2,h.1.2⟩, fun h =>
        ⟨⟨h.1.trans inter_subset_left,h.2⟩,h.1.trans inter_subset_right⟩⟩
    rw [eq,card_powersetCard]
    by_cases e : T = U
    · subst U
      rw [inter_self,size_three ht]
      simp
    have low : (T ∩ U).card ≤ 2 := by
      by_contra! hi
      have := size_three ht
      have := size_three hu
      exact e ((eq_of_subset_of_card_le inter_subset_left
        (show T.card ≤ (T ∩ U).card by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    rw [if_neg e]
    generalize (T ∩ U).card = n at *
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with h | h | h <;> rw [h] <;> decide
  have h := sum_le_sum pointwise
  rw [sum_add_distrib,← card_filter,sum_ite_eq,if_pos ht] at h
  exact h.trans (by change (neighbors (triangles P) T).card + 2 ≤ 4; omega)

private theorem sparse_bound (size : P.card = 8) (short : Short P)
    (sparse : ∀ B ⊆ P, B.card = 4 → (triangles B).card ≤ 2) :
    (triangles P).card ≤ 11 := by
  let F := triangles P
  let E := P.powersetCard 2
  have mass : ∑ e ∈ E, mult F e = F.card * 3 := by
    have h := pair_sum P (fun _ => 1)
    simp only [mul_one,sum_const,smul_eq_mul,card_powersetCard] at h
    refine h.trans ?_
    rw [← show ∑ _ ∈ F, (3 : ℕ) = F.card * 3 by rw [sum_const,smul_eq_mul]]
    exact sum_congr rfl fun T ht => by rw [size_three ht]; decide
  have sq : ∑ e ∈ E, mult F e * mult F e ≤ F.card * 4 := by
    rw [show E = P.powersetCard 2 from rfl,show F = triangles P from rfl,
      pair_sum P (mult (triangles P)),
      ← show ∑ _ ∈ triangles P, (4 : ℕ) = (triangles P).card * 4 by rw [sum_const,smul_eq_mul]]
    exact sum_le_sum fun T ht => row_bound ht (neighbors_small short sparse ht)
  have bound (k : ℕ) : 3 * k ≤ k * k + 2 := by
    by_cases small : k ≤ 2
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide
    exact (Nat.mul_le_mul_right k (show 3 ≤ k by omega)).trans (by omega)
  have h := sum_le_sum (s := E) (fun e _ => bound (mult F e))
  have edgeCount : E.card = 28 := by unfold E; rw [card_powersetCard,size]; decide
  rw [← mul_sum,mass,sum_add_distrib,sum_const,smul_eq_mul,edgeCount] at h
  change F.card ≤ 11
  omega

end CoreFive

/-- 任意八个互异平面点有至少十二个三角形，就能从一个三角形逐点生成至少五点。 -/
theorem generated_five (size : P.card = 8) (score : 12 ≤ (triangles P).card) :
    ∃ B ⊆ P, Generated B ∧ 5 ≤ B.card := by
  by_contra bad
  have short : CoreFive.Short P := by
    intro B sub g
    by_contra! big
    exact bad ⟨B,sub,g,big⟩
  have sparse (B : Finset Point) (sub : B ⊆ P) (n : B.card = 4) :
      (triangles B).card ≤ 2 := by
    by_contra! many
    have := CoreFive.dense_bound short size sub n many
    omega
  have := CoreFive.sparse_bound size short sparse
  omega

/-- 在全部可生成子集中取最大的一个。大小下界以外，最大性保证了闭性。 -/
theorem maximal_core_eight (size : P.card = 8) (score : 12 ≤ (triangles P).card) :
    ∃ B ⊆ P, Generated B ∧ 5 ≤ B.card ∧ CoreClosed P B ∧
      ∀ C ⊆ P, Generated C → C.card ≤ B.card := by
  classical
  obtain ⟨A,sub,g,n⟩ := generated_five size score
  let candidates := P.powerset.filter Generated
  have hA : A ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr sub,g⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image candidates Finset.card ⟨A,hA⟩
  obtain ⟨s,gen⟩ := mem_filter.mp hB
  have maximal (C : Finset Point) (sc : C ⊆ P) (gc : Generated C) : C.card ≤ B.card :=
    hmax C (mem_filter.mpr ⟨mem_powerset.mpr sc,gc⟩)
  exact ⟨B,mem_powerset.mp s,gen,n.trans (hmax A hA),
    gen.closed (mem_powerset.mp s) maximal,maximal⟩

#print axioms generated_five
#print axioms maximal_core_eight

end
end Triangles16
