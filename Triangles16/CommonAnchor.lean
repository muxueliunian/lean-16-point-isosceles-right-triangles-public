import Triangles16.Filtered

/-!
共同锚点分支。新增最低度点必须同时由两个外点确定，且与锚点以外的核点
组成三角形。这两个约束让后续枚举可以只使用有限个相对位置。
-/
namespace Triangles16
open Finset Regular
noncomputable section

variable {P B C : Finset Point} {y o : Point}

private theorem outside_incidence (sub : B ⊆ P) (size : (P \ B).card = 3)
    (core : (triangles B).card = 8) (total : (triangles P).card = 12) :
    ∑ x ∈ P \ B, degree (triangles P) x ≤ 9 := by
  let A := P \ B
  have mono : triangles B ⊆ layer (triangles P) A 0 := by
    intro T hT
    obtain ⟨incl,ht⟩ := (mem_triangles B T).mp hT
    have hdis : Disjoint A T :=
      disjoint_left.mpr fun x hx ht => (mem_sdiff.mp hx).2 (incl ht)
    exact mem_filter.mpr ⟨(mem_triangles P T).mpr ⟨incl.trans sub,ht⟩,
      by rw [hits, disjoint_iff_inter_eq_empty.mp hdis, card_empty]⟩
  have high := card_le_card mono
  have few : (layer (triangles P) A 3).card ≤ 1 := by
    have same (T) (ht : T ∈ layer (triangles P) A 3) : T = A := by
      obtain ⟨ht, count⟩ := mem_filter.mp ht
      change (A ∩ T).card = 3 at count
      have sz := ((mem_triangles P T).mp ht).2.1
      exact (eq_of_subset_of_card_le inter_subset_right (by rw [sz,count])).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by rw [show A.card = 3 from size,count]))
    exact card_le_one.mpr fun T ht U hu => (same T ht).trans (same U hu).symm
  obtain ⟨a,b⟩ := census (F := triangles P)
    (fun T hT => ((mem_triangles P T).mp hT).2.1) A
  change ∑ x ∈ A, degree (triangles P) x ≤ 9
  omega

private theorem through_two (small : C ⊆ P) (size : C.card = 3)
    (budget : ∑ x ∈ C, degree (triangles P) x ≤ 9)
    (fresh : y ∉ P) (high : 5 ≤ degree (triangles (insert y P)) y)
    (low : ∀ w ∈ insert y P, degree (triangles (insert y P)) y ≤
      degree (triangles (insert y P)) w) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ y ∈ sixThirds u v := by
  let F := triangles (insert y P)
  let H := F.filter (fun T => y ∈ T)
  have hn : 5 ≤ H.card := high
  have min : 3 * H.card ≤ ∑ w ∈ C, degree F w := by
    have t := sum_le_sum (s := C) (f := fun _ => H.card) (g := degree F)
      (fun w hw => low w (mem_insert_of_mem (small hw)))
    rwa [sum_const, size, smul_eq_mul] at t
  have account : ∑ w ∈ C, degree F w =
      (∑ w ∈ C, degree (triangles P) w) + ∑ T ∈ H, hits C T := by
    have old : dropPoint F y = triangles P := by
      unfold F
      rw [erase_triangles, erase_insert fresh]
    rw [← old, incidence F, incidence (dropPoint F y), add_comm]
    exact (sum_filter_add_sum_filter_not F (fun T => y ∈ T) (hits C)).symm
  have two : ∃ T ∈ H, 1 < (C ∩ T).card := by
    by_contra! neg
    have bound : ∑ T ∈ H, hits C T ≤ H.card := by
      simpa using sum_le_card_nsmul H (hits C) 1 neg
    omega
  obtain ⟨T,ht,hit⟩ := two
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hit
  obtain ⟨mem,hy⟩ := mem_filter.mp ht
  obtain ⟨a,ha,eq⟩ := pair_completion ((mem_triangles _ _).mp mem).2
    (mem_inter.mp hu).2 (mem_inter.mp hv).2 ne
  have yu : y ≠ u := fun e => fresh (e.symm ▸ small (mem_inter.mp hu).1)
  have yv : y ≠ v := fun e => fresh (e.symm ▸ small (mem_inter.mp hv).1)
  rw [eq] at hy
  have ya := (mem_insert.mp hy).resolve_right (by simp [yu,yv])
  exact ⟨u,(mem_inter.mp hu).1,v,(mem_inter.mp hv).1,ne,ya.symm ▸ ha⟩

private theorem other_anchor (sub : B ⊆ P) (ho : o ∈ B) (size : (P \ B).card = 3)
    (block : (triangles (insert o (P \ B))).card = 4)
    (fresh : y ∉ P) (high : 5 ≤ degree (triangles (insert y P)) y) :
    ∃ b ∈ B, b ≠ o ∧ ∃ q ∈ P, b ≠ q ∧ y ∈ sixThirds b q := by
  let D := insert o (P \ B)
  have nd : o ∉ P \ B := fun h => (mem_sdiff.mp h).2 ho
  have ds : D ⊆ P := insert_subset (sub ho) sdiff_subset
  have yd : y ∉ D := fun h => fresh (ds h)
  have number : (insert y D).card = 5 := by
    rw [card_insert_of_notMem yd, show D.card = 4 by
      unfold D; rw [card_insert_of_notMem nd,size]]
  have bound := upper_four_to_eight.2.1 _ _ (mem_triangles _) number
  have eq := drop_card (triangles (insert y D)) y
  rw [erase_triangles,erase_insert yd] at eq
  have cap : degree (triangles (insert y D)) y ≤ 4 := by
    change (triangles D).card = 4 at block
    omega
  have missing : ¬ (triangles (insert y P)).filter (fun T => y ∈ T) ⊆
      (triangles (insert y D)).filter (fun T => y ∈ T) :=
    fun h => (show degree (triangles (insert y D)) y <
      degree (triangles (insert y P)) y by omega).not_ge (card_le_card h)
  obtain ⟨T,ht,hout⟩ := not_subset.mp missing
  obtain ⟨ht,hy⟩ := mem_filter.mp ht
  obtain ⟨incl,tri⟩ := (mem_triangles _ _).mp ht
  have notIn : ¬ T ⊆ insert y D := fun h =>
    hout (mem_filter.mpr ⟨(mem_triangles _ _).mpr ⟨h,tri⟩,hy⟩)
  obtain ⟨b,hb,nb⟩ := not_subset.mp notIn
  have by' : b ≠ y := fun e => nb (e ▸ mem_insert_self _ _)
  have bp := (mem_insert.mp (incl hb)).resolve_left by'
  have bo : b ≠ o := by intro e; subst b; exact nb (mem_insert_of_mem (mem_insert_self _ _))
  have bb : b ∈ B := by
    by_contra h
    exact nb (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨bp,h⟩)))
  obtain ⟨q,_,te⟩ := pair_completion tri hb hy by'
  have hq : q ∈ T := by rw [te]; simp
  have tsize := tri.1
  rw [te] at tsize
  obtain ⟨qb,qy,_⟩ := card_triple_eq_three_iff.mp tsize
  obtain ⟨z,hz,tz⟩ := pair_completion tri hb hq qb.symm
  rw [tz] at hy
  have yz := (mem_insert.mp hy).resolve_right (by simp [by'.symm,qy.symm])
  exact ⟨b,bb,bo,q,(mem_insert.mp (incl hq)).resolve_left qy,qb.symm,yz.symm ▸ hz⟩

/-- 单锚点的连续自由度被消除。第一个约束在外侧坐标系中固定 y，
第二个约束在核内固定 y，或在外侧坐标系中确定一个新核点。 -/
theorem common_anchor (size : P.card = 8) (score : (triangles P).card = 12)
    (sub : B ⊆ P) (five : B.card = 5) (core : (triangles B).card = 8)
    (ho : o ∈ B) (block : (triangles (insert o (P \ B))).card = 4)
    (ext : TwoSteps P) :
    ∃ y ∉ P, (∃ u ∈ P \ B, ∃ v ∈ P \ B, u ≠ v ∧ y ∈ sixThirds u v) ∧
      ∃ b ∈ B, b ≠ o ∧ ∃ q ∈ P, b ≠ q ∧ y ∈ sixThirds b q := by
  obtain ⟨y,fresh,gate,_,low,_⟩ := ext
  rw [size] at gate
  change 17 ≤ (triangles (insert y P)).card at gate
  have eq := drop_card (triangles (insert y P)) y
  rw [erase_triangles,erase_insert fresh] at eq
  have high : 5 ≤ degree (triangles (insert y P)) y := by omega
  have rest : (P \ B).card = 3 := by rw [card_sdiff_of_subset sub, size, five]
  exact ⟨y,fresh,through_two sdiff_subset rest (outside_incidence sub rest core score)
    fresh high low,other_anchor sub ho rest block fresh high⟩

#print axioms common_anchor
end
end Triangles16
