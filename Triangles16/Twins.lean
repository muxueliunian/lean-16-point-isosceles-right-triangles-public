import Triangles16.Six
import Triangles16.Orbit

/-! 两点若总是一起出现，连线每一侧至多有一个补点。 -/
namespace Triangles16
open Finset

noncomputable section

private def side (v w : Point) : Finset Point :=
  {quarter v w, clockwise w v, rotationCenter v w}

/-- 单侧的三个候选位置两两冲突。下侧交换 v 和 w 即可。 -/
private theorem side_bound (v w : Point) (Q : Finset Point)
    (nv : v ∉ Q) (nw : w ∉ Q)
    (bv : ∀ a ∈ Q, ∀ b ∈ Q, ¬ IsRightIsosceles {a,b,v})
    (bw : ∀ a ∈ Q, ∀ b ∈ Q, ¬ IsRightIsosceles {a,b,w}) :
    (Q ∩ side v w).card ≤ 1 := by
  let a := quarter v w
  let b := clockwise w v
  let d := rotationCenter v w
  have ab (ha : a ∈ Q) (hb : b ∈ Q) : False := by
    have eq : quarter a v = b := by
      apply Prod.ext <;> simp only [a, b, quarter, clockwise] <;> ring
    have tri := quarter_triangle (show a ≠ v from fun e => nv (e ▸ ha))
    rw [eq, pair_comm v b] at tri
    exact bv a ha b hb tri
  have ad (ha : a ∈ Q) (hd : d ∈ Q) : a = d := by
    by_contra ne
    have eq : quarter d a = v := by
      apply Prod.ext <;> simp only [a, d, quarter, rotationCenter] <;> ring
    have tri := quarter_triangle (Ne.symm ne)
    rw [eq] at tri
    exact bv d hd a ha tri
  have bd (hb : b ∈ Q) (hd : d ∈ Q) : False := by
    have eq : quarter d w = b := by
      apply Prod.ext <;> simp only [b, d, clockwise, quarter, rotationCenter] <;> ring
    have tri := quarter_triangle (show d ≠ w from fun e => nw (e ▸ hd))
    rw [eq, pair_comm w b] at tri
    exact bw d hd b hb tri
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, hx'⟩ := mem_inter.mp hx
  obtain ⟨hy, hy'⟩ := mem_inter.mp hy
  have cases_side (z) (hz : z ∈ side v w) : z = a ∨ z = b ∨ z = d := by
    simpa only [side, mem_insert, mem_singleton] using hz
  rcases cases_side x hx' with rfl | rfl | rfl <;>
    rcases cases_side y hy' with rfl | rfl | rfl
  · rfl
  · exact (ab hx hy).elim
  · exact ad hx hy
  · exact (ab hy hx).elim
  · rfl
  · exact (bd hx hy).elim
  · exact (ad hy hx).symm
  · exact (bd hy hx).elim
  · rfl

/-- 所有合格三角形中，若 v、w 同时出现或同时缺席，则 v 的度至多为二。 -/
theorem twin_bound {P : Finset Point} {F : Family}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    {v w : Point} (hv : v ∈ P) (hw : w ∈ P) (hne : v ≠ w)
    (ht : ∀ T ∈ F, v ∈ T ↔ w ∈ T) : degree F v ≤ 2 := by
  let Q := P.filter (fun z => z ≠ v ∧ z ≠ w)
  have nv : v ∉ Q := by simp [Q]
  have nw : w ∉ Q := by simp [Q]
  have ban (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) (p) (hp : p ∈ P)
      (tri : IsRightIsosceles {a,b,p}) : v = p ↔ w = p := by
    obtain ⟨hpa, av, aw⟩ := mem_filter.mp ha
    obtain ⟨hpb, bv, bw⟩ := mem_filter.mp hb
    have mem : ({a,b,p} : Finset Point) ∈ F :=
      (hf _).mpr ⟨by simp [insert_subset_iff, hpa, hpb, hp], tri⟩
    simpa [av.symm, aw.symm, bv.symm, bw.symm] using ht _ mem
  have bv (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) : ¬ IsRightIsosceles {a,b,v} :=
    fun tri => hne.symm ((ban a ha b hb v hv tri).mp rfl)
  have bw (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) : ¬ IsRightIsosceles {a,b,w} :=
    fun tri => hne ((ban a ha b hb w hw tri).mpr rfl)
  let possible := (Q ∩ side v w) ∪ (Q ∩ side w v)
  have bound : possible.card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (side_bound v w Q nv nw bv bw)
      (side_bound w v Q nw nv bw bv))
  have sub : F.filter (fun T => v ∈ T) ⊆
      possible.image (fun z => ({z,v,w} : Finset Point)) := by
    intro T hT
    obtain ⟨mem, hvT⟩ := mem_filter.mp hT
    obtain ⟨inP, tri⟩ := (hf T).mp mem
    obtain ⟨z, hz, rfl⟩ := pair_completion tri hvT ((ht T mem).mp hvT) hne
    obtain ⟨hzv, hzw, _⟩ := card_triple_eq_three_iff.mp tri.1
    have hzQ : z ∈ Q := mem_filter.mpr ⟨inP (mem_insert_self _ _), hzv, hzw⟩
    refine mem_image.mpr ⟨z, ?_, rfl⟩
    simp only [possible, mem_union, mem_inter, hzQ, true_and]
    simpa only [sixThirds, side, mem_insert, mem_singleton, or_assoc, or_comm,
      or_left_comm] using hz
  exact (card_le_card sub).trans (card_image_le.trans bound)

end
end Triangles16
