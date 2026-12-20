import Triangles16.Rotation

/-! 把点对的共度条件与包含该点对的不同三角形、不同补点相互联系。 -/
namespace Triangles16.Regular

open scoped Classical

private theorem different_triples {v w a b : Point}
    (hab : a ≠ b) (ht : IsRightIsosceles {a, v, w}) :
    ({a, v, w} : Finset Point) ≠ {b, v, w} := by
  intro eq
  have ha : a ∈ ({b, v, w} : Finset Point) := eq ▸ Finset.mem_insert_self a _
  have hm := (Finset.mem_insert.mp ha).resolve_left hab
  have hcard := ht.1
  rw [Finset.insert_eq_of_mem hm] at hcard
  have bound := Finset.card_insert_le v ({w} : Finset Point)
  rw [Finset.card_singleton] at bound
  omega

/-- 若每对不同点的共度至多为二，则不能有三个不同补点。
这里不要求指定点对充当斜边。 -/
theorem ban_three {P : Finset Point} {F : Finset (Finset Point)}
    (hf : ∀ T, T ∈ F ↔ T ⊆ P ∧ IsRightIsosceles T)
    (hp : ∀ v w : Point, v ≠ w → (F.filter (fun T => v ∈ T ∧ w ∈ T)).card ≤ 2)
    {v w a b c : Point} (hv : v ∈ P) (hw : w ∈ P) (hne : v ≠ w)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t1 : IsRightIsosceles {a, v, w}) (t2 : IsRightIsosceles {b, v, w})
    (t3 : IsRightIsosceles {c, v, w}) : False := by
  let D := F.filter (fun T => v ∈ T ∧ w ∈ T)
  have mem (z : Point) (hz : z ∈ P) (ht : IsRightIsosceles {z, v, w}) :
      ({z, v, w} : Finset Point) ∈ D := by
    refine Finset.mem_filter.mpr ⟨(hf _).mpr ⟨?_, ht⟩, by simp⟩
    simp [Finset.insert_subset_iff, hz, hv, hw]
  let E : Finset (Finset Point) := {{a, v, w}, {b, v, w}, {c, v, w}}
  have sub : E ⊆ D := by
    simp [E, Finset.insert_subset_iff, mem a ha t1, mem b hb t2, mem c hc t3]
  have size : E.card = 3 := by
    unfold E
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [different_triples hbc t2]
    · simp [different_triples hab t1, different_triples hac t1]
  have bound := (Finset.card_le_card sub).trans (hp v w hne)
  omega

/-- 从恰含两个三角形的纤维提取两个不同的直角补点。 -/
theorem two_completions {G : Finset (Finset Point)} {B : Finset Point} {v w : Point}
    (h : (G.filter (fun T => v ∈ T ∧ w ∈ T)).card = 2)
    (hg : ∀ T ∈ G, v ∈ T → w ∈ T → ∃ z ∈ B, T = {z, v, w} ∧ Apex z v w) :
    ∃ z ∈ B, ∃ d ∈ B, z ≠ d ∧ Apex z v w ∧ Apex d v w := by
  obtain ⟨T, hT, U, hU, ne⟩ := Finset.one_lt_card.mp (h ▸ Nat.lt_succ_self 1 :
    1 < (G.filter (fun T => v ∈ T ∧ w ∈ T)).card)
  obtain ⟨ht, vt, wt⟩ := Finset.mem_filter.mp hT
  obtain ⟨hu, vu, wu⟩ := Finset.mem_filter.mp hU
  obtain ⟨z, hz, et, atz⟩ := hg T ht vt wt
  obtain ⟨d, hd, eu, atd⟩ := hg U hu vu wu
  refine ⟨z, hz, d, hd, ?_, atz, atd⟩
  intro eq
  subst d
  exact ne (et.trans eu.symm)

#print axioms ban_three
#print axioms two_completions

end Triangles16.Regular
