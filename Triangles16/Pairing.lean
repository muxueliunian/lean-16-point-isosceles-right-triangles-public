import Triangles16.Diagonals
import Triangles16.Rotation

/-! 共度界保证固定左端点后，两个不同右端点不能复用直角顶点。 -/
namespace Triangles16

noncomputable section

/-- 同一斜边的两个不同直角顶点也构成一条斜边。 -/
private theorem apex_across {z d v w : Point} (hne : z ≠ d)
    (hz : Apex z v w) (hd : Apex d v w) : Apex v z d := by
  have he := two_apices hne hz hd
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add] at hx hy
  have dx : d.1 - v.1 = w.1 - z.1 := by linarith
  have dy : d.2 - v.2 = w.2 - z.2 := by linarith
  have sym : squaredDist v z = squaredDist z v := by
    unfold squaredDist
    ring
  refine ⟨sym.symm ▸ hz.1, ?_, ?_⟩
  · rw [sym, hz.2.1]
    unfold squaredDist
    rw [sub_sq_comm v.1, sub_sq_comm v.2, dx, dy]
    ring
  · rw [dx, dy, ← neg_sub v.1 z.1, ← neg_sub v.2 z.2, neg_mul, neg_mul, ← neg_add]
    exact neg_eq_zero.mpr hz.2.2

private theorem triangle_of_apex {v w z : Point} (hvw : v ≠ w) (hvz : v ≠ z)
    (hwz : w ≠ z) (h : Apex z v w) : IsRightIsosceles {w, v, z} := by
  refine ⟨?_, z, v, w, ?_, h⟩
  · rw [Finset.card_insert_of_notMem (by simp [hvw.symm, hwz]), Finset.card_pair hvz]
  · ext
    simp [or_comm, or_left_comm]

private theorem pick_apices {v w : Point} {B : Finset Point}
    (h : ∃ z ∈ B, ∃ d ∈ B, z ≠ d ∧ Apex z v w ∧ Apex d v w) :
    ∃ f : Fin 2 ↪ ↥B, ∀ k, Apex (f k) v w := by
  obtain ⟨z, hz, d, hd, hne, ha, hb⟩ := h
  let f : Fin 2 → ↥B := fun k => if k = 0 then ⟨z, hz⟩ else ⟨d, hd⟩
  have inj : ∀ i j, f i = f j → i = j := by
    simp [Fin.forall_fin_two, f, hne, hne.symm]
  exact ⟨⟨f, fun {i j} => inj i j⟩, Fin.forall_fin_two.mpr ⟨ha, hb⟩⟩

/-- 饱和时每个跨组点对的两个直角顶点都属于 B，导致不可能的对角线分配。 -/
theorem no_pairing (L R B : Finset Point)
    (hi : L.card = 2 ∨ L.card = 3) (hr : R.card = 6 - L.card) (hb : B.card = 6)
    (hlr : Disjoint L R) (hlb : Disjoint L B) (hrb : Disjoint R B)
    (h : ∀ v ∈ L, ∀ z ∈ B, ∀ w ∈ R, ∀ w' ∈ R, w ≠ w' → ∀ d ∈ B,
      IsRightIsosceles {w,v,z} → IsRightIsosceles {w',v,z} →
      IsRightIsosceles {d,v,z} → False)
    (full : ∀ v ∈ L, ∀ w ∈ R, ∃ z ∈ B, ∃ d ∈ B, z ≠ d ∧ Apex z v w ∧ Apex d v w) :
    False := by
  let a := L.equivFin.symm
  let r := (Finset.equivFinOfCardEq hr).symm
  let b := Finset.equivFinOfCardEq hb
  have get (l : Fin L.card) (j : Fin (6 - L.card)) :=
    pick_apices (full (a l) (a l).property (r j) (r j).property)
  let p := fun l j => Classical.choose (get l j)
  have ap (l j k) : Apex (p l j k) (a l) (r j) := Classical.choose_spec (get l j) k
  let pick (l : Fin L.card) (jk : Fin (6 - L.card) × Fin 2) := b (p l jk.1 jk.2)
  have inj (l) : Function.Injective (pick l) := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ he
    have eq : p l j k = p l j' k' := b.injective he
    by_cases hj : j = j'
    · subst j'
      rw [(p l j).injective eq]
    exfalso
    obtain ⟨m, hm⟩ := (by decide : ∀ i : Fin 2, ∃ t : Fin 2, i ≠ t) k
    have hne : (p l j k : Point) ≠ (p l j m : Point) :=
      fun e => hm ((p l j).injective (Subtype.ext e))
    have hww : (r j : Point) ≠ (r j' : Point) :=
      fun e => hj (r.injective (Subtype.ext e))
    have ha := ap l j k
    have ha' : Apex (p l j k) (a l) (r j') := by rw [eq]; exact ap l j' k'
    have hpair := apex_across hne ha (ap l j m)
    have hvz := Finset.disjoint_iff_ne.mp hlb _ (a l).property _ (p l j k).property
    have hvw (t) := Finset.disjoint_iff_ne.mp hlr _ (a l).property _ (r t).property
    have hwz (t) := Finset.disjoint_iff_ne.mp hrb _ (r t).property _ (p l j k).property
    have hvd := Finset.disjoint_iff_ne.mp hlb _ (a l).property _ (p l j m).property
    apply h _ (a l).property _ (p l j k).property _ (r j).property _ (r j').property
      hww _ (p l j m).property
      (triangle_of_apex (hvw j) hvz (hwz j) ha)
      (triangle_of_apex (hvw j') hvz (hwz j') ha')
    rw [Finset.pair_comm]
    exact triangle_of_apex hne hvz.symm hvd.symm hpair
  refine Parity.no_diagonals hi
    ⟨fun l => (a l).val, fun {_ _} e => a.injective (Subtype.ext e)⟩
    (fun j => (r j).val) (fun k => (b.symm k).val)
    (fun l => ⟨pick l, inj l⟩) ?_
  intro l j
  have hne : (p l j 0 : Point) ≠ (p l j 1 : Point) :=
    fun e => (by decide : (0 : Fin 2) ≠ 1) ((p l j).injective (Subtype.ext e))
  change (b.symm (b (p l j 0))).val + (b.symm (b (p l j 1))).val = (a l).val + (r j).val
  rw [b.symm_apply_apply, b.symm_apply_apply]
  exact two_apices hne (ap l j 0) (ap l j 1)

end
end Triangles16
