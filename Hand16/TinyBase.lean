import Hand16.Split
import Hand16.Frame

/-! The first three columns by the splitting law. The pair count also
records exactly which of the two centres is used. -/
namespace Triangles16.Hand
open Finset
noncomputable section
open scoped Classical

theorem score_at_most_triples (S : Cloud) : score S ≤ S.card.choose 3 := by
  rw [score_eq,faces,← card_powersetCard]
  exact card_le_card (filter_subset _ _)

theorem pair_gain {x y : Point} (xy : x ≠ y) (C : Cloud) :
    gain {x,y} C = (if center x y ∈ C then 1 else 0) +
      (if center y x ∈ C then 1 else 0) := by
  rw [gain,edges,card_filter,sum_product]
  simp only [sum_insert (show x ∉ ({y} : Cloud) by simpa using xy),sum_singleton]
  simp [xy,xy.symm]

theorem pair_total {x y : Point} (xy : x ≠ y) (C : Cloud) :
    total {x,y} C = (if center x y ∈ C then 1 else 0) +
      (if center y x ∈ C then 1 else 0) := by
  have h := score_at_most_triples {x,y}
  rw [card_pair xy] at h
  change score {x,y} ≤ 0 at h
  rw [total,Nat.eq_zero_of_le_zero h,zero_add,pair_gain xy]

theorem tiny_three (n k : ℕ) (pos : 1 ≤ n) (hi : n ≤ 3) (size : n+k ≤ 16) :
    Bound n k := by
  intro S C s sn ck
  by_cases one : n = 1
  · rw [singleton_side (sn.trans one)]
    exact Nat.zero_le _
  obtain ⟨U,V,h,g⟩ := s.decompose (by omega)
  have split := h.size
  have a := card_pos.mpr h.left
  have b := h.le
  have u : U.card = 1 := by omega
  have upper := h.basic_bound C
  rw [u,ck,show V.card = n-1 by omega] at upper
  have bd := score_at_most_triples S
  rw [sn] at bd
  rw [total,g]
  apply (Nat.add_le_add bd upper).trans
  have cases : n = 2 ∨ n = 3 := by omega
  have tab : ∀ i : Fin 17, (2 : ℕ).choose 3 + basic 1 (2-1) i.val ≤ cap 2 i.val ∧
      (3 : ℕ).choose 3 + basic 1 (3-1) i.val ≤ cap 3 i.val := by decide +kernel
  have sol := tab ⟨k,by omega⟩
  rcases cases with rfl|rfl
  · exact sol.1
  · exact sol.2

/-- Two consecutive edges in a quarter-turn orbit give the T shape. -/
private theorem tee_chain {a x y z : Point} {V : Cloud}
    (n : V.card = 3) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (xy : x ≠ y) (yz : y ≠ z) (ax : a ≠ x)
    (p : quarter a x = y) (q : quarter a y = z) : Fits (insert a V) tee := by
  obtain ⟨e,ha,he,rot⟩ := pair_frame ax (by norm_num : ((0,0) : Point) ≠ (1,0))
  have ey : e.emb y = (0,1) := by rw [← p,rot,ha,he]; norm_num [quarter]
  have ez : e.emb z = (-1,0) := by rw [← q,rot,ha,ey]; norm_num [quarter]
  have xz : x ≠ z := by intro h; rw [h,ez] at he; norm_num at he
  have sub : ({x,y,z} : Cloud) ⊆ V := by simp [insert_subset_iff,hx,hy,hz]
  have eq := eq_of_subset_of_card_le sub (by rw [n,card_triple_eq_three_iff.mpr ⟨xy,xz,yz⟩])
  refine ⟨e,?_⟩
  rw [← eq,map_insert,map_insert,map_insert,map_singleton,ha,he,ey,ez]
  rw [pair_comm ((0,1) : Point) (-1,0)]
  simp [tee,plane,emb_apply]

theorem tee_at {a : Point} {V : Cloud} (n : V.card = 3) (t : 2 ≤ gain V {a}) :
    Fits (insert a V) tee := by
  obtain ⟨⟨x,y⟩,m,⟨z,w⟩,m',diff⟩ := one_lt_card.mp t
  obtain ⟨hx,hy,xy,p⟩ := mem_edges.mp m
  obtain ⟨hz,hw,zw,q⟩ := mem_edges.mp m'
  rw [mem_singleton] at p q
  have ax := (apex_ne (center_apex xy)).1
  have az := (apex_ne (center_apex zw)).1
  rw [p] at ax
  rw [q] at az
  rw [center_eq_iff] at p q
  by_cases yz : y = z
  · subst z
    exact tee_chain n hx hy hw xy zw ax p q
  by_cases wx : w = x
  · subst x
    exact tee_chain n hz hw hy zw xy az q p
  have xz : x ≠ z := by
    rintro rfl
    exact diff (Prod.ext rfl (p.symm.trans q))
  have yw : y ≠ w := by
    intro eq
    apply xz
    have e := p.trans (eq.trans q.symm)
    simp only [quarter,Prod.mk.injEq] at e
    exact Prod.ext (by linarith [e.2]) (by linarith [e.1])
  have sub : ({x,y,z,w} : Cloud) ⊆ V := by simp [insert_subset_iff,hx,hy,hz,hw]
  have sz := card_le_card sub
  have four : ({x,y,z,w} : Cloud).card = 4 :=
    card_eq_four.mpr ⟨x,y,z,w,xy,xz,Ne.symm wx,yz,yw,zw,rfl⟩
  omega

#print axioms pair_total
#print axioms tiny_three
#print axioms tee_at
end
end Triangles16.Hand
