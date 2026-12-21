import Hand16.Transfer
import Hand16.HitsRotate

/-! When all fourteen rotations land in the larger part, both images
are present in any frame. Six original vertices have opposite partners. -/
namespace Triangles16.Hand.Midpoint
open Finset
noncomputable section
variable {S V : Cloud} {a : Point}

/-- Both orientations of each of the seven points are required. -/
def Both (S V : Cloud) (a : Point) : Prop :=
  ∀ x ∈ S, quarter a x ∈ V ∧ backTurn a x ∈ V

theorem both_of_high (s : S.card = 7) (high : 14 ≤ weight S V a) : Both S V a := by
  rw [weight_overlap] at high
  have h := card_le_card (inter_subset_left (s₁ := S) (s₂ := V.image (quarter a)))
  have h' := card_le_card (inter_subset_left (s₁ := S) (s₂ := V.image (backTurn a)))
  have p : S ∩ V.image (quarter a) = S := eq_of_subset_of_card_le inter_subset_left (by omega)
  have q : S ∩ V.image (backTurn a) = S := eq_of_subset_of_card_le inter_subset_left (by omega)
  intro x hx
  have u : x ∈ V.image (quarter a) := (mem_inter.mp (p.symm ▸ hx)).2
  have v : x ∈ V.image (backTurn a) := (mem_inter.mp (q.symm ▸ hx)).2
  obtain ⟨y,hy,ey⟩ := mem_image.mp u
  obtain ⟨z,hz,ez⟩ := mem_image.mp v
  constructor
  · rw [← ez,quarter_backTurn]; exact hz
  · rw [← ey,backTurn_quarter]; exact hy

private theorem other (x y z : Point)
    (p : quarter a x = y ∨ backTurn a x = y)
    (q : quarter a x = z ∨ backTurn a x = z)
    (ne : y ≠ z) (hy : y ∈ V) (hz : z ∈ V) : quarter a x ∈ V ∧ backTurn a x ∈ V := by
  rcases p with p|p <;> rcases q with q|q
  · exact (ne (p.symm.trans q)).elim
  · rw [p,q]; exact ⟨hy,hz⟩
  · rw [p,q]; exact ⟨hz,hy⟩
  · exact (ne (p.symm.trans q)).elim

theorem Both.map (both : Both S V a) (dj : Disjoint S V) (e : SimMap) :
    Both (S.map e.emb) (V.map e.emb) (e.emb a) := by
  intro p mp
  obtain ⟨x,mx,rfl⟩ := mem_map.mp mp
  obtain ⟨hy,hz⟩ := both x mx
  have xy := disjoint_iff_ne.mp dj _ mx _ hy
  have xz := disjoint_iff_ne.mp dj _ mx _ hz
  have yz : quarter a x ≠ backTurn a x := by
    intro eq
    have t : center x (quarter a x) = a := center_eq_iff.mpr rfl
    have u : center (quarter a x) x = a := center_eq_iff_back.mpr eq.symm
    exact center_ne_swap xy (t.trans u.symm)
  refine other _ _ _ ?_ ?_ (e.emb.injective.ne yz) (mem_map_of_mem e.emb hy) (mem_map_of_mem e.emb hz)
  · have t : center x (quarter a x) = a := center_eq_iff.mpr rfl
    rcases mapped_centers e xy with ⟨p,_⟩|⟨p,_⟩ <;> rw [t] at p
    · exact .inl (center_eq_iff.mp p.symm)
    · exact .inr (center_eq_iff_back.mp p.symm)
  · have t : center (backTurn a x) x = a := center_eq_iff_back.mpr rfl
    rcases mapped_centers e xz with ⟨_,p⟩|⟨_,p⟩ <;> rw [t] at p
    · exact .inr (center_eq_iff_back.mp p.symm)
    · exact .inl (center_eq_iff.mp p.symm)

def mates (S : Cloud) (a : Point) : Cloud :=
  S.filter fun x => a+a-x ∈ S

theorem six_mates (s : S.card = 7) (v : V.card = 8) (both : Both S V a) :
    6 ≤ (mates S a).card := by
  let F := S.image (quarter a)
  let G := S.image (backTurn a)
  have f : Function.Injective (quarter a) := Function.LeftInverse.injective (backTurn_quarter a)
  have g : Function.Injective (backTurn a) := Function.LeftInverse.injective (quarter_backTurn a)
  have sizeF : F.card = 7 := (card_image_of_injective _ f).trans s
  have sizeG : G.card = 7 := (card_image_of_injective _ g).trans s
  have sub : F ∪ G ⊆ V := union_subset (image_subset_iff.mpr (fun x hx => (both x hx).1))
    (image_subset_iff.mpr (fun x hx => (both x hx).2))
  have cap := card_le_card sub
  have eq := card_union_add_card_inter F G
  have lo : 6 ≤ (F ∩ G).card := by omega
  refine lo.trans (card_le_card_of_injOn (backTurn a) ?_ g.injOn)
  intro x hx
  obtain ⟨l,r⟩ := mem_inter.mp hx
  obtain ⟨y,hy,ey⟩ := mem_image.mp l
  obtain ⟨z,hz,ez⟩ := mem_image.mp r
  have flip : a+a-backTurn a x = quarter a x := by
    ext <;> simp only [quarter,backTurn,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] <;> ring
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [← ey,backTurn_quarter]; exact hy
  · rw [flip,← ez,quarter_backTurn]; exact hz

#print axioms both_of_high
#print axioms Both.map
#print axioms six_mates
end
end Triangles16.Hand.Midpoint
