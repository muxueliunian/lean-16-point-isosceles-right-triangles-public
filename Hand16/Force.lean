import Hand16.Profiles

/-! In the equality cases every external point has positive weight.
Keep all ties at the last included weight. -/
namespace Triangles16.Hand
open Finset

def selections (L : Shape) (r k : ℕ) : Finset Shape :=
  ((allowed L r).powersetCard k).filter fun A => heavy L r ⊆ A

theorem tight_shape {S C : Cloud} {L : Shape} {k r : ℕ} (fit : Fits S L)
    (ap : Apart S C) (size : C.card = k) (pos : 0 < r) (hi : bill L r k ≤ total S C) :
    ∃ A ∈ selections L r k, ∃ e : SimMap, S.map e.emb = plane (twice L) ∧
      C.map e.emb = plane A := by
  classical
  obtain ⟨e,rep⟩ := fit
  have a := ap.map e
  rw [rep] at a
  obtain ⟨lb,ub⟩ := bill_tight a pos (by
    rw [card_map,size,← rep,total_map]; exact hi)
  let f := e.thenMap double
  have old : S.map f.emb = plane (twice L) := by
    change S.map (e.emb.trans double.emb) = _
    rw [← map_map,rep,double_plane]
  rw [map_map] at lb ub
  change plane (heavy L r) ⊆ C.map f.emb at lb
  change C.map f.emb ⊆ plane (allowed L r) at ub
  let A := (allowed L r).filter fun z => emb z ∈ C.map f.emb
  have eq : C.map f.emb = plane A := by
    ext p
    constructor
    · intro m
      obtain ⟨x,hx,rfl⟩ := mem_map.mp (ub m)
      exact emb_mem.mpr (mem_filter.mpr ⟨hx,m⟩)
    · intro m
      obtain ⟨x,hx,rfl⟩ := mem_map.mp m
      exact (mem_filter.mp hx).2
  rw [eq] at lb
  have n := congrArg Finset.card eq
  rw [card_map,plane_card,size] at n
  exact ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,n.symm⟩,
    (map_subset_map (f := emb)).mp lb⟩,f,old,eq⟩

theorem force_union {S C : Cloud} {L R : Shape} {k r : ℕ} (fit : Fits S L)
    (ap : Apart S C) (size : C.card = k) (pos : 0 < r) (hi : bill L r k ≤ total S C)
    (t : Motion)
    (all : ∀ A ∈ selections L r k, t.matchesShape (twice L ∪ A) R = true) :
    Fits (S ∪ C) R := by
  obtain ⟨A,h,e,p,q⟩ := tight_shape fit ap size pos hi
  apply (fits_map e _ R).mp
  rw [map_union,p,q,← plane_union]
  exact Motion.sound (all A h)

theorem force_score {S C : Cloud} {L : Shape} {k r m : ℕ} (fit : Fits S L)
    (ap : Apart S C) (size : C.card = k) (pos : 0 < r) (hi : bill L r k ≤ total S C)
    (all : ∀ A ∈ selections L r k, inside A ≤ m) : score C ≤ m := by
  obtain ⟨A,h,e,_,q⟩ := tight_shape fit ap size pos hi
  rw [← score_map e,q,inside_real]
  exact all A h

#print axioms tight_shape
#print axioms force_union
end Triangles16.Hand
