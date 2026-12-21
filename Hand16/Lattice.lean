import Hand16.Score
import Mathlib.Data.Finset.Prod

/-! Integer checks for the displayed examples in the hand proof.
No table of point sets is imported. -/
namespace Triangles16.Hand
open Finset

abbrev Z := ℤ × ℤ
abbrev Shape := Finset Z

noncomputable def emb : Z ↪ Point where
  toFun p := ((p.1 : ℝ),(p.2 : ℝ))
  inj' := by
    intro x y e
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst e))
      (Int.cast_injective (congrArg Prod.snd e))

noncomputable def plane (L : Shape) := L.map emb
@[simp] theorem emb_mem {p : Z} {L : Shape} : emb p ∈ plane L ↔ p ∈ L :=
  mem_map' emb
@[simp] theorem plane_card (L : Shape) : (plane L).card = L.card := card_map _
theorem plane_union (L R : Shape) : plane (L ∪ R) = plane L ∪ plane R := map_union _ _

def dbl (p : Z) : Z := (2*p.1,2*p.2)
def mid (x y : Z) : Z := (x.1+y.1+x.2-y.2,x.2+y.2+y.1-x.1)
def twice (L : Shape) := L.image dbl
def arc (x y : Z) : Z := (x.1-(y.2-x.2),x.2+(y.1-x.1))

noncomputable def double : SimMap where
  emb := ⟨fun p => (2*p.1,2*p.2), by
    intro a b eq
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext (by linarith [eq.1]) (by linarith [eq.2])⟩
  scale := 4
  pos := by norm_num
  dist a b := by
    change squaredDist (2*a.1,2*a.2) (2*b.1,2*b.2) = 4 * squaredDist a b
    simp only [squaredDist]; ring

theorem emb_apply (p : Z) : emb p = ((p.1 : ℝ),(p.2 : ℝ)) := rfl
theorem double_apply (p : Point) : double.emb p = (2*p.1,2*p.2) := rfl

@[simp] theorem arc_real (x y : Z) : emb (arc x y) = quarter (emb x) (emb y) := by
  change (((x.1-(y.2-x.2) : ℤ) : ℝ),((x.2+(y.1-x.1) : ℤ) : ℝ)) = _
  simp [quarter,emb_apply]

@[simp] theorem double_emb (x : Z) : double.emb (emb x) = emb (dbl x) := by
  simp [dbl,emb_apply,double_apply]

@[simp] theorem double_center (x y : Z) : double.emb (center (emb x) (emb y)) = emb (mid x y) := by
  simp [mid,center,emb_apply,double_apply]
  constructor <;> ring

@[simp] theorem double_plane (L : Shape) : (plane L).map double.emb = plane (twice L) := by
  ext a
  rw [mem_map,plane,plane,mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    exact ⟨dbl z,mem_image_of_mem _ hz,(double_emb z).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨emb z,mem_map_of_mem _ hz,double_emb z⟩

def inside (L : Shape) : ℕ :=
  ((L ×ˢ L).filter fun p => p.1 ≠ p.2 ∧ mid p.1 p.2 ∈ twice L).card

open scoped Classical in
theorem gain_real (L : Shape) (C : Cloud) :
    gain (plane L) C =
      ((L ×ˢ L).filter fun p => p.1 ≠ p.2 ∧ emb (mid p.1 p.2) ∈ C.map double.emb).card := by
  classical
  have t (x y : Z) : emb (mid x y) ∈ C.map double.emb ↔ center (emb x) (emb y) ∈ C := by
    rw [← double_center,mem_map']
  symm
  refine card_bij (fun p _ => (emb p.1,emb p.2)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    rw [mem_edges]
    obtain ⟨p,ne,c⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp p
    exact ⟨emb_mem.mpr hx,emb_mem.mpr hy,emb.injective.ne ne,(t x y).mp c⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    exact Prod.ext (emb.injective (congrArg Prod.fst e)) (emb.injective (congrArg Prod.snd e))
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,ne,c⟩ := mem_edges.mp h
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact ⟨(u,v),mem_filter.mpr ⟨mk_mem_product hu hv,fun e => ne (congrArg emb e),(t u v).mpr c⟩,rfl⟩

theorem inside_real (L : Shape) : score (plane L) = inside L := by
  classical
  rw [score,gain_real,double_plane,inside]
  exact congrArg card (filter_congr fun _ _ => and_congr_right fun _ => emb_mem)

def Fits (S : Cloud) (L : Shape) : Prop := ∃ e : SimMap, S.map e.emb = plane L

theorem Fits.score_eq {S : Cloud} {L : Shape} (h : Fits S L) : score S = inside L := by
  obtain ⟨e,r⟩ := h
  rw [← score_map e,r,inside_real]

#print axioms inside_real
end Triangles16.Hand
