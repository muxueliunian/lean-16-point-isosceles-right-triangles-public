import Triangles16.Statement
import Mathlib.Data.Finset.Powerset

/-! 附录 A 第 44 页的构型。所有三点子集在整数上计算，随后嵌入实平面。 -/
namespace Triangles16
namespace Witness

abbrev ZPoint := ℤ × ℤ

def sample : Finset ZPoint :=
  {(3, 0), (2, 1), (4, 1), (1, 2), (3, 2), (5, 2), (0, 3), (2, 3),
   (3, 3), (4, 3), (6, 3), (1, 4), (3, 4), (5, 4), (2, 5), (4, 5)}

def d (a b : ZPoint) := (a.1 - b.1)^2 + (a.2 - b.2)^2

def face (T : Finset ZPoint) : Prop :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
    0 < d a b ∧ d a b = d a c ∧
    (b.1-a.1)*(c.1-a.1) + (b.2-a.2)*(c.2-a.2) = 0 ∧ T = {a,b,c}

instance : DecidablePred face := fun T => by unfold face; infer_instance

theorem sample_size : sample.card = 16 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem sample_score : ((sample.powersetCard 3).filter face).card = 97 := by
  decide +kernel

noncomputable def embed : ZPoint ↪ Point where
  toFun p := ((p.1 : ℝ), (p.2 : ℝ))
  inj' := by
    intro a b h
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst h))
      (Int.cast_injective (congrArg Prod.snd h))

theorem geometry (a b c : ZPoint) :
    (0 < squaredDist (embed a) (embed b) ∧
      squaredDist (embed a) (embed b) = squaredDist (embed a) (embed c) ∧
      ((embed b).1 - (embed a).1) * ((embed c).1 - (embed a).1) +
        ((embed b).2 - (embed a).2) * ((embed c).2 - (embed a).2) = 0) ↔
    (0 < d a b ∧ d a b = d a c ∧
      (b.1-a.1)*(c.1-a.1) + (b.2-a.2)*(c.2-a.2) = 0) := by
  have fst (p : ZPoint) : (embed p).1 = (p.1 : ℝ) := rfl
  have snd (p : ZPoint) : (embed p).2 = (p.2 : ℝ) := rfl
  simp only [squaredDist, d, fst, snd]
  norm_cast

theorem transfer {T : Finset ZPoint} (h : T.card = 3) :
    IsRightIsosceles (T.map embed) ↔ face T := by
  constructor
  · rintro ⟨_, a, b, c, eq, geom⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (show a ∈ T.map embed by rw [eq]; simp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (show b ∈ T.map embed by rw [eq]; simp)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (show c ∈ T.map embed by rw [eq]; simp)
    obtain ⟨hp, he, ho⟩ := (geometry x y z).mp geom
    refine ⟨x, hx, y, hy, z, hz, hp, he, ho, Finset.map_injective embed ?_⟩
    simpa using eq
  · rintro ⟨x, _, y, _, z, _, hp, he, ho, eq⟩
    refine ⟨by simpa using h, embed x, embed y, embed z, ?_, (geometry x y z).mpr ⟨hp, he, ho⟩⟩
    simp [eq]

end Witness

open Witness in
theorem attainable_97 : 97 ∈ attainableCounts := by
  classical
  refine ⟨sample.map embed, ((sample.map embed).powersetCard 3).filter IsRightIsosceles,
    by simpa using sample_size, ?_, ?_⟩
  · intro T
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  · rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
    convert sample_score using 2
    exact Finset.filter_congr fun _ h => transfer (Finset.mem_powersetCard.mp h).2

end Triangles16
