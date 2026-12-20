import Triangles16.SeedList

/-!
一个等腰直角三角形若能加一点得到四个三角形，这个新点就必须是正方形
缺少的顶点。先把三个旧点送到标准位置，再检查三对旧点的补点重数。
-/
namespace Triangles16
open Finset Cert Witness

private def cornerBase : List ZPoint := [(0,0),(1,-1),(2,0)]

/-- 放大两倍后，只有 (2,2) 能在补点表中出现至少三次。 -/
private theorem corner_hits :
    (places cornerBase).all (fun z =>
      decide (3 ≤ (places cornerBase).count z → z = (2,2))) = true := by
  decide +kernel

private theorem corner_position {v : Point} (fresh : v ∉ plane (cornerBase.map twice))
    (score : (triangles (insert v (plane (cornerBase.map twice)))).card = 4) :
    v = embed (2,2) := by
  have base : (triangles (plane cornerBase)).card = 1 := by
    rw [faces_score]
    decide +kernel
  have doubled : (triangles (plane (cornerBase.map twice))).card = 1 := by
    rw [← plane_twice, SimMap.score, base]
  have eq := drop_card (triangles (insert v (plane (cornerBase.map twice)))) v
  rw [erase_triangles, erase_insert fresh, doubled, score] at eq
  obtain ⟨z,hz,hv,bd⟩ := increment fresh (by omega)
  rw [score,base] at bd
  have hit : 3 ≤ (places cornerBase).count z → z = (2,2) :=
    of_decide_eq_true (List.all_eq_true.mp corner_hits z hz)
  rw [← hv,hit (by omega)]

/-- 对任意实平面等腰直角三角形，能补成四个三角形的第四点唯一。 -/
theorem square_corner_unique {A : Finset Point} {x y : Point}
    (tri : IsRightIsosceles A) (hx : x ∉ A) (hy : y ∉ A)
    (sx : (triangles (insert x A)).card = 4)
    (sy : (triangles (insert y A)).card = 4) : x = y := by
  obtain ⟨e,he⟩ := triangle_frame tri
  let g := e.thenMap scale2
  have old : A.map g.emb = plane (cornerBase.map twice) := by
    rw [← plane_twice, show plane cornerBase = initialTriangle from initial_plane, ← he, map_map]
    rfl
  have forced (v : Point) (fresh : v ∉ A) (score : (triangles (insert v A)).card = 4) :
      g.emb v = embed (2,2) := by
    apply corner_position
    · rw [← old]
      simp [fresh]
    · rw [← old, ← map_insert, g.score, score]
  exact g.emb.injective ((forced x hx sx).trans (forced y hy sy).symm)

#print axioms square_corner_unique
end Triangles16
