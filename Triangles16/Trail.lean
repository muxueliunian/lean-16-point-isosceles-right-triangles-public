import Triangles16.GridCount

/-!
沿一串给定门槛增加有正度的新点。终点可以是要证明的性质，也可以是 False，
后者表示根本走不到最后一层。只限制用于验算的代表，实点集本身没有网格限制。
-/
namespace Triangles16.Cert.Trail
open Finset Witness Grid

def Valid (goal : Finset Point → Prop) : List ℕ → Finset Point → Prop
  | [], P => goal P
  | gate :: tail, P => ∀ (S : Finset Point) (v : Point), v ∈ S → S.erase v = P →
      0 < degree (triangles S) v → gate ≤ (triangles S).card → Valid goal tail S

structure Row (goal : Finset Point → Prop) (cuts : List ℕ) where
  pts : List ZPoint
  proof : ∀ (S : Finset Point) (e : SimMap), S.map e.emb = plane pts → Valid goal cuts S

structure Link (goal : Finset Point → Prop) (cuts : List ℕ) where
  z : ZPoint
  dest : Row goal cuts
  tr : Transform

variable {goal : Finset Point → Prop} {cuts : List ℕ} {gate : ℕ}

def test (gate : ℕ) (P : List ZPoint) (links : List (Link goal cuts)) : Bool :=
  fits P && decide (P.length ≤ 15 ∧ (P.map twice).Nodup) &&
    covers P gate (links.map Link.z) &&
    links.all (fun l => l.tr.check (l.z :: P.map twice) l.dest.pts)

theorem step {P : List ZPoint} {links : List (Link goal cuts)}
    (ok : test gate P links = true) (R : Finset Point) (e : SimMap)
    (rep : R.map e.emb = plane P) : Valid goal (gate :: cuts) R := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fit,len,no⟩,covered⟩,maps⟩ := ok
  rw [Valid]
  intro S v hv old pos high
  let g := e.thenMap scale2
  have prev : (S.erase v).map g.emb = plane (P.map twice) := by
    rw [← plane_twice,← rep,← old,map_map]
    rfl
  have new : insert (g.emb v) (plane (P.map twice)) = S.map g.emb := by
    rw [← prev,← map_insert,insert_erase hv]
  have fresh : g.emb v ∉ plane (P.map twice) := by rw [← prev]; simp
  obtain ⟨z,hz,eq,bound⟩ := increment fresh (by rw [new,g.degree_eq]; exact pos)
  rw [new,g.score] at bound
  have free : z ∉ P.map twice := fun m => fresh
    (eq ▸ (show embed z ∈ plane (P.map twice) from mem_map_of_mem _ (List.mem_toFinset.mpr m)))
  have present := covers_sound fit len covered hz free
    ((high.trans bound).trans (Nat.add_le_add_right (mass_upper fit len no) _))
  obtain ⟨l,ml,rfl⟩ := List.mem_map.mp present
  obtain ⟨f,hf⟩ := Transform.sound (List.all_eq_true.mp maps l ml)
  have child : S.map g.emb = plane (l.z :: P.map twice) := by
    rw [← new,← eq]
    simp [plane]
  apply l.dest.proof S (g.thenMap f)
  change (S.map (g.emb.trans f.emb)) = _
  rw [← map_map,child]
  exact hf

def accept (gate : ℕ) (P : List ZPoint) (links : List (Link goal cuts))
    (ok : test gate P links = true) : Row goal (gate :: cuts) :=
  ⟨P,step ok⟩

theorem start (row : Row goal cuts) (tr : Transform)
    (ok : tr.check [(0,0),(1,-1),(2,0)] row.pts = true)
    {P : Finset Point} (tri : IsRightIsosceles P) : Valid goal cuts P := by
  obtain ⟨e,he⟩ := triangle_frame tri
  obtain ⟨f,hf⟩ := Transform.sound ok
  apply row.proof P (e.thenMap f)
  change P.map (e.emb.trans f.emb) = _
  rw [← map_map,he,← initial_plane]
  exact hf

#print axioms step
#print axioms start
end Triangles16.Cert.Trail
