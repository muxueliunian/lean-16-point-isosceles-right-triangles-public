import Triangles16.Trail

namespace Triangles16.Cert.Eleven
open Finset Witness

def sample11 : List ZPoint :=
  [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]

theorem sample11_size : (plane sample11).card = 11 := by
  rw [plane,card_map]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem sample11_score : (triangles (plane sample11)).card = 43 := by
  rw [faces_score]
  decide +kernel

/-- 等号时允许镜像。 -/
def Classified (P : Finset Point) : Prop :=
  (triangles P).card = 43 ∧ ∃ e : SimMap, P.map e.emb = plane sample11

def target : Trail.Row Classified [] where
  pts := sample11
  proof P e rep := by
    rw [Trail.Valid]
    exact ⟨by rw [← e.score,rep,sample11_score],e,rep⟩

#print axioms sample11_score
end Triangles16.Cert.Eleven
