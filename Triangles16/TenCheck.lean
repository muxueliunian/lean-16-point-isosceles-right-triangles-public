import Triangles16.TenData

/-! 为单独证明九点和十点上界，调整低层的保留门槛。 -/
namespace Triangles16.Cert

def tenCut : ℕ → ℕ
  | 6 => 7
  | 7 => 12
  | 8 => 18
  | 9 => 26
  | 10 => 36
  | n => threshold n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 60000000 in
theorem ten_valid : valid tenCut ten = true := by decide +kernel

#print axioms ten_valid
end Triangles16.Cert
