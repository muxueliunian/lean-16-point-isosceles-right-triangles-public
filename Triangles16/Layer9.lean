import Triangles16.Layer9_0_512
import Triangles16.Layer9_512_512
import Triangles16.Layer9_1024_512
import Triangles16.Layer9_1536_512
import Triangles16.Layer9_2048_512
import Triangles16.Layer9_2560_512
import Triangles16.Layer9_3072_512
import Triangles16.Layer9_3584_512
import Triangles16.Layer9_4096_512
import Triangles16.Layer9_4608_512
import Triangles16.Layer9_5120_512
import Triangles16.Layer9_5632_512
import Triangles16.Layer9_6144_329

-- 由 src/join_layer.py 生成，按原行号拼接已验收的分块。
namespace Triangles16.Cert.Layer9
open Grid Witness

def checked : List (Checked 6) :=
  Block0_512.checked ++
  Block512_512.checked ++
  Block1024_512.checked ++
  Block1536_512.checked ++
  Block2048_512.checked ++
  Block2560_512.checked ++
  Block3072_512.checked ++
  Block3584_512.checked ++
  Block4096_512.checked ++
  Block4608_512.checked ++
  Block5120_512.checked ++
  Block5632_512.checked ++
  Block6144_329.checked

theorem size : checked.length = 6473 := by
  simp only [checked, List.length_append]
  decide +kernel

theorem verified {P : List ZPoint} (m : P ∈ table checked) : Safe 6 P :=
  table_safe m

#print axioms size
#print axioms verified
end Triangles16.Cert.Layer9
