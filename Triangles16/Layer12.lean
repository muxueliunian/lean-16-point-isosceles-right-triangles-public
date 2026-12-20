import Triangles16.Layer12_0_512
import Triangles16.Layer12_512_512
import Triangles16.Layer12_1024_512
import Triangles16.Layer12_1536_512
import Triangles16.Layer12_2048_512
import Triangles16.Layer12_2560_512
import Triangles16.Layer12_3072_512
import Triangles16.Layer12_3584_512
import Triangles16.Layer12_4096_512
import Triangles16.Layer12_4608_512
import Triangles16.Layer12_5120_512
import Triangles16.Layer12_5632_512
import Triangles16.Layer12_6144_512
import Triangles16.Layer12_6656_512
import Triangles16.Layer12_7168_512
import Triangles16.Layer12_7680_512
import Triangles16.Layer12_8192_168

-- 由 src/join_layer.py 生成，按原行号拼接已验收的分块。
namespace Triangles16.Cert.Layer12
open Grid Witness

def checked : List (Checked 3) :=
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
  Block6144_512.checked ++
  Block6656_512.checked ++
  Block7168_512.checked ++
  Block7680_512.checked ++
  Block8192_168.checked

theorem size : checked.length = 8360 := by
  simp only [checked, List.length_append]
  decide +kernel

theorem verified {P : List ZPoint} (m : P ∈ table checked) : Safe 3 P :=
  table_safe m

#print axioms size
#print axioms verified
end Triangles16.Cert.Layer12
