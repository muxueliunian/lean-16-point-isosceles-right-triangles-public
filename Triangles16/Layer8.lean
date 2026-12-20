import Triangles16.Layer8_0_512
import Triangles16.Layer8_512_512
import Triangles16.Layer8_1024_512
import Triangles16.Layer8_1536_512
import Triangles16.Layer8_2048_512
import Triangles16.Layer8_2560_174

-- 由 src/join_layer.py 生成，按原行号拼接已验收的分块。
namespace Triangles16.Cert.Layer8
open Grid Witness

def checked : List (Checked 7) :=
  Block0_512.checked ++
  Block512_512.checked ++
  Block1024_512.checked ++
  Block1536_512.checked ++
  Block2048_512.checked ++
  Block2560_174.checked

theorem size : checked.length = 2734 := by
  simp only [checked, List.length_append]
  decide +kernel

theorem verified {P : List ZPoint} (m : P ∈ table checked) : Safe 7 P :=
  table_safe m

#print axioms size
#print axioms verified
end Triangles16.Cert.Layer8
