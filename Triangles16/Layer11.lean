import Triangles16.Layer11_0_512
import Triangles16.Layer11_512_512
import Triangles16.Layer11_1024_512
import Triangles16.Layer11_1536_512
import Triangles16.Layer11_2048_512
import Triangles16.Layer11_2560_512
import Triangles16.Layer11_3072_512
import Triangles16.Layer11_3584_512
import Triangles16.Layer11_4096_512
import Triangles16.Layer11_4608_512
import Triangles16.Layer11_5120_512
import Triangles16.Layer11_5632_512
import Triangles16.Layer11_6144_512
import Triangles16.Layer11_6656_512
import Triangles16.Layer11_7168_512
import Triangles16.Layer11_7680_512
import Triangles16.Layer11_8192_512
import Triangles16.Layer11_8704_512
import Triangles16.Layer11_9216_512
import Triangles16.Layer11_9728_512
import Triangles16.Layer11_10240_512
import Triangles16.Layer11_10752_512
import Triangles16.Layer11_11264_512
import Triangles16.Layer11_11776_512
import Triangles16.Layer11_12288_512
import Triangles16.Layer11_12800_512
import Triangles16.Layer11_13312_512
import Triangles16.Layer11_13824_512
import Triangles16.Layer11_14336_512
import Triangles16.Layer11_14848_512
import Triangles16.Layer11_15360_512
import Triangles16.Layer11_15872_512
import Triangles16.Layer11_16384_512
import Triangles16.Layer11_16896_512
import Triangles16.Layer11_17408_512
import Triangles16.Layer11_17920_512
import Triangles16.Layer11_18432_110

-- 由 src/join_layer.py 生成，按原行号拼接已验收的分块。
namespace Triangles16.Cert.Layer11
open Grid Witness

def checked : List (Checked 4) :=
  Block0_512.checked ++ (
  Block512_512.checked ++ (
  Block1024_512.checked ++ (
  Block1536_512.checked ++ (
  Block2048_512.checked ++ (
  Block2560_512.checked ++ (
  Block3072_512.checked ++ (
  Block3584_512.checked ++ (
  Block4096_512.checked ++ (
  Block4608_512.checked ++ (
  Block5120_512.checked ++ (
  Block5632_512.checked ++ (
  Block6144_512.checked ++ (
  Block6656_512.checked ++ (
  Block7168_512.checked ++ (
  Block7680_512.checked ++ (
  Block8192_512.checked ++ (
  Block8704_512.checked ++ (
  Block9216_512.checked ++ (
  Block9728_512.checked ++ (
  Block10240_512.checked ++ (
  Block10752_512.checked ++ (
  Block11264_512.checked ++ (
  Block11776_512.checked ++ (
  Block12288_512.checked ++ (
  Block12800_512.checked ++ (
  Block13312_512.checked ++ (
  Block13824_512.checked ++ (
  Block14336_512.checked ++ (
  Block14848_512.checked ++ (
  Block15360_512.checked ++ (
  Block15872_512.checked ++ (
  Block16384_512.checked ++ (
  Block16896_512.checked ++ (
  Block17408_512.checked ++ (
  Block17920_512.checked ++ (
  Block18432_110.checked))))))))))))))))))))))))))))))))))))

private theorem join_size {α : Type} {L R : List α} {i j : ℕ}
    (a : L.length = i) (b : R.length = j) : (L ++ R).length = i+j := by
  rw [List.length_append,a,b]

private theorem size0 : Block0_512.checked.length = 512 := by decide +kernel
private theorem size1 : Block512_512.checked.length = 512 := by decide +kernel
private theorem size2 : Block1024_512.checked.length = 512 := by decide +kernel
private theorem size3 : Block1536_512.checked.length = 512 := by decide +kernel
private theorem size4 : Block2048_512.checked.length = 512 := by decide +kernel
private theorem size5 : Block2560_512.checked.length = 512 := by decide +kernel
private theorem size6 : Block3072_512.checked.length = 512 := by decide +kernel
private theorem size7 : Block3584_512.checked.length = 512 := by decide +kernel
private theorem size8 : Block4096_512.checked.length = 512 := by decide +kernel
private theorem size9 : Block4608_512.checked.length = 512 := by decide +kernel
private theorem size10 : Block5120_512.checked.length = 512 := by decide +kernel
private theorem size11 : Block5632_512.checked.length = 512 := by decide +kernel
private theorem size12 : Block6144_512.checked.length = 512 := by decide +kernel
private theorem size13 : Block6656_512.checked.length = 512 := by decide +kernel
private theorem size14 : Block7168_512.checked.length = 512 := by decide +kernel
private theorem size15 : Block7680_512.checked.length = 512 := by decide +kernel
private theorem size16 : Block8192_512.checked.length = 512 := by decide +kernel
private theorem size17 : Block8704_512.checked.length = 512 := by decide +kernel
private theorem size18 : Block9216_512.checked.length = 512 := by decide +kernel
private theorem size19 : Block9728_512.checked.length = 512 := by decide +kernel
private theorem size20 : Block10240_512.checked.length = 512 := by decide +kernel
private theorem size21 : Block10752_512.checked.length = 512 := by decide +kernel
private theorem size22 : Block11264_512.checked.length = 512 := by decide +kernel
private theorem size23 : Block11776_512.checked.length = 512 := by decide +kernel
private theorem size24 : Block12288_512.checked.length = 512 := by decide +kernel
private theorem size25 : Block12800_512.checked.length = 512 := by decide +kernel
private theorem size26 : Block13312_512.checked.length = 512 := by decide +kernel
private theorem size27 : Block13824_512.checked.length = 512 := by decide +kernel
private theorem size28 : Block14336_512.checked.length = 512 := by decide +kernel
private theorem size29 : Block14848_512.checked.length = 512 := by decide +kernel
private theorem size30 : Block15360_512.checked.length = 512 := by decide +kernel
private theorem size31 : Block15872_512.checked.length = 512 := by decide +kernel
private theorem size32 : Block16384_512.checked.length = 512 := by decide +kernel
private theorem size33 : Block16896_512.checked.length = 512 := by decide +kernel
private theorem size34 : Block17408_512.checked.length = 512 := by decide +kernel
private theorem size35 : Block17920_512.checked.length = 512 := by decide +kernel
private theorem size36 : Block18432_110.checked.length = 110 := by decide +kernel

theorem size : checked.length = 18542 := by
  have total := (join_size size0 (join_size size1 (join_size size2 (join_size size3 (join_size size4 (join_size size5 (join_size size6 (join_size size7 (join_size size8 (join_size size9 (join_size size10 (join_size size11 (join_size size12 (join_size size13 (join_size size14 (join_size size15 (join_size size16 (join_size size17 (join_size size18 (join_size size19 (join_size size20 (join_size size21 (join_size size22 (join_size size23 (join_size size24 (join_size size25 (join_size size26 (join_size size27 (join_size size28 (join_size size29 (join_size size30 (join_size size31 (join_size size32 (join_size size33 (join_size size34 (join_size size35 size36))))))))))))))))))))))))))))))))))))
  exact total

theorem verified {P : List ZPoint} (m : P ∈ table checked) : Safe 4 P :=
  table_safe m

#print axioms size
#print axioms verified
end Triangles16.Cert.Layer11
