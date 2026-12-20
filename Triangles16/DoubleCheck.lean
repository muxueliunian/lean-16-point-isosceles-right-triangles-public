import Triangles16.TrailBridge

/-!
把双锚定位的实际候选逐个配给已验收的代表。空记录只允许点数不对的退化框架。
同一位置的对应关系由两个列表同步递归检查，长度不同一律拒绝。
-/
namespace Triangles16.Cert.Trail
open Witness

variable {cuts : List ℕ} {n : ℕ} {C : Shapes}
  {proofs : List (Option (Row Finish cuts × Transform))}

def checkFrames {cuts : List ℕ} (n : ℕ) :
    Shapes → List (Option (Row Finish cuts × Transform)) → Bool
  | [], [] => true
  | L :: rest, some (row,t) :: tail =>
      t.check L row.pts && checkFrames n rest tail
  | L :: rest, none :: tail =>
      decide (L.toFinset.card ≠ n) && checkFrames n rest tail
  | _, _ => false

theorem covered_of_check (ok : checkFrames n C proofs = true) : Covered n cuts C := by
  induction C generalizing proofs with
  | nil => intro L m; simp at m
  | cons L C ih =>
    intro Q m size
    cases proofs with
    | nil => simp [checkFrames] at ok
    | cons w tail =>
      cases w with
      | none =>
        simp only [checkFrames,Bool.and_eq_true,decide_eq_true_eq] at ok
        rcases List.mem_cons.mp m with rfl | mem
        · exact (ok.1 size).elim
        · exact ih ok.2 _ mem size
      | some pair =>
        obtain ⟨row,t⟩ := pair
        simp only [checkFrames,Bool.and_eq_true] at ok
        rcases List.mem_cons.mp m with rfl | mem
        · exact ⟨row,t,ok.1⟩
        · exact ih ok.2 _ mem size

-- 重合点可排除。漏行、空白替代真实框架和末尾多行都应当拒绝。
example : checkFrames (cuts := []) 2 [[(1,1),(1,1)]] [none] = true := by decide +kernel
example : checkFrames (cuts := []) 2 [[(1,1),(1,2)]] [none] = false := by decide +kernel
example : checkFrames (cuts := []) 2 [[(1,1),(1,1)]] [] = false := by decide +kernel
example : checkFrames (cuts := []) 2 [] [none] = false := by decide +kernel

#print axioms covered_of_check
end Triangles16.Cert.Trail
