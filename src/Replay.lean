import Triangles16.FiniteRun

/-! 复现实验。不读取任何外部代表表，也不产生内核证明项。
    以当前 check.ps1 的 LEAN_PATH 从仓库根目录执行 lean --run src/Replay.lean。 -/
open Triangles16 Triangles16.Cert

private def report (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main : IO Unit := do
  report "从单个三角形重建普通生成层"
  let ordinary8 := normalGrowth 5
  report s!"普通八点 {ordinary8.length}"
  let dbl := selectSeeds doubleSeeds
  report s!"双锚候选 {dbl.length}"
  let shared := selectSeeds sharedSeeds
  report s!"共同锚点候选 {shared.length}"
  let mut c := compact (ordinary8 ++ (dbl ++ shared))
  for n in [8:15] do
    unless c.all below do throw (IO.userError s!"{n} 点超出上界")
    report s!"{n} 点 {c.length} 行通过"
    c := compact (c.flatMap (rise (threshold (n+1))))
  unless c.all terminal do throw (IO.userError "十五点检查失败")
  report s!"15 点 {c.length} 行通过，运行时验算全部通过"
