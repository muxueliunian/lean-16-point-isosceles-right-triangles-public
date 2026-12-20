import Triangles16.Trail7

-- 由 src/trail_proof.py 生成，行号从零开始。
namespace Triangles16.Cert.Trail
open Finset Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

example : test (goal := Finish) (cuts := [12, 17, 23, 30, 40])
    7 [(0,2),(0,3),(0,5),(1,0),(1,2),(2,3)] [⟨(-2,4), r7_1828, ⟨1,0,2,0,false,2⟩⟩,⟨(-2,8), r7_1526, ⟨1,0,2,0,false,2⟩⟩,⟨(0,2), r7_1733, ⟨1,0,0,10,true,2⟩⟩,⟨(2,6), r7_1829, ⟨-1,0,4,10,false,2⟩⟩,⟨(2,8), r7_1736, ⟨-1,0,4,0,true,2⟩⟩,⟨(4,2), r7_1520, ⟨0,-1,0,4,false,2⟩⟩,⟨(4,10), r7_769, ⟨0,-1,10,4,true,2⟩⟩,⟨(6,2), r7_1219, ⟨0,1,10,0,false,2⟩⟩,⟨(6,4), r7_1786, ⟨1,0,0,0,false,2⟩⟩] = false := by decide +kernel

def r6_384 : Row Finish [7, 12, 17, 23, 30, 40] :=
  accept 7 [(0,2),(0,3),(0,5),(1,0),(1,2),(2,3)]
    [⟨(-4,2), r7_1778, ⟨1,0,4,10,true,2⟩⟩,
     ⟨(-2,4), r7_1828, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), r7_1526, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), r7_1733, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(2,6), r7_1829, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(2,8), r7_1736, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,2), r7_1520, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,10), r7_769, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(6,2), r7_1219, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), r7_1786, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

end Triangles16.Cert.Trail
