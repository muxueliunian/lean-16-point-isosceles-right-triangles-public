import Triangles16.Layer8
import Triangles16.TrailBridge

-- 由 src/trail_proof.py 生成，行号从零开始。
namespace Triangles16.Cert.Trail
open Finset Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

example : test (goal := Finish) (cuts := [17, 23, 30, 40])
    12 [(0,2),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2)] [⟨(4,0), fromEight Layer8.r8_753, ⟨1,0,0,0,false,2⟩⟩,⟨(4,2), fromEight Layer8.r8_757, ⟨1,0,0,0,false,2⟩⟩,⟨(4,4), fromEight Layer8.r8_758, ⟨1,0,0,0,false,2⟩⟩,⟨(6,0), fromEight Layer8.r8_736, ⟨1,0,0,0,false,2⟩⟩,⟨(7,3), fromEight Layer8.r8_1492, ⟨1,1,4,-4,false,2⟩⟩,⟨(8,6), fromEight Layer8.r8_748, ⟨1,0,0,0,false,2⟩⟩,⟨(10,2), fromEight Layer8.r8_2146, ⟨0,-1,6,10,true,2⟩⟩,⟨(10,4), fromEight Layer8.r8_667, ⟨1,0,0,6,true,2⟩⟩,⟨(10,6), fromEight Layer8.r8_2542, ⟨0,-1,6,10,true,2⟩⟩] = false := by decide +kernel

def r7_512 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_403, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_753, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_757, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_758, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_736, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1492, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_748, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2146, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_667, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2542, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_513 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_541, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_764, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_761, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_762, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_763, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_260, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_739, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_753, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1499, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2155, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1620, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_514 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_765, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_740, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_754, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_761, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2171, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_515 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(3,2),(4,1),(4,2),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_766, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_259, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_541, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2176, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_516 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [⟨(-4,-4), fromEight Layer8.r8_1600, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_330, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_2293, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1883, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1014, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_773, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1019, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_1979, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_766, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_768, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_770, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_772, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_651, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2419, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_1374, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1497, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,-8), fromEight Layer8.r8_1219, ⟨0,-1,8,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_747, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_765, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_769, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_771, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1240, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1495, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1496, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1498, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_2514, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2367, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_261, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_741, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_755, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_762, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_767, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,-1), fromEight Layer8.r8_526, ⟨-1,-1,12,8,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1408, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1493, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1494, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1725, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_750, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1252, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_838, ⟨-1,1,8,-4,true,2⟩⟩,
     ⟨(9,3), fromEight Layer8.r8_1770, ⟨-1,1,8,-4,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2677, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2428, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2174, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_671, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2545, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_2017, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2602, ⟨0,-1,4,12,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1622, ⟨0,-1,4,12,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2095, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_517 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_768, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2178, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_518 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,3),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_769, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_742, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2175, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_519 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_770, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_743, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2179, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_520 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(3,1),(4,0),(4,1),(4,2)]
    [⟨(0,-4), fromEight Layer8.r8_2117, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_771, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2220, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_744, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_756, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_763, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2121, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2177, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2122, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2118, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_521 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_772, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_764, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2180, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_522 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_773, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1128, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_523 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_539, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_761, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_774, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_745, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_757, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2156, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_524 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_529, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_775, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_642, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_762, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_774, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_776, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_746, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_758, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_751, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2159, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2543, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1621, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_525 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_768, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2184, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_526 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_770, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_759, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_775, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2185, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_527 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(2,4),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_771, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_760, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_776, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_752, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2183, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_528 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,2),(2,4),(3,1)]
    [⟨(-4,0), fromEight Layer8.r8_1349, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_537, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2186, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_762, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1623, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_778, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_780, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_777, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_779, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_529 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,4),(3,1),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_763, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_779, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_530 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,3),(2,4),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_764, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_780, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_531 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,2),(2,3),(3,2),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_1397, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_931, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_683, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_532 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,1),(2,2),(3,2),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_1447, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_783, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_782, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_685, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1322, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1499, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_190, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_781, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1409, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1379, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_533 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,2),(2,3),(3,3),(4,1)]
    [⟨(2,6), fromEight Layer8.r8_688, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_781, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_689, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_534 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,2),(3,3),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_785, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_409, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_784, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1410, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_690, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_535 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,1),(2,3),(3,3),(4,1)]
    [⟨(0,-2), fromEight Layer8.r8_1944, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1462, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_787, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_786, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_201, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_781, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1411, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_692, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1381, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_536 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,1),(3,3),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_788, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_410, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1412, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_693, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_537 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,1),(2,0),(2,2),(3,2),(4,0)]
    [⟨(0,2), fromEight Layer8.r8_152, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1417, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_790, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_198, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_786, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_782, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_696, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_538 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,3),(3,3),(4,1)]
    [⟨(0,-2), fromEight Layer8.r8_1945, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_168, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1439, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1345, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_790, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_202, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_787, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_783, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_726, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_697, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_603, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_539 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,4),(2,2),(2,3),(3,1)]
    [⟨(2,6), fromEight Layer8.r8_794, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_700, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_783, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_540 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,0),(2,5),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_349, ⟨1,0,2,10,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_784, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1429, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_795, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_711, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_796, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_541 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,0),(2,2),(2,5),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_797, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_795, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_713, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_542 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,4),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_669, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_160, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_792, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_714, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_543 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,2),(2,5),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_375, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_795, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_798, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1430, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_793, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_715, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_799, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_544 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_379, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_800, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1431, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_801, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_732, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_545 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,3),(2,0),(2,5),(3,2),(3,3)]
    [⟨(-2,8), fromEight Layer8.r8_215, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_800, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1461, ⟨1,-1,8,14,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_733, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_546 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(2,5),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_221, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_802, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_547 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,0),(2,2),(2,5)]
    [⟨(2,2), fromEight Layer8.r8_803, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_718, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_795, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_548 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(2,0),(2,1),(3,3),(4,1)]
    [⟨(0,4), fromEight Layer8.r8_162, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_805, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_792, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_786, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1432, ⟨1,-1,-2,6,false,2⟩⟩] (by decide +kernel)

def r7_549 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(3,0),(3,1),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_807, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_376, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_806, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_793, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1433, ⟨1,-1,-2,8,false,2⟩⟩] (by decide +kernel)

def r7_550 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(2,1),(3,3),(4,1)]
    [⟨(0,-2), fromEight Layer8.r8_2378, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1482, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_805, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1853, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_787, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1434, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_728, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_701, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_551 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,2),(3,0),(3,1),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_799, ⟨0,-1,2,10,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_380, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_806, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1435, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_729, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_552 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,2),(3,3),(4,2),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_810, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_811, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_242, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1436, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_734, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_553 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(2,3),(3,0),(4,3),(5,1)]
    [⟨(0,6), fromEight Layer8.r8_2060, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_804, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_812, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_345, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_795, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1456, ⟨-1,1,14,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_720, ⟨-1,0,10,6,false,2⟩⟩] (by decide +kernel)

def r7_554 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,4),(3,1),(4,4),(5,2)]
    [⟨(8,4), fromEight Layer8.r8_722, ⟨-1,0,10,8,false,2⟩⟩] (by decide +kernel)

def r7_555 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(2,0),(3,3),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_550, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_805, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1457, ⟨1,-1,-2,6,false,2⟩⟩] (by decide +kernel)

def r7_556 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,3),(3,1),(4,4),(5,2)]
    [⟨(2,0), fromEight Layer8.r8_788, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_813, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2248, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1458, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_723, ⟨-1,0,10,8,false,2⟩⟩] (by decide +kernel)

def r7_557 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,1),(2,2),(3,0),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_730, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_815, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_814, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_232, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_812, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_798, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1459, ⟨1,-1,-2,8,false,2⟩⟩] (by decide +kernel)

def r7_558 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(3,0),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_702, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_815, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_238, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_813, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1460, ⟨1,-1,-2,8,false,2⟩⟩] (by decide +kernel)

def r7_559 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(3,0),(3,1),(3,2),(4,0),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_820, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_255, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1468, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_737, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2429, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_560 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,1),(4,1),(4,2),(5,2)]
    [⟨(3,3), fromEight Layer8.r8_1469, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_814, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_216, ⟨-1,0,10,2,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_705, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_109, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_561 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,1),(4,1),(4,3),(5,2)]
    [⟨(3,3), fromEight Layer8.r8_1470, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_815, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_218, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_680, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_562 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,0),(3,1),(3,3),(4,0),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_822, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_823, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_251, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1471, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_739, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_563 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,0),(3,1),(4,0),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_829, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_828, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_811, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_825, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1518, ⟨-1,-1,8,10,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_253, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_817, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_823, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1472, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_741, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2196, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_564 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,0),(3,1),(3,3),(4,0),(4,1)]
    [⟨(2,-2), fromEight Layer8.r8_830, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1931, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_822, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_818, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1474, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1509, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1952, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_745, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2195, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_690, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_565 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,2),(3,1),(3,2),(4,1),(4,2)]
    [⟨(-2,2), fromEight Layer8.r8_109, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_824, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2365, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_257, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_819, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_830, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1475, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1950, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_566 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,1),(3,0),(3,1),(4,0),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_816, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_826, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_831, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_820, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1477, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1951, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_567 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(3,0),(3,1),(4,0),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_831, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_827, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_821, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1478, ⟨1,-1,-4,8,false,2⟩⟩] (by decide +kernel)

def r7_568 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,2),(3,4),(4,3),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_725, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_813, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_832, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_833, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_621, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_569 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,2),(4,1),(4,3),(5,2)]
    [⟨(4,2), fromEight Layer8.r8_802, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_815, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_833, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_834, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_570 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(2,2),(2,4),(4,1)]
    [⟨(0,8), fromEight Layer8.r8_1948, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_837, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_571 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,1),(2,3),(3,3),(4,0)]
    [⟨(0,6), fromEight Layer8.r8_1947, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_837, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_572 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(2,4),(6,0)]
    [⟨(0,8), fromEight Layer8.r8_1601, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_836, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_838, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_573 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,1),(1,3),(2,2),(4,1)]
    [⟨(-2,2), fromEight Layer8.r8_693, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_818, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_839, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_574 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,3),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_839, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_819, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_575 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(3,0),(3,3),(4,0),(4,1)]
    [⟨(2,-2), fromEight Layer8.r8_840, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_822, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_576 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(2,2),(3,4),(4,1)]
    [⟨(-6,4), fromEight Layer8.r8_2710, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1393, ⟨0,1,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_411, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2430, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,12), fromEight Layer8.r8_1443, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1954, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1510, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1479, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_839, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_830, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_380, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1516, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2684, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_840, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_837, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2694, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1520, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1519, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_213, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1521, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(10,-4), fromEight Layer8.r8_935, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_65, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,10), fromEight Layer8.r8_344, ⟨0,-1,10,12,true,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_16, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_577 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(2,4),(3,3),(4,2),(4,3)]
    [⟨(0,4), fromEight Layer8.r8_842, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_841, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_245, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_811, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_747, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_578 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,0),(2,2),(3,3),(4,2),(4,3)]
    [⟨(4,8), fromEight Layer8.r8_842, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_579 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,0),(2,4),(3,3),(4,2),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_842, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_580 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(2,1),(2,4),(3,0),(3,1)]
    [⟨(-2,6), fromEight Layer8.r8_1955, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_678, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_845, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_581 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(3,0),(3,1),(3,2),(4,1),(5,2)]
    [⟨(4,2), fromEight Layer8.r8_803, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_812, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2052, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_582 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(4,0),(4,1),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1716, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_295, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_750, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_583 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(3,2),(4,0),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_847, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_846, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_264, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_817, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_755, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_584 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,1),(3,2),(3,3),(4,0),(4,1)]
    [⟨(2,-2), fromEight Layer8.r8_848, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_849, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_818, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_757, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_585 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,2),(3,2),(3,3),(4,1),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_819, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_848, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_586 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(3,1),(3,2),(4,0),(4,1)]
    [⟨(6,0), fromEight Layer8.r8_821, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_843, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_587 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(3,1),(3,3),(4,0),(4,1)]
    [⟨(2,-2), fromEight Layer8.r8_850, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_851, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_822, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_761, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_588 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(3,2),(3,4),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_850, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_265, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_541, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_589 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(3,3),(4,0),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_853, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_852, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_851, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_268, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_823, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_762, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_590 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(3,1),(3,3),(4,0),(4,1)]
    [⟨(8,4), fromEight Layer8.r8_764, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_591 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(3,1),(4,0),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_854, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_825, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_846, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_851, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_765, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_592 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(3,1),(4,0),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_856, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_269, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_768, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_593 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,1),(4,0),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_859, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_855, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_856, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_858, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_600, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_841, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_854, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_857, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_270, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_828, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_847, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_852, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_770, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_295, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_594 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,4),(3,1),(4,0),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_860, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_857, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_771, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_595 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(3,1),(4,0),(4,1)]
    [⟨(0,8), fromEight Layer8.r8_1063, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_859, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_842, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_860, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_271, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_829, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_853, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_773, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1716, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_596 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(3,3),(4,1),(5,2),(6,1),(6,2)]
    [⟨(8,12), fromEight Layer8.r8_861, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_344, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_597 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(3,2),(3,4),(4,1),(4,2)]
    [⟨(2,8), fromEight Layer8.r8_614, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_272, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_598 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(3,1),(4,2),(4,6)]
    [⟨(2,2), fromEight Layer8.r8_836, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_862, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_844, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_599 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(2,1),(2,4),(3,1),(3,2)]
    [⟨(-2,6), fromEight Layer8.r8_837, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_845, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_600 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,0),(3,2),(3,4),(4,1)]
    [⟨(2,8), fromEight Layer8.r8_612, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_537, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_601 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,2),(2,4),(3,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_779, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_602 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,2),(2,3),(2,4),(3,1)]
    [⟨(4,0), fromEight Layer8.r8_780, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_603 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,0),(2,2),(2,4),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2552, ⟨0,1,8,4,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_612, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_853, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_863, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1074, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_604 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,3),(2,2),(2,3),(2,4)]
    [⟨(0,8), fromEight Layer8.r8_865, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_858, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_442, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_605 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,4),(2,1),(2,2),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_868, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_140, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1413, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_606 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(3,2)]
    [⟨(-6,0), fromEight Layer8.r8_2066, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_988, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_1491, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2564, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2251, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1815, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1136, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1232, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_870, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1879, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_286, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_1653, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2578, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_145, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_869, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_873, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1014, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1646, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1672, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_872, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1007, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1638, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1652, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2575, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_141, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_868, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_871, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_211, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2164, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_353, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1651, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2603, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1414, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_656, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_790, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_441, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1472, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2718, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2652, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1319, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_435, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_13, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1159, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1334, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2141, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1158, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_607 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)]
    [⟨(-4,0), fromEight Layer8.r8_254, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_130, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_249, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_38, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_481, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_480, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_33, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_399, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1632, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_461, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1857, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_577, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_878, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_640, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1012, ⟨-1,-1,8,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1644, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1058, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_914, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_881, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1008, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1639, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1042, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2343, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_573, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_598, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1840, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_354, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1630, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_365, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1738, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1966, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_657, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1454, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_53, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_431, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_225, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_658, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1829, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_417, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_608 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2)]
    [⟨(-6,0), fromEight Layer8.r8_340, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_66, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_1132, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_339, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_251, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1149, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1423, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_659, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_869, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_805, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_401, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_1657, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2577, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_144, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_879, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_882, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1013, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1645, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1656, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1079, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_881, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1009, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1640, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1655, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2576, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_142, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_880, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_355, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1631, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1654, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_621, ⟨1,-1,6,12,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2687, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1421, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_658, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_868, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_794, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_433, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1810, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1330, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_430, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_11, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1156, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1331, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2138, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1155, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_609 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,3),(2,1),(2,2)]
    [⟨(-2,2), fromEight Layer8.r8_514, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_41, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_574, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_615, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1010, ⟨-1,-1,8,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1641, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_878, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1010, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1641, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_574, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_615, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_514, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_41, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r7_610 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,4),(2,1),(2,2)]
    [⟨(0,0), fromEight Layer8.r8_143, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_879, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_143, ⟨0,-1,8,4,true,2⟩⟩] (by decide +kernel)

def r7_611 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(1,4),(2,1),(2,2)]
    [⟨(2,4), fromEight Layer8.r8_882, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_612 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(1,5),(2,1),(2,2)]
    [⟨(2,4), fromEight Layer8.r8_883, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_613 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,3)]
    [⟨(-6,0), fromEight Layer8.r8_1172, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_1090, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_1145, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_498, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_386, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_8, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1153, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_638, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_873, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_731, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_428, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_1659, ⟨1,-1,6,10,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2288, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_148, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_882, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_889, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_207, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2179, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1019, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1650, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1660, ⟨1,-1,6,10,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_888, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1018, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1649, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2580, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_147, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_880, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_189, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2185, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1633, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1658, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1424, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_661, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_871, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_703, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_446, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2665, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1319, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1836, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_434, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_12, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1163, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1320, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2139, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1157, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_614 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(1,4),(2,1),(2,3)]
    [⟨(-4,2), fromEight Layer8.r8_507, ⟨0,1,8,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_889, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_507, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_615 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2008, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2429, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2423, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,-8), fromEight Layer8.r8_1406, ⟨0,1,8,0,true,2⟩⟩,
     ⟨(0,-6), fromEight Layer8.r8_1806, ⟨0,1,6,0,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_277, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_208, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1513, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2306, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1029, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_619, ⟨-1,-1,8,8,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2190, ⟨0,1,6,0,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1851, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_897, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_896, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_895, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_782, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1028, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(3,-3), fromEight Layer8.r8_1700, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1699, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1698, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1697, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_894, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_893, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_749, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_1693, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1681, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1669, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_2438, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2331, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_868, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_663, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1318, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(7,-1), fromEight Layer8.r8_1062, ⟨1,-1,0,8,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1038, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_362, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(8,-8), fromEight Layer8.r8_1989, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1196, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_192, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_149, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1415, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2657, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1723, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2581, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2686, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2599, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_616 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,4),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_894, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_617 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(2,3),(3,1),(3,2),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_1517, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_902, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_901, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_786, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1701, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_900, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_893, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1682, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_869, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1039, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1231, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_150, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1418, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_618 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(-4,0), fromEight Layer8.r8_1408, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1991, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2193, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_2015, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1493, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1816, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_294, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_210, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_209, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1198, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2459, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_2072, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2253, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_906, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_905, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_903, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_198, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1076, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1703, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1702, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1073, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_900, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_894, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1617, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1694, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1683, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2565, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_870, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_177, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2591, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_460, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1057, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1040, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(7,7), fromEight Layer8.r8_363, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2067, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2458, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1233, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_190, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_151, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1265, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_2463, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_2088, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2021, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2594, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2582, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2090, ⟨-1,0,12,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1635, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2098, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_619 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,2),(3,0),(3,1),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2009, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2448, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2424, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,-8), fromEight Layer8.r8_1488, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-6), fromEight Layer8.r8_1814, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_292, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_206, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_186, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1466, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2308, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1038, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2202, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_908, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_907, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_696, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1037, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(3,-3), fromEight Layer8.r8_1707, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1706, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1705, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1704, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_903, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_901, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_895, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_892, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_751, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_1695, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1684, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1670, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_2204, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_871, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_665, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1321, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(7,-1), fromEight Layer8.r8_1063, ⟨1,-1,0,8,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1041, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_364, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(8,-8), fromEight Layer8.r8_1489, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_314, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_193, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_153, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1419, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2635, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1669, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2583, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2671, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2327, ⟨0,-1,4,12,true,2⟩⟩] (by decide +kernel)

def r7_620 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,3),(3,1),(3,2),(4,1)]
    [⟨(0,4), fromEight Layer8.r8_203, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1508, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_908, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_906, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_902, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_897, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_873, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_606, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1226, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_154, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_648, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2285, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_621 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(4,1),(4,3),(5,1),(5,2),(6,1)]
    [⟨(6,4), fromEight Layer8.r8_909, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_899, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_874, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1261, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_622 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(4,0),(4,2),(5,0),(5,1),(6,0)]
    [⟨(4,0), fromEight Layer8.r8_910, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_875, ⟨0,-1,2,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1262, ⟨0,-1,4,12,true,2⟩⟩] (by decide +kernel)

def r7_623 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(2,2),(3,1),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_915, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_914, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_912, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_792, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1708, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_911, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_893, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1696, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1685, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_879, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_666, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1504, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_191, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_155, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_624 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,3),(3,2),(3,3),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_918, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_917, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_916, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_911, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_894, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1686, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_869, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1501, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_156, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_625 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_921, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_920, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_916, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_912, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_895, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1687, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_880, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_668, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1332, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_158, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1426, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_626 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_923, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_921, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_918, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_915, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_897, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1688, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_882, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_159, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_627 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(3,1),(3,2),(4,1),(4,2),(5,1)]
    [⟨(2,6), fromEight Layer8.r8_814, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_922, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_898, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1689, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_704, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_883, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_108, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_628 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,0),(2,2),(3,1),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_161, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_914, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_714, ⟨-1,0,8,2,true,2⟩⟩] (by decide +kernel)

def r7_629 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,1),(3,0),(3,2),(5,2)]
    [⟨(2,0), fromEight Layer8.r8_671, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_919, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_924, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_630 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(3,2),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_926, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_925, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_911, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_900, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_868, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1500, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_631 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,1),(3,1),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_928, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_927, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_925, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_912, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_901, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1690, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_882, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_632 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,1),(4,1),(4,2),(5,1)]
    [⟨(6,4), fromEight Layer8.r8_913, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_883, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_633 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_923, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_927, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_914, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_881, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_634 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,0),(2,1),(3,1),(3,2),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_923, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_928, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_926, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_915, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_902, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_880, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_635 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_453, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_205, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1199, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_930, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_929, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_925, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_916, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_903, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_873, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_637, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_163, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1236, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_636 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,3),(4,0),(4,2),(5,2),(5,3),(6,2)]
    [⟨(8,8), fromEight Layer8.r8_904, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_874, ⟨0,-1,6,12,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1263, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_637 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(2,6), fromEight Layer8.r8_929, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_917, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_905, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_872, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_638 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_456, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_930, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_926, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_918, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_906, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_871, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1502, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_639 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,1),(2,0),(3,0),(3,1),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_888, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_929, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_927, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_920, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_907, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_888, ⟨0,-1,2,8,false,2⟩⟩] (by decide +kernel)

def r7_640 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(3,1),(3,2),(4,1)]
    [⟨(-2,4), fromEight Layer8.r8_2450, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_454, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1484, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_888, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_930, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_928, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_921, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_908, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_474, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_889, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_555, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_572, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_164, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_593, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_641 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,1),(2,2),(3,0),(3,1),(4,3)]
    [⟨(2,2), fromEight Layer8.r8_933, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_866, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_932, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_642 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(1,4),(2,2),(2,4),(3,3),(5,0)]
    [⟨(4,6), fromEight Layer8.r8_934, ⟨-1,0,10,8,false,2⟩⟩] (by decide +kernel)

def r7_643 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(3,2)]
    [⟨(-6,0), fromEight Layer8.r8_1990, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_904, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_1407, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2191, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1138, ⟨1,0,4,10,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1197, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2333, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_903, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1853, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_290, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2588, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_172, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_936, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_939, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1714, ⟨-1,1,2,-2,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1718, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1621, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1080, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_868, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_938, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1045, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1710, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1717, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2585, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_165, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_937, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2226, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_367, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1709, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1716, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_620, ⟨-1,1,2,-2,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2597, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2688, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1437, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_672, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_783, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_585, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1821, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1518, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2717, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1323, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_581, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1179, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1338, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2214, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1178, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_644 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,4),(3,3)]
    [⟨(0,8), fromEight Layer8.r8_1438, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_937, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_942, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_645 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(4,2)]
    [⟨(-2,2), fromEight Layer8.r8_2586, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2587, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_341, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1440, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_166, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1234, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_673, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_869, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1711, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_936, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_903, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1719, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_787, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_943, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_945, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_946, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2263, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1133, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_535, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_315, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_646 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-4,0), fromEight Layer8.r8_755, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_126, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_741, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1003, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1594, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_321, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1529, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_202, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1367, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1977, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_947, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1529, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_741, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_182, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_903, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_949, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1142, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1238, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_947, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_321, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_126, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_167, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_870, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_903, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_202, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1415, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1984, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1594, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_755, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_167, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_182, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1637, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1984, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1238, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1977, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1003, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1415, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1142, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1367, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_647 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-4,0), fromEight Layer8.r8_735, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_124, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_948, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1526, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_312, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1534, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1865, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_740, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1527, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_947, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_954, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1562, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_825, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_943, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_908, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_187, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_320, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_598, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_155, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_174, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_871, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_937, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_697, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1603, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_587, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_149, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_169, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_674, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1027, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1986, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1441, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_662, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1540, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1743, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2336, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_663, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r7_648 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,1),(2,2),(2,4),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_592, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1442, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_908, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_938, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_170, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_872, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_930, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_945, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_318, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_949, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1201, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_649 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-4,0), fromEight Layer8.r8_754, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_127, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1000, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1592, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_322, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1536, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_961, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1880, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_188, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1361, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1974, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_947, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1557, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_817, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2355, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_946, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_930, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_204, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1139, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1229, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_954, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_574, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_143, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_173, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_873, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_939, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_726, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1981, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_489, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_132, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_171, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_675, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1051, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1611, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_640, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_503, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_28, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_846, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_191, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_137, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_650 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_948, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_961, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_402, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_955, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_960, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_550, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_874, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_941, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2304, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2303, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_399, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_651 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_964, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_950, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_960, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_963, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_957, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_875, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_400, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_652 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_950, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_965, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_405, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_958, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_964, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_876, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_401, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_653 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(3,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_951, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_966, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_959, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_877, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1149, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_654 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)]
    [⟨(0,2), fromEight Layer8.r8_967, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_947, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1242, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r7_655 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)]
    [⟨(0,0), fromEight Layer8.r8_967, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1578, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_954, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_615, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_942, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_520, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1578, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_615, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_520, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_656 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,2),(3,0),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_955, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_657 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(1,4),(2,1),(2,2)]
    [⟨(-2,0), fromEight Layer8.r8_1480, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_936, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_968, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_879, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_968, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1480, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_936, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_658 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(2,3)]
    [⟨(-4,6), fromEight Layer8.r8_260, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_545, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_946, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_728, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_533, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2278, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_968, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_969, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1721, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_880, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_921, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1712, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1720, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2583, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1481, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_676, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_937, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_700, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_586, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1323, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_580, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2212, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_659 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,3),(1,4),(2,1),(2,2)]
    [⟨(-2,4), fromEight Layer8.r8_945, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_928, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_881, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_921, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_938, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_660 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(1,4),(2,1),(2,2)]
    [⟨(-6,4), fromEight Layer8.r8_80, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_335, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_268, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1483, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_677, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_943, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_701, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_536, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2573, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_968, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1715, ⟨-1,1,2,-2,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1722, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_882, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_928, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1713, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2280, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_969, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_631, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_939, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_563, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_502, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_484, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_661 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(1,5),(2,1),(2,2)]
    [⟨(-2,2), fromEight Layer8.r8_678, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_944, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2622, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_883, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_970, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2059, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_940, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_815, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_662 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,2),(2,6),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_885, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_663 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,4),(2,1),(2,2),(2,3)]
    [⟨(2,4), fromEight Layer8.r8_969, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_942, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_516, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_516, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_664 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,5),(2,1),(2,2),(2,3)]
    [⟨(2,4), fromEight Layer8.r8_970, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_665 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_972, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_971, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_886, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_952, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2305, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_219, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_666 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,1),(3,0),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_972, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_956, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_971, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_887, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2306, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_667 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]
    [⟨(-4,0), fromEight Layer8.r8_131, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_144, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_26, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_488, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_577, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1569, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_679, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_175, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_131, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_488, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_954, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1569, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_679, ⟨-1,-1,6,4,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_969, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_889, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_175, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_144, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_577, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_577, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_144, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_175, ⟨-1,-1,4,6,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_889, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_969, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_679, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1569, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_954, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_488, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_131, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_175, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_679, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1569, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_577, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_488, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_26, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_144, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_131, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_668 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_960, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_973, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_891, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_958, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_669 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,1),(1,3),(2,2),(3,0)]
    [⟨(-2,2), fromEight Layer8.r8_220, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2308, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_971, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_976, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_975, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_670 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,1),(1,3),(3,0),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_556, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2307, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_972, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_974, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_975, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_671 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,3),(2,0),(2,2),(3,0)]
    [⟨(2,2), fromEight Layer8.r8_976, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_672 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,2),(3,0),(3,1),(3,2),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_982, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_932, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_981, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_978, ⟨1,1,6,-6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_980, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_385, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_673 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,0),(3,1),(3,2),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_1514, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_983, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_981, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2449, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_388, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_674 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(3,0),(3,1),(3,2),(4,3)]
    [⟨(2,0), fromEight Layer8.r8_979, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_982, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_983, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_389, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_675 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,5),(2,2),(2,4),(3,4),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_984, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2064, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1180, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_676 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(2,3),(3,0),(3,1),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_1452, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2451, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_983, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_395, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_677 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,3),(3,0),(4,1),(4,3),(4,5)]
    [⟨(0,10), fromEight Layer8.r8_1185, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_984, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_2014, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_678 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(2,2),(2,3),(3,2),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_986, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_781, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_905, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_936, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_893, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_684, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1448, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_679 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,1),(2,2),(3,1),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2324, ⟨0,1,4,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2580, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2626, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2668, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(0,-8), fromEight Layer8.r8_1401, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_283, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_178, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1449, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1681, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_374, ⟨-1,1,8,0,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2132, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1826, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_937, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_895, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_686, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1324, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1730, ⟨1,-1,0,8,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1727, ⟨-1,1,8,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1725, ⟨-1,-1,8,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_870, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_986, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1400, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_1730, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1727, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1725, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_2132, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1826, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_937, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_895, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1324, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_374, ⟨1,-1,0,8,false,2⟩⟩,
     ⟨(8,-8), fromEight Layer8.r8_1401, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_283, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_178, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1449, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1681, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2580, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2626, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2668, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2324, ⟨0,-1,4,12,true,2⟩⟩] (by decide +kernel)

def r7_680 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(2,0),(2,1),(2,2),(3,1),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_1503, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_926, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_895, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_900, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_938, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_896, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1450, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_681 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(2,3),(3,2),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_1505, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_926, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_937, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_906, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2332, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_939, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_897, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_687, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_617, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1194, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_644, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_682 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(3,1),(3,2),(3,3),(4,2),(5,1)]
    [⟨(2,6), fromEight Layer8.r8_812, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_990, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_940, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_898, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2053, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_683 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(4,1),(4,2),(4,3),(5,2),(6,1)]
    [⟨(6,4), fromEight Layer8.r8_991, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_941, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_899, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1269, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_684 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(4,0),(4,1),(4,2),(5,1),(6,0)]
    [⟨(4,0), fromEight Layer8.r8_996, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_992, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1270, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_685 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(2,4),(4,2)]
    [⟨(-4,0), fromEight Layer8.r8_2075, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1618, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_2086, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_2460, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2592, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1081, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2596, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2461, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_2022, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1993, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1203, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_179, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_197, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1235, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_2068, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1047, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1072, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_465, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2452, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_183, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_900, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_903, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_194, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2567, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1728, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1731, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1070, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1077, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_905, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1733, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1734, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1071, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_201, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_949, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_997, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_906, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_195, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2265, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1075, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(7,7), fromEight Layer8.r8_466, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1992, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1200, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_327, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1496, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2016, ⟨0,-1,2,10,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2457, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2257, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1818, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2064, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1495, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_686 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(3,1),(4,2)]
    [⟨(-4,0), fromEight Layer8.r8_2317, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2611, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_2625, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2570, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_998, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2259, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1817, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_362, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1464, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_180, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_316, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_1490, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1048, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1074, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_468, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_361, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_692, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_901, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_943, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2206, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1729, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1732, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_706, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_986, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_949, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1729, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1732, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_361, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_692, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_901, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_943, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2206, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1048, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1074, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(7,7), fromEight Layer8.r8_468, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_362, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1464, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_180, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_316, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1490, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2611, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2625, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2570, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_998, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2259, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1817, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2317, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_687 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(3,1),(5,2)]
    [⟨(0,0), fromEight Layer8.r8_2054, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_693, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_944, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_987, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_998, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_813, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_688 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(3,2),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1465, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_945, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_997, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_901, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_918, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_689 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_546, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1228, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_902, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_946, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_906, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_943, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_918, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1507, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_690 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(-2,2), fromEight Layer8.r8_549, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1004, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1000, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1003, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_530, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_948, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1001, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_904, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_988, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_999, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_420, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_691 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-4,0), fromEight Layer8.r8_765, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_765, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1005, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1596, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_328, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1596, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1005, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_184, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_184, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1362, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1975, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1975, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1362, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_200, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_906, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_906, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_200, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1140, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1230, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_947, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_947, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1230, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1140, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_200, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_906, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_906, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_200, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1362, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1975, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1975, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1362, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_184, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_184, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1005, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1596, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_328, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1596, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1005, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_765, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_765, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_692 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1005, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_528, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_948, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1000, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_423, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_693 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1010, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1008, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_533, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_950, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1001, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_424, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_694 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_1011, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1009, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_951, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1002, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1152, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2073, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_695 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1012, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_531, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_950, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1004, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1010, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_428, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_696 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1013, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_951, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1153, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_697 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1022, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_999, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1021, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1024, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1020, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_952, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1023, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_989, ⟨1,1,6,-6,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_694, ⟨1,1,6,-6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_417, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_225, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_980, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_698 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,0),(3,1),(3,2),(3,3)]
    [⟨(2,4), fromEight Layer8.r8_1025, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1023, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_418, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_699 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1000, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1027, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_540, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_955, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1026, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_547, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_909, ⟨1,1,6,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_991, ⟨1,1,6,-4,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1021, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_431, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_226, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_700 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1031, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1001, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1026, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1030, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_957, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_992, ⟨1,1,6,-6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1023, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_432, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_227, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_981, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_701 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1004, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1032, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_958, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1031, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_993, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_433, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_702 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(3,1),(3,2),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1033, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_959, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_995, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1156, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_703 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1035, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_960, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1026, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_436, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_704 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1005, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_961, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1027, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1035, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_437, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_705 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1006, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_538, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1036, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_444, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_706 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(3,1),(4,0),(4,1),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1040, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1039, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1007, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1041, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2011, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_962, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1029, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1038, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1158, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2072, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_707 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(-2,0), fromEight Layer8.r8_259, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_642, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_469, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1036, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1042, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1044, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1100, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1008, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1035, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1043, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_599, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_545, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_963, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1030, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_366, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2447, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_910, ⟨1,1,6,-6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_996, ⟨1,1,6,-6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1025, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1037, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_439, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_228, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_983, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2588, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2260, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_708 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1010, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1042, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_544, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_964, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1031, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_441, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1514, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_709 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1012, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_543, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_965, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1032, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1042, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_446, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_710 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1013, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1033, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1039, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1163, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_711 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,-4), fromEight Layer8.r8_2117, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1014, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1034, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1040, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1164, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_712 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(3,1),(3,4),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1015, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1162, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_713 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(2,4),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1018, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1041, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1166, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_714 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,2),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_1008, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_603, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_715 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,2),(3,1),(4,4)]
    [⟨(2,2), fromEight Layer8.r8_1009, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2077, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1045, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_716 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(1,3),(2,1),(2,3),(3,3)]
    [⟨(0,2), fromEight Layer8.r8_1046, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_229, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1021, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_717 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,2),(2,4),(3,1),(3,4),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_1048, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2076, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1039, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1047, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_718 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,1),(2,2),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_968, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_912, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_986, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_968, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_912, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_719 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_544, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_946, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_916, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_870, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_946, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_916, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_544, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_720 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_902, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_916, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_900, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_945, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_917, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_721 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,2),(3,1),(3,2),(4,2),(5,1)]
    [⟨(2,6), fromEight Layer8.r8_798, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1049, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_990, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_729, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_970, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_922, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_722 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(2,3),(3,0),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_630, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_925, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_939, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_949, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_925, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_939, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_630, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_723 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(2,3),(3,1),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_1506, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_938, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_997, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_925, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_897, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_724 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(3,0),(3,2),(5,1)]
    [⟨(2,4), fromEight Layer8.r8_970, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_725 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,2),(3,1),(3,2)]
    [⟨(-4,4), fromEight Layer8.r8_117, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1050, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_470, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1487, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_726 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1051, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_955, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1000, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_727 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1053, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1051, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_961, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1052, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1003, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_728 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1053, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_960, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1004, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_729 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,1),(4,0),(4,1),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1057, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1007, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_730 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1058, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1059, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_536, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_965, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1052, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1008, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_452, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_731 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,1),(3,3),(4,0),(4,1)]
    [⟨(8,4), fromEight Layer8.r8_1009, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_732 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,3),(3,0),(3,1)]
    [⟨(0,-2), fromEight Layer8.r8_1487, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1058, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_535, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_964, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1010, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_453, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_733 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(2,1),(2,3),(3,0),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1059, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_734 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(3,1),(3,3),(4,0),(4,1)]
    [⟨(-2,2), fromEight Layer8.r8_1060, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_594, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1054, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_966, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1011, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_735 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(3,0),(4,1),(4,3),(5,0),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_1060, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_736 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(2,1),(3,0),(3,1)]
    [⟨(-2,0), fromEight Layer8.r8_1061, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_600, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1050, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1056, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1044, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2584, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1055, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_534, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_963, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1053, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1058, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1012, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_472, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_454, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_479, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_737 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,0),(2,2),(3,1),(4,0),(4,1)]
    [⟨(0,4), fromEight Layer8.r8_1063, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1062, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2083, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1173, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_962, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1014, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1057, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_738 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,3),(2,5),(3,0),(3,3),(3,4),(3,6)]
    [⟨(2,8), fromEight Layer8.r8_1020, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1064, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_739 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_1065, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_971, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1021, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_740 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(3,3), fromEight Layer8.r8_1064, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_972, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1022, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_741 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1068, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1052, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1066, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1030, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_742 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1068, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1031, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_743 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_1053, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1067, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1068, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1032, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_744 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,0),(2,2),(3,1),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2085, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1074, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1072, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_745 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,3),(2,2),(4,0),(4,2),(4,4)]
    [⟨(0,8), fromEight Layer8.r8_1075, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1048, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2013, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_746 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(3,0),(3,1),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_715, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1079, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1080, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_747 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,1),(3,0),(3,2),(3,3),(5,2)]
    [⟨(2,0), fromEight Layer8.r8_719, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_723, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1081, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_998, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_748 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,3),(4,0),(4,1),(4,2),(5,1),(5,3)]
    [⟨(6,2), fromEight Layer8.r8_1092, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_941, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_749 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,0),(3,1),(4,0),(4,1),(5,1),(5,3)]
    [⟨(6,6), fromEight Layer8.r8_1097, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1096, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1091, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1301, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_750 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,1),(5,1),(5,3)]
    [⟨(6,0), fromEight Layer8.r8_1097, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1092, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_751 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(0,5),(1,0),(1,4),(2,5),(3,4)]
    [⟨(-2,8), fromEight Layer8.r8_1090, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_21, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1098, ⟨-1,0,6,10,false,2⟩⟩] (by decide +kernel)

def r7_752 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,5),(3,0)]
    [⟨(-2,0), fromEight Layer8.r8_2510, ⟨0,1,10,2,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1100, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1091, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_953, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1099, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_753 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,2),(3,3),(4,0),(4,2),(5,1),(5,3)]
    [⟨(6,2), fromEight Layer8.r8_1101, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_754 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,3),(2,0),(3,2),(5,1)]
    [⟨(0,2), fromEight Layer8.r8_23, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1105, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1457, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_755 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(3,0),(3,1),(3,2),(4,1),(5,2),(5,4)]
    [⟨(4,2), fromEight Layer8.r8_1110, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1109, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2475, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_756 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,0),(3,1),(3,3),(4,0),(5,1),(5,3)]
    [⟨(6,-2), fromEight Layer8.r8_1109, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1097, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1099, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_757 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,5),(1,0),(1,3),(2,3),(2,5),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_1101, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_758 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,3),(1,5),(2,0),(3,3),(3,5),(4,4)]
    [⟨(4,8), fromEight Layer8.r8_1103, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_759 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,5),(1,0),(2,3),(2,5),(3,4),(4,2)]
    [⟨(2,8), fromEight Layer8.r8_1104, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_760 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,5),(1,0),(2,2),(2,3),(2,5),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_1105, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1434, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_761 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(0,5),(1,0),(2,3),(2,5),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_1106, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_762 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,5),(1,0),(2,3),(2,5),(3,1),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_1107, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_763 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(1,5),(2,0),(3,3),(3,5),(4,4)]
    [⟨(4,8), fromEight Layer8.r8_1108, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_764 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,0),(3,1),(4,1),(4,2),(5,1),(5,3)]
    [⟨(6,6), fromEight Layer8.r8_1111, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1091, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_765 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(3,3),(4,0),(4,1),(5,0),(5,2)]
    [⟨(6,4), fromEight Layer8.r8_1112, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1093, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_766 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(3,5),(4,2),(4,3),(5,2),(5,4)]
    [] (by decide +kernel)

def r7_767 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(3,3),(4,0),(4,1),(5,0),(5,2)]
    [] (by decide +kernel)

def r7_768 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(3,0),(3,1),(3,3),(5,1),(5,3)]
    [⟨(8,4), fromEight Layer8.r8_1116, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_769 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(3,1),(3,2),(5,1)]
    [⟨(2,2), fromEight Layer8.r8_1120, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1124, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_770 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,3),(3,0),(3,1),(3,2),(4,1),(4,3)]
    [⟨(4,2), fromEight Layer8.r8_1130, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_121, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_940, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_771 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(3,0),(3,1),(4,1),(4,3)]
    [⟨(2,0), fromEight Layer8.r8_458, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1130, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_772 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,4),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_1129, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_944, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_122, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1131, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_571, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_773 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(2,0),(2,1),(3,0),(3,2),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_1407, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1133, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1132, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_774 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(2,0),(2,1),(2,3),(3,0),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_1408, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1133, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1134, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_775 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,4),(3,3),(3,5),(4,3),(4,4),(5,3)]
    [⟨(8,4), fromEight Layer8.r8_1135, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1648, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_776 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(3,0),(3,1),(3,2),(4,0),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_1139, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1140, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1129, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_124, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_777 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(-2,-6), fromEight Layer8.r8_1648, ⟨-1,0,8,6,true,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_2646, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2474, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2420, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_1016, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1647, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_864, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_865, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1015, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2033, ⟨1,-1,2,12,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2034, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2479, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2519, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_464, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1144, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_467, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1948, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1882, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(3,-3), fromEight Layer8.r8_2692, ⟨-1,1,8,0,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_2024, ⟨-1,1,12,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2025, ⟨-1,1,12,2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2026, ⟨-1,1,12,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2027, ⟨-1,1,12,2,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2394, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2051, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1446, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1141, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1142, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_767, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_2020, ⟨-1,1,12,2,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2021, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2022, ⟨-1,1,12,2,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2023, ⟨-1,1,12,2,false,2⟩⟩,
     ⟨(6,-8), fromEight Layer8.r8_1086, ⟨0,1,8,0,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_368, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1130, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1140, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1131, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_343, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_17, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(7,-1), fromEight Layer8.r8_1863, ⟨1,-1,2,12,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2015, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2016, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2383, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_843, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_126, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_845, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2367, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_2292, ⟨-1,-1,12,8,true,2⟩⟩,
     ⟨(10,-4), fromEight Layer8.r8_2615, ⟨-1,0,10,4,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2629, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_970, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2614, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2726, ⟨-1,0,12,0,true,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1736, ⟨-1,0,12,4,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2724, ⟨-1,0,12,4,false,2⟩⟩] (by decide +kernel)

def r7_778 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1142, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1139, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_127, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_779 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1144, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_780 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(3,0),(4,0),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_1144, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_781 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(2,1),(2,3),(3,0),(3,1),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_1169, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1493, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1158, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1167, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1168, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_782 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(2,1),(2,3),(3,0),(3,1),(4,1),(4,5)]
    [⟨(0,2), fromEight Layer8.r8_1168, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1164, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_783 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,4),(3,1),(3,3),(4,3),(4,4),(5,3)]
    [⟨(6,10), fromEight Layer8.r8_1138, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1152, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_784 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(1,5),(3,3),(3,5),(4,0)]
    [⟨(4,8), fromEight Layer8.r8_1171, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_785 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(2,1),(3,0),(3,2),(3,4),(4,1),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_1149, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1138, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_786 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(2,1),(2,3),(3,0),(4,1),(4,2)]
    [⟨(4,-2), fromEight Layer8.r8_1494, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1173, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1174, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_787 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(3,1),(3,2),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_1154, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1176, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_829, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_788 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(5,4)]
    [⟨(2,2), fromEight Layer8.r8_1155, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1178, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_789 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(4,1),(5,4)]
    [⟨(2,2), fromEight Layer8.r8_1156, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1179, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_790 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(1,1),(2,1),(2,3),(3,0),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_1495, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1180, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_791 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,2),(4,0),(4,2),(4,4),(5,3)]
    [⟨(0,8), fromEight Layer8.r8_1182, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1181, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1178, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1496, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_792 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(2,1),(2,3),(3,0),(4,1),(4,4)]
    [⟨(4,-2), fromEight Layer8.r8_1498, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1183, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_793 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,5),(3,1),(3,3),(4,0),(5,1)]
    [⟨(6,-2), fromEight Layer8.r8_1497, ⟨-1,0,10,10,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_2411, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_794 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,5),(2,2),(2,3),(4,0),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1186, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1181, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1187, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_795 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(2,0),(2,1),(2,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1190, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_734, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1191, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2607, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_274, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1710, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_796 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,1),(2,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1194, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1193, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_279, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_797 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,0),(2,1),(2,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1196, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_810, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2035, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1195, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_280, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1193, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_798 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,1),(2,2),(2,3),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_1195, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_282, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2197, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_799 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(4,2)]
    [⟨(-4,0), fromEight Layer8.r8_2601, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1190, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_811, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1196, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1197, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1198, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_283, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1194, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2192, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1712, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_800 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(2,1),(2,2),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1191, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1197, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1199, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_285, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_801 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,1),(2,2),(2,4),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1198, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1199, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_286, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1713, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_455, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_802 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,4),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1198, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_803 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,0),(2,2),(2,4),(3,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1200, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1194, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_290, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1715, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_804 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,2),(2,4),(3,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1197, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1192, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_805 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(2,2),(2,4),(3,2),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_1202, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1201, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1199, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_806 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,4),(3,1),(4,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_1200, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_807 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,4),(3,3),(4,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_1203, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_808 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,0),(2,2),(2,3),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1717, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_297, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1204, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_809 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(2,4),(3,3),(4,0),(4,4)]
    [⟨(0,8), fromEight Layer8.r8_1718, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2512, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_298, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2407, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1205, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_810 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(-4,0), fromEight Layer8.r8_2507, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1685, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_2531, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1424, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_389, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_1152, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2666, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1639, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1547, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_707, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2005, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1542, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1206, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1207, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1843, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2155, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_750, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1204, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1205, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2553, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_647, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_873, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_874, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_747, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1190, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1324, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1943, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2005, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2353, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_937, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_285, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2664, ⟨0,-1,2,10,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2575, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_990, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2255, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_991, ⟨-1,0,12,6,false,2⟩⟩] (by decide +kernel)

def r7_811 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1676, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1206, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1212, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_633, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_925, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1191, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_300, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1769, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_938, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_812 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1641, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_452, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1438, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1207, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1212, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1862, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_308, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_930, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_76, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_301, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_629, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_939, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_813 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,0),(2,3),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1205, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2505, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_814 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,0),(2,1),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1636, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1541, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2007, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1539, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1213, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1206, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_815 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,1),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1502, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_395, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1641, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1505, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1543, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1213, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1849, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2186, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1207, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_517, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_81, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_609, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_942, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2242, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_816 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(1,2),(2,1),(2,3),(3,2)]
    [⟨(-6,4), fromEight Layer8.r8_941, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1177, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2222, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_940, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_561, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1871, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_939, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_291, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2369, ⟨1,-1,6,10,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_486, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_68, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1207, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_634, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1854, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2194, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_860, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1215, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1202, ⟨-1,1,2,-2,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_306, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_908, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_909, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_752, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1214, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1192, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1481, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1545, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1206, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2352, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2446, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_709, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_777, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2511, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1644, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1546, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1575, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1750, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1696, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2631, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1995, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2358, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_983, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_2422, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2660, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2543, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_817 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(2,4),(3,3),(4,0),(4,2),(4,3)]
    [⟨(2,6), fromEight Layer8.r8_310, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1222, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1221, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1220, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_750, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_818 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,3),(3,1),(4,4)]
    [⟨(2,2), fromEight Layer8.r8_311, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1193, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2284, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1226, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1225, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1227, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1228, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_819 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,0),(2,1),(2,2),(3,0),(3,2)]
    [⟨(2,-4), fromEight Layer8.r8_851, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1614, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1229, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1230, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1595, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_761, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1226, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1228, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_647, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_308, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1194, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_968, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_820 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,1),(2,2),(3,0),(3,2)]
    [⟨(2,-2), fromEight Layer8.r8_1610, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1229, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1229, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1610, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1227, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1227, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_633, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_633, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_313, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_821 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,3),(3,2),(4,4)]
    [⟨(2,4), fromEight Layer8.r8_1195, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1231, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1225, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2276, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_822 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,3),(2,4),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1720, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1204, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_2607, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_314, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1196, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1220, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2554, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1226, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1231, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1232, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1233, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2252, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_823 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,3),(4,2),(4,4)]
    [⟨(2,2), fromEight Layer8.r8_315, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1233, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1228, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_824 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(2,4),(3,3),(4,0),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_1721, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2264, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1228, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_316, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1944, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1235, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1234, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1231, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1205, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_723, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2398, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_825 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(2,4),(3,1),(3,3),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_2283, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1227, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_317, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1236, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1234, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_826 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(2,4),(3,3),(4,0)]
    [⟨(0,0), fromEight Layer8.r8_646, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1722, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2287, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1226, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_318, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1236, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1235, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_827 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,2)]
    [⟨(-2,-4), fromEight Layer8.r8_1679, ⟨0,1,4,2,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2530, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1426, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1369, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1002, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1678, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1561, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1616, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1001, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_717, ⟨1,1,0,2,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_776, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_857, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1994, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1964, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1238, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1593, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_753, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1221, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1232, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1234, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1237, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2542, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2413, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1206, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1229, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_301, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_121, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_20, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_841, ⟨1,-1,2,10,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1197, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1201, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_981, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1609, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_320, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1945, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1748, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2350, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_921, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1860, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_406, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2445, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_922, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2196, ⟨-1,0,10,4,false,2⟩⟩] (by decide +kernel)

def r7_828 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(2,1),(3,0),(3,2)]
    [⟨(-2,-4), fromEight Layer8.r8_1645, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2516, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1419, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1144, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1373, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1009, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1644, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1577, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1584, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1008, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_722, ⟨1,1,0,2,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_779, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1437, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1968, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1238, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1597, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_762, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1222, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1233, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1235, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_1101, ⟨-1,0,6,6,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1207, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1230, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_307, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_22, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_842, ⟨1,-1,2,10,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1198, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1200, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_485, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_67, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_45, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_261, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1946, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_562, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_969, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_532, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2227, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_970, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2219, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_829 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(4,0),(4,4),(5,0),(5,1),(6,0),(6,2)]
    [⟨(8,4), fromEight Layer8.r8_1240, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_1210, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_830 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(2,0),(2,1),(3,0),(3,2)]
    [⟨(0,-2), fromEight Layer8.r8_1636, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1572, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1052, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1413, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1238, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1613, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1236, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1212, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1229, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_634, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1199, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_322, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_928, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_831 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,1),(2,0),(2,4),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1222, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_832 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(2,2),(3,0),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_1242, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1230, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_833 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,1),(2,4),(3,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1233, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_834 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,3),(2,4),(4,2)]
    [⟨(-4,0), fromEight Layer8.r8_2078, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1243, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1235, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2273, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_835 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(2,0),(3,0),(3,2)]
    [⟨(-2,0), fromEight Layer8.r8_1503, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1379, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1676, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1556, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1571, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_763, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1500, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1965, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1606, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_778, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1243, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1213, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1238, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1242, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_836 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(2,4),(3,1),(4,0),(4,2),(4,3)]
    [⟨(4,0), fromEight Layer8.r8_1249, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1221, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_777, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_837 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,4),(3,1),(4,0),(4,3)]
    [⟨(0,0), fromEight Layer8.r8_2369, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1237, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1249, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_838 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(0,5),(0,6),(1,5),(2,6),(4,4)]
    [⟨(-2,10), fromEight Layer8.r8_1251, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1252, ⟨-1,0,8,12,false,2⟩⟩] (by decide +kernel)

def r7_839 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,4),(2,5),(2,6),(3,5),(4,6)]
    [⟨(2,10), fromEight Layer8.r8_1258, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1260, ⟨-1,0,8,12,false,2⟩⟩] (by decide +kernel)

def r7_840 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(0,5),(0,6),(1,5),(2,2),(2,6)]
    [⟨(-2,10), fromEight Layer8.r8_1259, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1262, ⟨-1,0,4,12,false,2⟩⟩] (by decide +kernel)

def r7_841 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,5),(2,6),(3,3),(3,5),(4,6)]
    [⟨(2,14), fromEight Layer8.r8_2654, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1264, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_842 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,0),(2,2),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1214, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_760, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1232, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1265, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1236, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_843 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,2),(2,4),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1265, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1234, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1215, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_844 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(-6,4), fromEight Layer8.r8_1092, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1640, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_1414, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1130, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_388, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1639, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1971, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1207, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_426, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1249, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1449, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1568, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1238, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1847, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2174, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_771, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1265, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1203, ⟨-1,1,2,-2,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_328, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_889, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_771, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1265, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1203, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1449, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1568, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1238, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1847, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2174, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1249, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1639, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1971, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1207, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_426, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1640, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1414, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1130, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_388, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1092, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_845 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,3),(2,0),(2,4),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1249, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_846 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(4,2),(4,4),(5,2),(5,3),(6,0),(6,2)]
    [⟨(10,2), fromEight Layer8.r8_1258, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1244, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_847 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(4,0),(4,4),(5,2),(6,0),(6,2)]
    [⟨(4,-4), fromEight Layer8.r8_1279, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1278, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2656, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_848 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(4,2),(4,4),(5,2),(6,0),(6,2)]
    [⟨(4,-4), fromEight Layer8.r8_1280, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1278, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1263, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2655, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_849 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,3),(2,4),(3,3),(4,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_1265, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1243, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_756, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2228, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2239, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_850 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(6,2)]
    [⟨(0,0), fromEight Layer8.r8_1245, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1285, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_851 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,0),(2,4),(3,3),(4,1),(6,2)]
    [⟨(4,4), fromEight Layer8.r8_1287, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1288, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_1470, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_852 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,3),(3,1),(4,2),(4,4),(6,0),(6,2)]
    [⟨(2,10), fromEight Layer8.r8_1460, ⟨-1,0,12,10,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1290, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1287, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_853 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(4,0),(4,1),(4,2),(5,1),(5,2)]
    [⟨(6,2), fromEight Layer8.r8_1294, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,3), fromEight Layer8.r8_2044, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1866, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_854 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(3,1),(4,0),(4,2),(5,1),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_1296, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1295, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1294, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2000, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_855 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,2),(4,0),(4,2),(5,1),(5,2)]
    [⟨(6,2), fromEight Layer8.r8_1296, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_856 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(3,5),(4,0),(4,2),(5,1),(5,2)]
    [] (by decide +kernel)

def r7_857 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,3),(4,0),(4,1),(5,0),(5,1),(5,2)]
    [⟨(4,2), fromEight Layer8.r8_1299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1298, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_2046, ⟨1,-1,-4,10,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2387, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_858 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,0),(3,4),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,4), fromEight Layer8.r8_1300, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2389, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_859 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,2),(3,4),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,0), fromEight Layer8.r8_1300, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2390, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_860 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,3),(2,0),(2,2),(5,1)]
    [⟨(2,2), fromEight Layer8.r8_1302, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_861 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(4,0),(4,1),(4,2),(5,0),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_1306, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1304, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_2055, ⟨1,-1,-4,10,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1297, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2008, ⟨0,-1,4,12,true,2⟩⟩] (by decide +kernel)

def r7_862 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(3,2),(4,1),(4,2),(5,1),(5,2)]
    [⟨(6,2), fromEight Layer8.r8_1307, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1303, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,3), fromEight Layer8.r8_2057, ⟨1,-1,-4,8,false,2⟩⟩] (by decide +kernel)

def r7_863 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,1),(5,0),(5,1)]
    [⟨(6,0), fromEight Layer8.r8_1308, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1305, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_2058, ⟨1,-1,-4,10,false,2⟩⟩] (by decide +kernel)

def r7_864 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(2,4),(5,1)]
    [⟨(0,8), fromEight Layer8.r8_1884, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1310, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1311, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_865 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,3),(5,0)]
    [⟨(2,2), fromEight Layer8.r8_1303, ⟨-1,0,10,6,false,2⟩⟩] (by decide +kernel)

def r7_866 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,2),(5,0)]
    [⟨(-2,4), fromEight Layer8.r8_2009, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1304, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_341, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1309, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1312, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_867 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,0),(2,2),(5,1)]
    [⟨(0,0), fromEight Layer8.r8_1302, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1305, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1310, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1313, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_868 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(3,0),(3,2),(5,0)]
    [⟨(-2,4), fromEight Layer8.r8_2010, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1306, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_342, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1314, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1315, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_869 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,2),(1,4),(3,0),(3,4),(5,2)]
    [⟨(-2,8), fromEight Layer8.r8_2011, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1314, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_870 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,4),(2,0),(2,3),(3,5),(5,2)]
    [] (by decide +kernel)

def r7_871 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(4,4),(5,1)]
    [] (by decide +kernel)

def r7_872 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,3),(2,1),(2,2),(3,3),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_477, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1316, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1317, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_873 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,2),(3,0),(3,2),(3,3),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_1318, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_980, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_473, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_874 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,0),(3,2),(3,3),(4,3)]
    [⟨(0,-2), fromEight Layer8.r8_1039, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_2307, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1515, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_606, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1318, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2591, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1319, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_475, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_333, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2566, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_875 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,2),(1,3),(2,2),(3,3)]
    [⟨(-4,4), fromEight Layer8.r8_2582, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_617, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1323, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1318, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1324, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1511, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1322, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_981, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_485, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2650, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1316, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1682, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_876 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(1,2),(1,3),(2,2),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_1324, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1445, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_982, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_486, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1317, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_877 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,1),(2,3),(3,0),(3,2),(4,3)]
    [⟨(0,-2), fromEight Layer8.r8_1701, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1380, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1326, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1322, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2550, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_490, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_334, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_878 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,0),(1,2),(1,4),(3,2),(5,0)]
    [⟨(-2,4), fromEight Layer8.r8_2065, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1328, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2290, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_879 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,2),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_1330, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_880 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,1),(1,3),(2,0),(2,1),(4,0)]
    [⟨(0,2), fromEight Layer8.r8_337, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1330, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1329, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1318, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1332, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_881 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(1,4),(3,2),(4,1)]
    [⟨(-2,4), fromEight Layer8.r8_2565, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1319, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_507, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_882 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(1,4),(3,2),(5,0)]
    [⟨(-2,4), fromEight Layer8.r8_2067, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1334, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1337, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1168, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_883 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,1),(1,3),(2,0),(3,1),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_1319, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1332, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1321, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_555, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_884 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(3,0),(3,2),(3,4),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_502, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1323, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1323, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1330, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_502, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_885 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(3,0),(3,2),(4,1),(4,5)]
    [⟨(4,6), fromEight Layer8.r8_1338, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1331, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_886 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(2,3),(3,0),(4,1),(4,5)]
    [⟨(0,10), fromEight Layer8.r8_1182, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2068, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1338, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1339, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_887 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(2,3),(3,0),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1324, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1332, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1323, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_580, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_888 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(3,2),(3,3),(5,0)]
    [⟨(-2,4), fromEight Layer8.r8_2069, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1345, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1346, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1184, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_889 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,0),(3,2),(5,0)]
    [⟨(-2,4), fromEight Layer8.r8_2070, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1347, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1349, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1174, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_890 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(1,2),(2,2),(3,3)]
    [⟨(-4,4), fromEight Layer8.r8_2594, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_581, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1028, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1324, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1444, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1353, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_517, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1316, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_891 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,1),(2,3),(3,0),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_1370, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1353, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2551, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1326, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_892 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,1),(3,1),(3,2),(4,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_1359, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_381, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_893 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(3,0),(3,1),(4,0),(4,2),(4,4)]
    [⟨(4,0), fromEight Layer8.r8_747, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_860, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1360, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1634, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_894 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,0),(3,1),(3,2),(4,0),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_1361, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1362, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_383, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_735, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_895 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,0),(3,1),(3,3),(4,0),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_1364, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1365, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_386, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_739, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2216, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_896 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(3,0),(3,1),(4,0),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_1366, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1368, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1369, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1367, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_756, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2066, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_385, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1361, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1364, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1990, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1726, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_740, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2218, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_897 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(3,1),(3,2),(4,1),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_1366, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1370, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_384, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_898 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(-4,-4), fromEight Layer8.r8_2128, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1420, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_1262, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2472, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1646, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1375, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_865, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1018, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_1601, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2071, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2475, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1370, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1371, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1373, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_650, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1884, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2070, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,-8), fromEight Layer8.r8_1245, ⟨1,0,0,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1190, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1359, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1367, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1372, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_771, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1300, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_329, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_2065, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2067, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2068, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2069, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_388, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1362, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1365, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,-1), fromEight Layer8.r8_624, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1991, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2064, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1727, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1956, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_741, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1358, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_747, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_326, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_862, ⟨-1,-1,12,8,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2679, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2219, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2560, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2608, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2724, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1671, ⟨-1,0,12,4,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2084, ⟨-1,0,12,8,false,2⟩⟩] (by decide +kernel)

def r7_899 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_1368, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1371, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_387, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_900 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,3),(3,0),(3,1),(4,0),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_1376, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1372, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_390, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_742, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_901 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,-4), fromEight Layer8.r8_1191, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1369, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1373, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1376, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_763, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_389, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_743, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_902 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(4,0),(4,4),(5,0),(5,1),(6,0),(6,2)]
    [⟨(8,4), fromEight Layer8.r8_1374, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_392, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_903 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1375, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_391, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_904 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,0),(3,1),(3,3),(4,0),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_625, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1364, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1377, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_745, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_905 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(3,0),(3,1),(3,3),(4,0),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_564, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1378, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1365, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1377, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_857, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1363, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_746, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1360, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2217, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_906 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1373, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1378, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_907 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,0),(3,1),(4,0),(4,2)]
    [] (by decide +kernel)

def r7_908 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,3),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1376, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_909 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(2,3),(3,1),(4,1),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_522, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1380, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2546, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_394, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1370, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_610, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1729, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_910 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,0),(4,0),(4,2)]
    [⟨(0,-4), fromEight Layer8.r8_1714, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1382, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1380, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_603, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1192, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1379, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1381, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_779, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_395, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1373, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1705, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_911 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,2),(3,3),(4,0),(4,2),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_1386, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2081, ⟨-1,1,14,4,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_748, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2198, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2441, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_912 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(3,3),(4,0),(4,2),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_1387, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_913 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(3,1),(3,3),(4,0),(4,2),(4,3)]
    [⟨(2,6), fromEight Layer8.r8_641, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1387, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1221, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1386, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_751, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2199, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_914 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,1),(2,4),(3,0),(3,1)]
    [⟨(4,4), fromEight Layer8.r8_1389, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_915 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,0),(1,2),(1,3),(1,4),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_1220, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_749, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1390, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_2082, ⟨-1,1,14,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1386, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1389, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_916 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(2,4),(3,0),(3,1)]
    [⟨(-4,0), fromEight Layer8.r8_1328, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1940, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1936, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1387, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1626, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1389, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_639, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_752, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1222, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_917 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(0,5),(1,5),(2,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2101, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1328, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2291, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_918 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(2,4),(4,0),(4,3),(4,4),(5,3)]
    [⟨(0,0), fromEight Layer8.r8_1170, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2108, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1337, ⟨-1,0,10,8,false,2⟩⟩] (by decide +kernel)

def r7_919 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,3),(2,0),(2,3),(2,4),(3,3),(4,4)]
    [⟨(2,10), fromEight Layer8.r8_2212, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1400, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2212, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_920 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(2,3),(2,4),(3,3),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_1214, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1400, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1635, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_749, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2214, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1204, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_921 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,1),(3,3),(4,0),(4,2),(4,4)]
    [⟨(2,-2), fromEight Layer8.r8_2675, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1405, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_922 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)]
    [⟨(-6,2), fromEight Layer8.r8_899, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_898, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2443, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_2421, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_897, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2346, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1747, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2368, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_635, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1206, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1983, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_982, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1405, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1360, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_899, ⟨0,1,6,0,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_898, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_897, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_635, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_2368, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1405, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1400, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_751, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2443, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2346, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1206, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1540, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2001, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1360, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_751, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_706, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1747, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1983, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1540, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1637, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2637, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2676, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2421, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_982, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2001, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2637, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2676, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_923 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(3,1),(4,0),(4,2),(4,4)]
    [⟨(4,0), fromEight Layer8.r8_1190, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1215, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1405, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1642, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_924 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(2,1),(2,2),(4,2)]
    [⟨(-4,4), fromEight Layer8.r8_1643, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1405, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1192, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1205, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2674, ⟨-1,0,8,2,true,2⟩⟩] (by decide +kernel)

def r7_925 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(4,0),(4,2),(4,4),(5,2),(5,3),(6,2)]
    [⟨(4,4), fromEight Layer8.r8_1408, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1406, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1401, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2129, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_926 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,4),(4,2),(4,4),(5,2),(5,3),(6,2)]
    [⟨(10,2), fromEight Layer8.r8_1402, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2128, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_927 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,5),(2,2),(2,3),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2110, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1409, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1339, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1411, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1186, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_928 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(2,0),(2,1),(2,4),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_474, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2222, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_753, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1413, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1414, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_929 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(2,0),(2,1),(2,4)]
    [⟨(-2,2), fromEight Layer8.r8_473, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1361, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_754, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1415, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1413, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_930 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(2,0),(2,1),(2,2),(2,4)]
    [⟨(-8,4), fromEight Layer8.r8_323, ⟨1,0,8,0,false,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_1725, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_750, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1007, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,12), fromEight Layer8.r8_1978, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1958, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_475, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1394, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1416, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2300, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_2418, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2608, ⟨-1,0,4,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1362, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1417, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1375, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_1241, ⟨0,-1,12,4,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1992, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2086, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2092, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2726, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2227, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_755, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1415, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1419, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_864, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1772, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2072, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2090, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2093, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1673, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2083, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2091, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2557, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1385, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1414, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1418, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_648, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1798, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2094, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1204, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1265, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1650, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1114, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2481, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2647, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_1253, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1268, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2137, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_931 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,3),(2,0),(2,1),(2,4)]
    [⟨(-2,2), fromEight Layer8.r8_476, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1419, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1243, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_932 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1421, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2073, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_757, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2223, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1413, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_451, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_933 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,3),(1,4),(2,3),(3,4)]
    [⟨(-6,0), fromEight Layer8.r8_2440, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_2321, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_978, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1689, ⟨1,0,4,2,false,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2691, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2669, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2574, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1688, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2377, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1232, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1400, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,12), fromEight Layer8.r8_2605, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1797, ⟨1,-1,6,14,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_638, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1423, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1386, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2553, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2095, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_2084, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_710, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_1672, ⟨0,-1,12,6,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2094, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2074, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(3,9), fromEight Layer8.r8_1771, ⟨-1,-1,14,2,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1421, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_758, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2224, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2725, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2732, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2096, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2087, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_391, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1422, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1414, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1363, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_2606, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1147, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_9, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_421, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1395, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_498, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,-4), fromEight Layer8.r8_51, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1151, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2140, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1336, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2517, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_934 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(1,4),(2,3),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1423, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_935 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,3),(1,4),(2,1),(2,3),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2226, ⟨0,-1,10,6,true,2⟩⟩] (by decide +kernel)

def r7_936 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,3),(1,4),(2,3),(3,4)]
    [⟨(0,6), fromEight Layer8.r8_1423, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1418, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_937 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(0,4),(1,1),(1,3),(2,4)]
    [⟨(-4,4), fromEight Layer8.r8_1236, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_593, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1424, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1426, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_759, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1419, ⟨-1,0,4,8,false,2⟩⟩] (by decide +kernel)

def r7_938 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,4),(1,5),(1,6),(2,5),(3,2),(3,6)]
    [⟨(0,10), fromEight Layer8.r8_1425, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1420, ⟨-1,0,6,12,false,2⟩⟩] (by decide +kernel)

def r7_939 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,4),(2,2),(2,3),(3,2),(3,4)]
    [⟨(-2,2), fromEight Layer8.r8_2382, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1243, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1437, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1413, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_711, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1438, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_761, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2231, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1364, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_627, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_484, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1409, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_940 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,2)]
    [⟨(-6,4), fromEight Layer8.r8_70, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1905, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_141, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_133, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_253, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1542, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_566, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_493, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_36, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1439, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_686, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_488, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1365, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1437, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1442, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2357, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_640, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_882, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_883, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_762, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1414, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1440, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2381, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1997, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1554, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1238, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1839, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2148, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_713, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1387, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2630, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1675, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1966, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1206, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_420, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1421, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_385, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_941 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,4),(2,3),(3,1),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1439, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_942 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,4),(2,3),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1440, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_943 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(2,2)]
    [⟨(-2,2), fromEight Layer8.r8_632, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_489, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1438, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_615, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1557, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1242, ⟨0,-1,0,4,false,2⟩⟩] (by decide +kernel)

def r7_944 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(1,4),(2,3),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1442, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_764, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_945 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,2),(1,3),(2,2),(2,4),(3,1)]
    [⟨(-2,6), fromEight Layer8.r8_627, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1444, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1445, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1366, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_477, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_946 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-8,0), fromEight Layer8.r8_2129, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-8,4), fromEight Layer8.r8_1260, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-8,8), fromEight Layer8.r8_1224, ⟨1,0,8,0,false,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_2473, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_1649, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2385, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1265, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_1446, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1190, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,12), fromEight Layer8.r8_2074, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_644, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1448, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1437, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2105, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2102, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1450, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1415, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_718, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_1622, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2104, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2098, ⟨1,1,8,0,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_2075, ⟨-1,-1,0,12,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1449, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_765, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2238, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2106, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2103, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2088, ⟨-1,-1,0,12,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1993, ⟨1,-1,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1270, ⟨-1,0,4,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2052, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1451, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1447, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1367, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2435, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2602, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2079, ⟨-1,-1,0,12,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2480, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1444, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_485, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2136, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1638, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1204, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2383, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1727, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1244, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_947 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,2),(1,3),(2,1),(2,2),(2,4)]
    [⟨(0,4), fromEight Layer8.r8_1447, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1368, ⟨0,-1,0,4,false,2⟩⟩] (by decide +kernel)

def r7_948 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-2,6), fromEight Layer8.r8_1438, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1449, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1369, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1445, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_486, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_949 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2156, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_282, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_872, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1844, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_436, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_10, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2056, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2249, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1877, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_647, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_523, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_55, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_419, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2370, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1396, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1452, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_863, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_987, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_986, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_480, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1454, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1832, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1957, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1370, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1444, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1455, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2356, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_645, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_661, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_766, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1416, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1453, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2624, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1893, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1567, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_566, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1971, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_229, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1774, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_358, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2353, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2296, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_710, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2431, ⟨-1,0,10,6,false,2⟩⟩] (by decide +kernel)

def r7_950 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,3),(2,1),(2,2),(2,4),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_1452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_479, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_951 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_633, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_495, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_481, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1445, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1454, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_632, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1965, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_952 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(2,1),(2,2),(2,4)]
    [⟨(-8,0), fromEight Layer8.r8_2126, ⟨1,0,8,8,true,2⟩⟩,
     ⟨(-8,4), fromEight Layer8.r8_1218, ⟨1,0,8,8,true,2⟩⟩,
     ⟨(-8,8), fromEight Layer8.r8_844, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_2470, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_2043, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_1633, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1249, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1943, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,12), fromEight Layer8.r8_1771, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2486, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1962, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_623, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1462, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1439, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1388, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2111, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1417, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_791, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2014, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2110, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2099, ⟨1,1,8,0,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1088, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1121, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1463, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1447, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_768, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2241, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1274, ⟨1,-1,8,12,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2108, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2089, ⟨-1,-1,2,12,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1275, ⟨-1,0,4,4,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1382, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1371, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2403, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2101, ⟨1,1,8,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2080, ⟨-1,-1,2,12,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_653, ⟨1,-1,8,12,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2495, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1397, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_490, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1959, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_2294, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1796, ⟨1,-1,8,12,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2153, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1652, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1205, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1730, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2476, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2513, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2649, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1246, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_953 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,4),(2,3),(3,2),(3,4)]
    [⟨(-6,0), fromEight Layer8.r8_2168, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_1271, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_1254, ⟨0,1,8,6,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2500, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_1115, ⟨0,1,8,4,false,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_2018, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2648, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1660, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1203, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1205, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_2462, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,12), fromEight Layer8.r8_2087, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_835, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(-1,7), fromEight Layer8.r8_2097, ⟨1,1,8,-2,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2494, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_546, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1440, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2561, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2113, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2107, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_2085, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(1,9), fromEight Layer8.r8_2410, ⟨1,-1,8,14,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1465, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1418, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_719, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_1624, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,14), fromEight Layer8.r8_1625, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2013, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2112, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2100, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2076, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1117, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1464, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1448, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_769, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2240, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2109, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1266, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2050, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1399, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1462, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1372, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2436, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_2399, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2469, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1453, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_492, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,-4), fromEight Layer8.r8_2124, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_353, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1783, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_707, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_374, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_708, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_954 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,1)]
    [⟨(-6,4), fromEight Layer8.r8_2146, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_276, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_868, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1838, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_432, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1852, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1206, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1454, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1467, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_57, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1398, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1463, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_859, ⟨-1,-1,2,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_895, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_491, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1373, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1449, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1466, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2348, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_598, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_880, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_770, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1419, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1464, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1757, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1569, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1238, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1835, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2144, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1030, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1604, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_299, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_30, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_398, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_758, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_247, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_955 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-4,0), fromEight Layer8.r8_2133, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2159, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_279, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1827, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_871, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1845, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_439, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2203, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1207, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_523, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_58, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_439, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1399, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1382, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_937, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_493, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1467, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1845, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2159, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1375, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1451, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1382, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2224, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_523, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_871, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_773, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1375, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1399, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_584, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_104, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_493, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1207, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1827, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2133, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_584, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_937, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_279, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2224, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2203, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_956 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,4),(2,3),(3,1),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1462, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2114, ⟨-1,1,14,6,false,2⟩⟩] (by decide +kernel)

def r7_957 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(1,3),(2,1),(2,2),(2,4)]
    [⟨(0,4), fromEight Layer8.r8_1463, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_958 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,4),(2,1),(2,3),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1464, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1376, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_959 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_926, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1212, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_495, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_926, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_495, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1467, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1213, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_960 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,1),(1,3),(2,0),(2,1),(3,1),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1479, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1474, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_961 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,6),(3,1),(3,3),(4,0),(4,1),(5,1)]
    [⟨(8,4), fromEight Layer8.r8_1475, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1479, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_962 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(3,1),(3,3),(4,0),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_487, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_559, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1481, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_631, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2378, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2116, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2213, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1437, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1480, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1234, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2312, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2115, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_502, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1377, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1421, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2077, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_774, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1405, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2232, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_715, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2556, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1677, ⟨-1,0,12,0,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2396, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_963 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(2,1),(3,3),(4,1)]
    [⟨(-2,4), fromEight Layer8.r8_2235, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2368, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1422, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1237, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1482, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1439, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_622, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_964 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(2,0),(2,1),(4,1)]
    [⟨(-2,4), fromEight Layer8.r8_2234, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1405, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1423, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1197, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1480, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1440, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_545, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1483, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1482, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_265, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_965 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,1),(1,2),(2,1),(2,2),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_915, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2342, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1737, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_577, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1229, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1484, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1483, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_495, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_635, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1481, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1424, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_140, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_565, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1441, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1615, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_849, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1378, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_775, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1539, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_503, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1562, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1066, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_966 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,1),(3,3),(4,0),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1482, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_967 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,1),(3,3),(4,0),(6,4)]
    [⟨(2,-2), fromEight Layer8.r8_1333, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1485, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_968 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,2),(2,3),(3,2),(4,1),(4,3)]
    [⟨(4,2), fromEight Layer8.r8_1444, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_559, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_969 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,1),(2,2),(3,1),(4,0),(4,2)]
    [⟨(2,6), fromEight Layer8.r8_586, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1449, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1426, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1481, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_970 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(2,0),(2,2),(2,3),(3,2)]
    [⟨(0,4), fromEight Layer8.r8_589, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_565, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1454, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_971 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(2,0),(2,1),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_1483, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1464, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_536, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_972 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(2,0),(3,0),(3,1),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_1484, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1199, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1466, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_446, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_973 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(4,0),(4,2),(5,2),(5,3),(6,2)]
    [⟨(8,8), fromEight Layer8.r8_1408, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1472, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_974 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,3),(3,0),(4,1),(4,3),(4,5)]
    [⟨(0,10), fromEight Layer8.r8_1189, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1346, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_2111, ⟨-1,0,12,10,false,2⟩⟩] (by decide +kernel)

def r7_975 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,0),(2,1),(2,3),(4,1),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_471, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1487, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_455, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_116, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1396, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_614, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1732, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_976 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,1),(4,1),(4,3)]
    [] (by decide +kernel)

def r7_977 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,0),(2,1),(2,3),(4,1),(4,3)]
    [⟨(0,-2), fromEight Layer8.r8_1718, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1399, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1487, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_602, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1202, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_722, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1398, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1486, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1706, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_978 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(4,0),(4,2),(4,3),(4,4),(5,3),(6,2)]
    [⟨(4,4), fromEight Layer8.r8_1493, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1491, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1488, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1406, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2137, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_979 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,4),(4,2),(4,3),(4,4),(5,3),(6,2)]
    [⟨(6,6), fromEight Layer8.r8_1492, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2136, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_980 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,5),(2,3),(2,4),(2,6),(4,0),(4,4)]
    [⟨(0,12), fromEight Layer8.r8_2168, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1496, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1490, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_981 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,5),(2,4),(2,6),(4,0),(4,4),(5,4)]
    [⟨(0,12), fromEight Layer8.r8_2173, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1497, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_982 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,5),(2,4),(2,6),(4,0),(4,4)]
    [⟨(0,12), fromEight Layer8.r8_2172, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1498, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_983 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,5),(3,1),(3,3),(5,1)]
    [⟨(2,6), fromEight Layer8.r8_1348, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2080, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_2409, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_984 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,4),(2,0),(3,0),(3,2),(5,0)]
    [⟨(2,4), fromEight Layer8.r8_1349, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1499, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2089, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1175, ⟨-1,0,10,8,false,2⟩⟩] (by decide +kernel)

def r7_985 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(0,-4), fromEight Layer8.r8_1167, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_396, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1713, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_450, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1502, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_637, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2142, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1500, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1501, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1233, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1286, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2118, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_507, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1414, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2117, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1337, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_778, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1389, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1214, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2242, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2555, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2604, ⟨-1,0,12,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1691, ⟨-1,0,12,6,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2115, ⟨-1,0,12,8,false,2⟩⟩] (by decide +kernel)

def r7_986 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,2),(4,0),(4,2)]
    [⟨(0,-4), fromEight Layer8.r8_1045, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1382, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_592, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_777, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1486, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1503, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1235, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1419, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1502, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1670, ⟨0,1,4,0,true,2⟩⟩] (by decide +kernel)

def r7_987 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_449, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1500, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1504, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1231, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1421, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_988 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(2,3),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1501, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1504, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1196, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2119, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1423, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1390, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_989 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(2,6), fromEight Layer8.r8_572, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1502, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1226, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1424, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_990 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,4),(2,2),(3,2),(3,4)]
    [⟨(-6,4), fromEight Layer8.r8_1278, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1715, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2379, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1235, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1192, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,12), fromEight Layer8.r8_2077, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_630, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2120, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1506, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1500, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_720, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_1623, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2078, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1505, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1437, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_518, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_2598, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_608, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_516, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1181, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2215, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1339, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_991 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,2),(1,4),(3,2),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_1198, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1215, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_544, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1501, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_1626, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1507, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1440, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_471, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_272, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_342, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_992 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,3),(1,0),(1,2),(2,1),(2,2)]
    [⟨(-4,2), fromEight Layer8.r8_165, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1546, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_611, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_523, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_47, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_665, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_520, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1505, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1508, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2339, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_574, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_968, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1502, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1507, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1744, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1578, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1230, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1035, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1605, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_306, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_528, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_774, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_993 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(1,2),(1,4),(3,2),(3,4)]
    [⟨(-2,0), fromEight Layer8.r8_1722, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1200, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1202, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_453, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_1078, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1508, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1506, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1442, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_780, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_522, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_605, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_984, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_994 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,1),(1,3),(2,0),(3,1),(3,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1510, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1509, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1341, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_995 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(1,5),(3,1),(4,4)]
    [] (by decide +kernel)

def r7_996 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,2),(2,2),(2,4),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2558, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_608, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1511, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1444, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2060, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_518, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_511, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_646, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2374, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1729, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_997 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,2),(2,1),(2,2),(2,4),(3,1)]
    [⟨(-2,6), fromEight Layer8.r8_655, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_998 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(1,2),(2,2),(2,4),(3,1)]
    [⟨(-2,6), fromEight Layer8.r8_654, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1511, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1445, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_487, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_999 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(1,2),(2,2),(2,4)]
    [⟨(-4,0), fromEight Layer8.r8_1712, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1233, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_275, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_585, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1505, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1513, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1503, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_996, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2122, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1449, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2121, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1451, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1512, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1379, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2325, ⟨-1,0,4,12,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1511, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_517, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1710, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1214, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1684, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1000 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(2,1),(2,2),(2,4),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2442, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_613, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1514, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_396, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1732, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1001 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(1,3),(2,0),(2,2),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2223, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_288, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_938, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_582, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_634, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_493, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_100, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1487, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1514, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_853, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_901, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_514, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1380, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1511, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1515, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1454, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_588, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_676, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1740, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1583, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_611, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1968, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_228, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2335, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1002 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,2),(0,4),(2,2),(2,4),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2563, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_605, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1515, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1455, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_508, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1048, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1003 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,6),(3,1),(3,3),(4,0),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_2699, ⟨-1,0,10,12,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1516, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1004 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(3,1),(3,2),(4,0)]
    [⟨(0,8), fromEight Layer8.r8_1695, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1463, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1222, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1512, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1215, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_558, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1514, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1375, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1717, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_1005 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,4),(2,1),(3,2),(3,4)]
    [⟨(-2,0), fromEight Layer8.r8_1721, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1200, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_535, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1507, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1517, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1464, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1399, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1381, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_367, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_709, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_364, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1006 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,0),(2,2),(4,0),(4,2)]
    [⟨(-2,2), fromEight Layer8.r8_1124, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1709, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1375, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_829, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1720, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2011, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1515, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_441, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2123, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_752, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1513, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1517, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1198, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1466, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1508, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1109, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1041, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_293, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2010, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_910, ⟨-1,0,12,4,false,2⟩⟩] (by decide +kernel)

def r7_1007 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,1),(1,3),(2,0),(2,5),(3,1),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1520, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(6,14), fromEight Layer8.r8_2536, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1008 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,6),(3,1),(3,3),(4,0),(5,1)]
    [⟨(-2,10), fromEight Layer8.r8_118, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1521, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1009 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,2),(3,2),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_1481, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1228, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1505, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_563, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_607, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1010 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,4),(3,1),(4,2),(4,3),(5,3),(6,2)]
    [⟨(8,-4), fromEight Layer8.r8_1522, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1509, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1342, ⟨0,-1,10,12,true,2⟩⟩] (by decide +kernel)

def r7_1011 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(-2,-2), fromEight Layer8.r8_1950, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1530, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1523, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1527, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1529, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_742, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2204, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2206, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1825, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_30, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1526, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1528, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_83, ⟨1,-1,4,10,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2132, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2202, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2657, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1021, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1310, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2637, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1742, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1835, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_664, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2686, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1012 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(-4,-2), fromEight Layer8.r8_1866, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_1297, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1917, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_737, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1921, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_956, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1533, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1535, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1924, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1875, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2208, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2210, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_1301, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1524, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1526, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1534, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_112, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_827, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1308, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2205, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2209, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2211, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1823, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1390, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_31, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1532, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_156, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_106, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_84, ⟨1,-1,4,10,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2133, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2203, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2207, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1023, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1525, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_105, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1309, ⟨-1,1,6,-4,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1776, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2638, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1743, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1833, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_663, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2414, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_810, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2720, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2689, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1619, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2644, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1013 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1528, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1537, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1532, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2134, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1834, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1014 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,0),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1538, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_101, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1025, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1744, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_665, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_1015 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_1538, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1533, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1016 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,1),(2,2),(3,1),(3,2)]
    [⟨(-2,2), fromEight Layer8.r8_162, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1541, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1540, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2212, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1890, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1539, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2340, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_80, ⟨1,-1,6,10,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2139, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1000, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1523, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1746, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1017 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(-2,2), fromEight Layer8.r8_135, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1543, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1544, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1539, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1542, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2213, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_27, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2140, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1001, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1524, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2002, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1747, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1353, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1018 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,1),(2,2),(3,1),(3,2)]
    [⟨(-2,2), fromEight Layer8.r8_160, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_154, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1545, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1540, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_687, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2214, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1891, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_28, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1542, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2141, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1003, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1996, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1748, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1019 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_1541, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1545, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1543, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1004, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1020 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(1,2),(2,1),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1547, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_28, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1540, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1546, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1005, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1021 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,3),(3,0)]
    [⟨(-4,2), fromEight Layer8.r8_2556, ⟨0,1,6,4,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1326, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1750, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1708, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1998, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1008, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2142, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2547, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2354, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1542, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_29, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1483, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2215, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_697, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1549, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1546, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1550, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1548, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_171, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_266, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_85, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1022 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,3),(3,0),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_1508, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1010, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1543, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1507, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1548, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1023 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,3),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_1544, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1550, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

end Triangles16.Cert.Trail
