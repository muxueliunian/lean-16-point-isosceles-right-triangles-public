import Triangles16.Layer8
import Triangles16.TrailBridge

-- 由 src/trail_proof.py 生成，行号从零开始。
namespace Triangles16.Cert.Trail
open Finset Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

example : test (goal := Finish) (cuts := [17, 23, 30, 40])
    12 [(0,4),(2,0),(2,1),(3,0),(3,1),(3,3),(4,1)] [⟨(5,1), fromEight Layer8.r8_1082, ⟨1,1,8,-4,false,2⟩⟩,⟨(6,4), fromEight Layer8.r8_0, ⟨1,0,0,0,false,2⟩⟩,⟨(8,0), fromEight Layer8.r8_959, ⟨0,-1,8,8,true,2⟩⟩] = false := by decide +kernel

def r7_0 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,1),(3,0),(3,1),(3,3),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_2, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1082, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_0, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_959, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(2,3),(3,1),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_966, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_3, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1083, ⟨-1,1,16,4,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_79, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_2 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,5),(3,1),(4,4)]
    [⟨(4,6), fromEight Layer8.r8_3, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_3 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,1),(3,0),(3,2),(3,3),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_5, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_4 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(2,1),(3,0),(3,3),(4,1)]
    [⟨(-2,2), fromEight Layer8.r8_6, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_91, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1084, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_5, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_5 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(3,0),(3,1),(4,0),(4,3),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_6, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_6 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(3,0),(3,2),(3,3),(4,1)]
    [⟨(-2,2), fromEight Layer8.r8_7, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_5, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_96, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1085, ⟨1,-1,-4,6,false,2⟩⟩] (by decide +kernel)

def r7_7 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(2,1),(2,3),(3,0),(3,1),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_1816, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_8 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(1,4),(3,2),(3,4),(4,0)]
    [⟨(4,6), fromEight Layer8.r8_14, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_9 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,1),(2,3),(3,3),(4,0)]
    [⟨(0,2), fromEight Layer8.r8_14, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_5, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_10, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1817, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1794, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_10 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,3),(6,1)]
    [⟨(2,2), fromEight Layer8.r8_18, ⟨-1,0,12,6,false,2⟩⟩] (by decide +kernel)

def r7_11 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,3),(4,0),(4,2),(5,1),(5,2),(5,3)]
    [⟨(4,2), fromEight Layer8.r8_23, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_22, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_21, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_874, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_12 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(2,5),(3,0),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_22, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_13 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,3),(4,0),(4,1),(5,0),(5,1),(5,2)]
    [⟨(8,4), fromEight Layer8.r8_24, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_19, ⟨1,-1,-2,10,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_885, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_14 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,4), fromEight Layer8.r8_25, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_23, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_890, ⟨0,-1,4,12,true,2⟩⟩] (by decide +kernel)

def r7_15 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,1),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_27, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_28, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1090, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1737, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_948, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_16 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-6,2), fromEight Layer8.r8_885, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_2387, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1809, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2147, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_884, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2145, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_1787, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1837, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_805, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1104, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1107, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_682, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_33, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1099, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1105, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2619, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1852, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_34, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_72, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1302, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1092, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1101, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1106, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1108, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2687, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1738, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_35, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_146, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_98, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_18, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_2609, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_22, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1098, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1103, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1822, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2630, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_955, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_32, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_819, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1303, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1988, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2634, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1741, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1878, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_933, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2617, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_934, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_17 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(2,0),(2,1),(3,1)]
    [⟨(0,-2), fromEight Layer8.r8_681, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_31, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1100, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1850, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_38, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1094, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1102, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1739, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_33, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_39, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_957, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_27, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_18 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,1),(2,3),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_39, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_40, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1095, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_35, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_958, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_19 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_41, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_33, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_960, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_20 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(2,2),(2,3),(3,1),(3,2)]
    [⟨(0,4), fromEight Layer8.r8_42, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_28, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_41, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_34, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_961, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_21 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,2),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_42, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_27, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_35, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_22 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(2,2),(2,3),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_36, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_23 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,3),(2,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1740, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_683, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_963, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_38, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_29, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_41, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1861, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_43, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_24 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,3),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1517, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_964, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_39, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_43, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_25 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(2,2),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_965, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_40, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_43, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_29, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_42, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r7_26 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(2,3),(3,1),(3,3)]
    [] (by decide +kernel)

def r7_27 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_26, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_28 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_728, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_44, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1109, ⟨1,1,6,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1827, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2688, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2631, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1036, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2635, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_29 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,0),(2,0),(2,2),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_45, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_30 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,2),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1482, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1036, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_46, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_32, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2632, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1864, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_31 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_44, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_33, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_32 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(1,2),(2,0),(2,2),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_47, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_34, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_33 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,2),(2,3),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_48, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_35, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_34 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_701, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1854, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_47, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_49, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_48, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_168, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2310, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_196, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_35 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(1,3),(2,0),(2,2),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_787, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_49, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_206, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_46, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_36 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(2,0),(2,2),(2,3),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_48, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_37 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_63, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_38, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_62, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_42, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_38 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,3),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_62, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_40, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_53, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_41, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_39 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,3),(4,0),(4,1),(4,2),(5,1),(5,2)]
    [⟨(4,2), fromEight Layer8.r8_73, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_70, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,3), fromEight Layer8.r8_51, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1298, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_899, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_40 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(4,0),(4,1),(4,2),(5,1),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_74, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_71, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,3), fromEight Layer8.r8_52, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1297, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_41 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,1),(2,1),(2,3),(3,0),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_76, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_67, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_75, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_42 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(3,0),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_69, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_76, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_188, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_675, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_43 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,1),(5,1),(5,2)]
    [⟨(8,4), fromEight Layer8.r8_70, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_44 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(1,3),(2,0),(3,2),(5,1)]
    [⟨(0,6), fromEight Layer8.r8_1299, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_73, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_77, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_79, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_78, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_45 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(1,3),(2,0),(4,4),(5,1)]
    [⟨(6,4), fromEight Layer8.r8_78, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_46 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(4,0),(4,2),(4,4),(5,1),(5,2)]
    [⟨(6,6), fromEight Layer8.r8_80, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_66, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2312, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_904, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_47 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,2),(2,3),(3,3)]
    [⟨(2,4), fromEight Layer8.r8_67, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_81, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_48 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(3,0),(3,1),(3,3)]
    [⟨(4,2), fromEight Layer8.r8_81, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_69, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_49 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,2),(5,1),(5,2)]
    [⟨(2,-2), fromEight Layer8.r8_88, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_85, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_86, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_87, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_83, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_70, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_80, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_22, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2313, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_909, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2395, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_50 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(4,0),(4,2),(5,1),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_89, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_84, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_85, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_71, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2314, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_51 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,3),(3,1),(4,0),(4,2),(5,1),(5,2)]
    [⟨(8,2), fromEight Layer8.r8_72, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_52 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,3),(4,0),(4,2),(5,1),(5,2)]
    [⟨(2,-2), fromEight Layer8.r8_90, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_91, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_86, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_82, ⟨-1,-1,8,14,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_73, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_23, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_53 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(3,4),(4,1),(4,3),(5,2),(5,3)]
    [⟨(4,4), fromEight Layer8.r8_90, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_88, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_54 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(4,0),(4,2),(5,1),(5,2)]
    [⟨(0,0), fromEight Layer8.r8_1315, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_92, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_89, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1328, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_74, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_910, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_55 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(4,0),(4,2),(5,1),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_92, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_56 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,0),(3,5),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_2470, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_94, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_83, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_57 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,3),(2,0),(2,5),(3,2)]
    [⟨(-2,8), fromEight Layer8.r8_95, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_93, ⟨-1,-1,4,14,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_86, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_96, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_58 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,2),(3,0),(3,5),(4,2)]
    [⟨(4,6), fromEight Layer8.r8_95, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_88, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_59 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,1),(2,2),(3,0),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_53, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_100, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_99, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_60 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(4,0),(4,1),(4,3),(5,0),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_103, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_102, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_66, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_56, ⟨1,-1,-2,10,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_21, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_61 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_47, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_67, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_57, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_99, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_700, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1124, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_193, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_68, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_100, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_104, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_783, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_62 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,2),(3,0),(3,1)]
    [⟨(-4,-2), fromEight Layer8.r8_1295, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_84, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_111, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1313, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_244, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_174, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1938, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2207, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1864, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_69, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_49, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_977, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1938, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_1123, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1122, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_953, ⟨-1,0,6,6,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_697, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_101, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_58, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1313, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1126, ⟨-1,-1,8,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1125, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2234, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1861, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_104, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_49, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_174, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_111, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_1315, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1127, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1125, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1122, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_599, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_101, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_69, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_84, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1315, ⟨-1,1,6,-4,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1126, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1123, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_599, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1861, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_697, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1864, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_244, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1295, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2234, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2207, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_953, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_63 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(4,0),(4,1),(5,0),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_109, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_108, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_72, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_103, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_59, ⟨1,-1,-2,10,false,2⟩⟩] (by decide +kernel)

def r7_64 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,1),(3,3),(4,0),(4,1),(5,0),(5,1)]
    [⟨(6,0), fromEight Layer8.r8_106, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_97, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_60, ⟨1,-1,-2,10,false,2⟩⟩] (by decide +kernel)

def r7_65 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,2),(4,1),(4,2),(5,1),(5,2)]
    [⟨(6,2), fromEight Layer8.r8_107, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_98, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(9,3), fromEight Layer8.r8_61, ⟨1,-1,-4,8,false,2⟩⟩] (by decide +kernel)

def r7_66 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,0),(2,2),(5,2)]
    [⟨(0,0), fromEight Layer8.r8_2042, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_97, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_110, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_111, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_67 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,0),(1,1),(2,1),(2,3),(3,2)]
    [⟨(0,6), fromEight Layer8.r8_81, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1128, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_104, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_687, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_112, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_76, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_68 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(2,4),(5,2)]
    [⟨(0,8), fromEight Layer8.r8_1300, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_110, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_113, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_69 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(3,5),(5,2)]
    [] (by decide +kernel)

def r7_70 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,1),(3,3),(4,1),(4,2),(5,0),(5,1)]
    [⟨(8,0), fromEight Layer8.r8_97, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2041, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_71 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(3,2),(4,1),(4,3),(5,0),(5,1)]
    [⟨(8,-2), fromEight Layer8.r8_80, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_22, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_72 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(4,1),(4,3),(5,0),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_115, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1060, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_114, ⟨-1,1,14,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_103, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_23, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_73 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(4,2),(4,4),(5,1),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_116, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_74 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(4,2),(5,1),(5,2)]
    [⟨(4,8), fromEight Layer8.r8_117, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_89, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_75 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,1),(4,2),(5,1),(5,2)]
    [⟨(3,3), fromEight Layer8.r8_118, ⟨-1,1,14,4,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_65, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_109, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_115, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_76 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,5),(3,1),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_110, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_120, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2043, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_77 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(2,-2), fromEight Layer8.r8_549, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_126, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_127, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_121, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_124, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_122, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1136, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1138, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_883, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_78 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,3),(3,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_128, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_123, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1137, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_884, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_79 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,0),(3,1),(3,2),(4,1),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_131, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_132, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1145, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_735, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_80 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,3),(3,0),(3,1),(3,2),(4,1),(4,2)]
    [⟨(2,0), fromEight Layer8.r8_135, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_133, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1147, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_738, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_121, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_898, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_81 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(3,0),(3,1),(3,2),(4,1),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_134, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_135, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1148, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_737, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_82 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(3,0),(3,1),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_137, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1172, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_131, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_740, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_83 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,1),(1,2),(2,0),(2,2),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_741, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_136, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_132, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_138, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_137, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_139, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_84 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(1,4),(2,0),(2,4),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_744, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_138, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_85 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(3,0),(3,1),(4,1),(4,2)]
    [⟨(6,4), fromEight Layer8.r8_133, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_86 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(1,3),(2,0),(3,3),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_135, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_87 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(1,3),(2,0),(3,2),(4,1)]
    [] (by decide +kernel)

def r7_88 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,0),(3,2),(3,3),(4,1),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_130, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_122, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_89 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(3,0),(3,2),(4,1),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_131, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_90 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(3,2),(3,3),(4,1),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_140, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_141, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1151, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_753, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_123, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2443, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_91 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(3,0),(3,1),(3,2),(4,0),(4,1)]
    [⟨(2,6), fromEight Layer8.r8_550, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_140, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_142, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1177, ⟨-1,-1,8,10,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_130, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1152, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_757, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_124, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2444, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_913, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_92 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,1),(3,2),(4,0),(4,1)]
    [⟨(4,0), fromEight Layer8.r8_143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_144, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1153, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_124, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_93 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(3,1),(3,2),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_149, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_131, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_140, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1157, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_754, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_94 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(3,2),(4,1),(4,2)]
    [⟨(0,-4), fromEight Layer8.r8_962, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_829, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_152, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_153, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_154, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_149, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_150, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_151, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1178, ⟨-1,-1,6,12,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_333, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_132, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_141, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1133, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1158, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1173, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1724, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_755, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_125, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1220, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2445, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_919, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_95 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,2),(3,0),(3,1),(4,0),(4,1)]
    [⟨(2,-2), fromEight Layer8.r8_160, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_161, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_155, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1179, ⟨-1,-1,8,10,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_133, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1159, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_126, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_922, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_96 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(3,0),(3,1),(4,0),(4,1)]
    [⟨(2,-2), fromEight Layer8.r8_162, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_150, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_155, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_144, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1163, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_127, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_97 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,3),(3,0),(3,1),(4,0),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_1932, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_163, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_151, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_156, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_145, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1164, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_760, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_128, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1389, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_98 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,2),(3,1),(3,2),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_152, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_157, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_162, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_338, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_146, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1165, ⟨1,-1,-2,6,false,2⟩⟩] (by decide +kernel)

def r7_99 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(3,0),(3,1),(4,0),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_164, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_153, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_158, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_163, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_147, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1166, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_759, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_100 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,3),(4,1)]
    [⟨(-4,2), fromEight Layer8.r8_1677, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_2548, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2446, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2719, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1221, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_762, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1347, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1167, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_141, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_136, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_335, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1181, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_167, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_166, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_165, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_171, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_170, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_169, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_168, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1913, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_271, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1173, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_101 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,0),(2,4),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_763, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_167, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_102 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,3),(3,1),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_764, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_170, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_103 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(3,0),(3,2),(4,0),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_165, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_142, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_774, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_104 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_144, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_172, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_166, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_105 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,0),(2,2),(4,2)]
    [⟨(-2,2), fromEight Layer8.r8_2547, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2447, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1387, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_776, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_145, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_172, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_167, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_174, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_173, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1939, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_106 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,3),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_146, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_168, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_107 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,2),(4,1)]
    [⟨(-2,4), fromEight Layer8.r8_2448, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_641, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_775, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_147, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_173, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_169, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_175, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_108 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,0),(4,1)]
    [⟨(-2,0), fromEight Layer8.r8_2549, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_642, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_148, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_174, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_171, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_175, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_109 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(3,0),(3,2),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_175, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_110 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(2,2),(2,4),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_767, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_176, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_111 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(3,1),(4,1),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_178, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_177, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_137, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_149, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_165, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_765, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_112 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,0),(2,1),(2,3),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_769, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_166, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_150, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_179, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_180, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_113 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(2,4),(4,2)]
    [⟨(-6,2), fromEight Layer8.r8_2728, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2091, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1642, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_2104, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_1223, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2020, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2551, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_924, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2449, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_2029, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1897, ⟨1,1,0,6,true,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2290, ⟨1,-1,6,12,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2065, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1222, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_129, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_771, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_2103, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1174, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1168, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_1134, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(1,9), fromEight Layer8.r8_1902, ⟨1,1,-4,8,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_176, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_167, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_151, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_138, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2572, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_2716, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,14), fromEight Layer8.r8_2729, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1183, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1182, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1180, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_179, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_177, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1634, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1184, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(5,9), fromEight Layer8.r8_2411, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2030, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1782, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_184, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_183, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_182, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_181, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2595, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1770, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1915, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_842, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_2083, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1311, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_113, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1863, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_1248, ⟨0,-1,12,10,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_838, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_624, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_114 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,1),(2,0),(2,2),(3,2),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_768, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_168, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_152, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_334, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_181, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_185, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_115 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,1),(2,0),(2,2),(3,1),(4,0)]
    [⟨(-2,2), fromEight Layer8.r8_2450, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2673, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_310, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_770, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1697, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1169, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_169, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_153, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_139, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_336, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_182, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_180, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_178, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1360, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_187, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_186, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_185, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1061, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1914, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_859, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1062, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_116 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,1),(2,0),(2,2),(3,0),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_772, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_170, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_183, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_186, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_117 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,1),(2,3),(3,0),(4,1)]
    [⟨(0,6), fromEight Layer8.r8_651, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_171, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_154, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_184, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_187, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_118 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,0),(2,1),(3,3),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_162, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_119 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(3,4),(4,2)]
    [⟨(4,8), fromEight Layer8.r8_181, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_120 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(3,3),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_639, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_173, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_163, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_182, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_188, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_121 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(3,1),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_174, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_184, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_188, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1941, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_122 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,1),(3,0),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_175, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_164, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_188, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_187, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_189, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_123 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,2),(3,3),(4,1),(4,2)]
    [⟨(4,8), fromEight Layer8.r8_190, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_141, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_778, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_128, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_124 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(3,2),(3,3),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_190, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_125 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(3,2),(3,3),(4,1),(4,2)]
    [] (by decide +kernel)

def r7_126 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(3,1),(3,2),(4,0),(4,1)]
    [⟨(4,4), fromEight Layer8.r8_191, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_142, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_127, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_127 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,2),(3,1),(3,2),(4,0),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_191, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_126, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_128 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,3),(3,1),(3,2),(4,0),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_193, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_190, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_192, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_145, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_125, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1385, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_129 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(1,4),(2,1),(3,1),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_181, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_196, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1358, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_130 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,4),(3,1),(4,2)]
    [⟨(-6,2), fromEight Layer8.r8_2658, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2070, ⟨0,1,8,4,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2620, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1494, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_324, ⟨1,0,4,10,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2025, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2568, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2261, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1933, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2412, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2093, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_779, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_199, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_246, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_526, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1185, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2451, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_167, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_197, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_200, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_94, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_2291, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1170, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1186, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1189, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1643, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_931, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_190, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_201, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_120, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_2409, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1175, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_2730, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2550, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_129, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_198, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_202, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,-1), fromEight Layer8.r8_1896, ⟨-1,1,8,-2,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1188, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2102, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2465, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1249, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_181, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_241, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1946, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_862, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2028, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2593, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_2292, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,-2), fromEight Layer8.r8_1250, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2079, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_789, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_2032, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1772, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_131 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,3),(2,0),(2,2),(2,4),(3,1)]
    [⟨(0,8), fromEight Layer8.r8_273, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_169, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_204, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_200, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_132 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,3),(2,4),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_780, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_170, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1187, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_205, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_201, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_133 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,4),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_171, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_204, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_205, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_202, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_134 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(1,4),(2,3),(3,1),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_199, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_196, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1962, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_135 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(2,0),(2,2),(2,4)]
    [⟨(0,8), fromEight Layer8.r8_865, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_185, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_176, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_136 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,3),(2,0),(2,2),(2,3),(2,4)]
    [⟨(0,8), fromEight Layer8.r8_864, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_186, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_208, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_211, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_209, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_137 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,3),(2,4),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_211, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_205, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_210, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_138 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,5),(3,1),(3,4),(4,1)]
    [⟨(4,4), fromEight Layer8.r8_215, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_139 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,3),(2,1),(2,3),(4,0)]
    [⟨(0,6), fromEight Layer8.r8_2299, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_217, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_219, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_220, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_556, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_140 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,5),(2,1),(3,4),(4,1)]
    [⟨(4,4), fromEight Layer8.r8_218, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_221, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_141 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(3,0),(3,1),(3,4)]
    [⟨(2,-2), fromEight Layer8.r8_2623, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_222, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_142 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(3,0),(3,1),(3,2),(3,3),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_225, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_249, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_143 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,0),(3,1),(3,2),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_228, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_227, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_253, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_144 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,3),(1,4),(2,1),(2,3),(3,3)]
    [⟨(2,4), fromEight Layer8.r8_229, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_255, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_145 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,2),(3,0),(3,1),(3,3),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_219, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_225, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_146 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,1),(3,4)]
    [⟨(0,4), fromEight Layer8.r8_220, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2625, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_229, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_236, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_237, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_147 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(3,1),(3,2),(3,4)]
    [⟨(2,6), fromEight Layer8.r8_236, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_230, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_148 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(2,4),(4,2),(4,4),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_235, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_233, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_149 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,2),(3,4)]
    [⟨(4,4), fromEight Layer8.r8_236, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_150 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,3),(3,4)]
    [⟨(4,4), fromEight Layer8.r8_237, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_151 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(2,2),(4,2),(4,4),(5,1)]
    [⟨(4,8), fromEight Layer8.r8_235, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_234, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_221, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_152 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(3,0),(3,3),(3,5),(4,2),(4,4)]
    [⟨(4,6), fromEight Layer8.r8_238, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_153 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,1),(2,3),(3,0),(4,2)]
    [] (by decide +kernel)

def r7_154 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,5),(2,3),(3,4),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_221, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_239, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_155 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(2,0),(2,2),(3,1),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_243, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_245, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_242, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_244, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1631, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_156 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,0),(2,0),(2,2),(3,1),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_245, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_246, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1633, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_157 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1)]
    [⟨(-4,0), fromEight Layer8.r8_1833, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_879, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1833, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_34, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1441, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_878, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1441, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_34, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1548, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1548, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_491, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_491, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_69, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1207, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1207, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_69, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_142, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_573, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_573, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_142, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1873, ⟨-1,-1,6,4,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_307, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_307, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1873, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1554, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_954, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_954, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1554, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_955, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1531, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_313, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1531, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_955, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_158 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,0),(1,1),(2,0),(2,1),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_248, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2189, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_254, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1208, ⟨1,1,8,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1216, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2426, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_249, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_255, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1918, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_256, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_159 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(2,0),(2,1),(3,1),(3,3)]
    [⟨(2,4), fromEight Layer8.r8_257, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1210, ⟨1,1,8,-2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_250, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1917, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_160 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(2,0),(2,1),(2,3),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_255, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1211, ⟨1,1,8,-2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_252, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1919, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_161 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,2),(3,3),(4,1),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_253, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_162 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,3),(2,2),(4,3)]
    [⟨(0,0), fromEight Layer8.r8_1920, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_254, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_163 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,3),(4,0),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_256, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_164 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2220, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_260, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_258, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_261, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2133, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2597, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_247, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2660, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_259, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1669, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_243, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_165 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,4),(1,0),(1,1),(2,0),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_262, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1217, ⟨1,1,8,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2131, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_248, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_258, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_166 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,0),(2,0),(2,2),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2221, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_261, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2598, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1670, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_167 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_258, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_264, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_249, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_168 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(2,0),(2,2),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_265, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_259, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_266, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_267, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_250, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2661, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_244, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_169 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,0),(2,1),(3,0),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_260, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_268, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2191, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_251, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_265, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_170 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(2,0),(2,2),(2,3),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_269, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_252, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_171 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_268, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_261, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_264, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2194, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_270, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_253, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_269, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_271, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2662, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_266, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_245, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_172 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,0),(2,1),(3,0),(4,1),(4,3)]
    [⟨(4,-2), fromEight Layer8.r8_2192, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_272, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_265, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_173 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(1,3),(2,0),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_272, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_267, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_174 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,0),(1,1),(2,0),(2,3),(3,1)]
    [⟨(4,4), fromEight Layer8.r8_269, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_175 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,0),(2,1),(3,0),(3,3),(4,1)]
    [] (by decide +kernel)

def r7_176 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,0),(3,0),(3,2),(4,1),(4,3)]
    [⟨(4,2), fromEight Layer8.r8_265, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_177 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,0),(2,0),(2,2),(2,3),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_269, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_178 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,0),(2,0),(2,2),(2,4),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_271, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_273, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_246, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_179 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,4),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_275, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_274, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1638, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_180 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,1),(2,2),(3,1),(4,2)]
    [⟨(-8,4), fromEight Layer8.r8_995, ⟨1,0,8,8,true,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_2659, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_994, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-6,6), fromEight Layer8.r8_2540, ⟨1,0,6,8,true,2⟩⟩,
     ⟨(-4,-4), fromEight Layer8.r8_2439, ⟨0,1,4,4,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2322, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_993, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2667, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2579, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_832, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2610, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1329, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_274, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_278, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_283, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2250, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_242, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_280, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_285, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1219, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1245, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2605, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_282, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_286, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_876, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,16), fromEight Layer8.r8_877, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_323, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1244, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1246, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1247, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2664, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1905, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_276, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_279, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_284, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2161, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_2388, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,14), fromEight Layer8.r8_2523, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_708, ⟨-1,1,6,-4,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2721, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1640, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1908, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_281, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1471, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2311, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2731, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2665, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2272, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2690, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2534, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_332, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,12), fromEight Layer8.r8_56, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_181 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,1),(3,1),(3,3),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_279, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_182 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_292, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_289, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_291, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2260, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_290, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_288, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_276, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2225, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_279, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1907, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1645, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_183 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_293, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_289, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_281, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1646, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_184 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_294, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_290, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_277, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_283, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_275, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1649, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_185 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_284, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1647, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_186 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_293, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_292, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_294, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_277, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_286, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1650, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_187 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1031, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_405, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1753, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1607, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_300, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_301, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1858, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_295, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_297, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_298, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_296, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_916, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_243, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_274, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_289, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1332, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1525, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1909, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1994, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2334, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_868, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2722, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_188 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,3),(3,1),(3,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_964, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1565, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_303, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_304, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_305, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_302, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_296, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_916, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_281, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1900, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_869, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_189 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,1),(3,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_775, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1042, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1551, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1758, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1549, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_306, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_307, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2216, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_303, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_946, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_275, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_293, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1321, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1995, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2335, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_871, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2585, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_190 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(3,1),(3,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1010, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1598, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_543, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_307, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_308, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_301, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_305, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_946, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2566, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_636, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_873, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1227, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2282, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_191 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(2,3),(3,0),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_307, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_192 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,2),(2,4),(3,3),(4,0),(4,3)]
    [⟨(0,8), fromEight Layer8.r8_1654, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_309, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_278, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_310, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_295, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_193 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(-2,-4), fromEight Layer8.r8_959, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1919, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1919, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_959, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1923, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_958, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1535, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1535, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_958, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1923, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_833, ⟨1,1,0,2,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_833, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_822, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1560, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_313, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_312, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1560, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_822, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_309, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_311, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_311, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_309, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_102, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_296, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_296, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_102, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_244, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_279, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_279, ⟨1,-1,2,10,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_244, ⟨1,-1,2,10,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_337, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1590, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1590, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_337, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1910, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1910, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1898, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2336, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_879, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2336, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1898, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2689, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1735, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2689, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_194 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1655, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_297, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_280, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_314, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_311, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_315, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_195 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,1),(2,2),(2,4),(3,3),(4,0)]
    [⟨(0,0), fromEight Layer8.r8_302, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1656, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2233, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_311, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_288, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1911, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_318, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_282, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_317, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_316, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_298, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_813, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_196 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(-2,-4), fromEight Layer8.r8_1033, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1951, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_759, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_743, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_951, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2305, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1032, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1581, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1530, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_950, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1916, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_725, ⟨1,1,0,2,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1752, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1969, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_320, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1528, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_739, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_310, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_314, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_316, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_319, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2441, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2345, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_299, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_305, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_21, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_245, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_283, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_292, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1318, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1589, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_262, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1912, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1914, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2001, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2337, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_880, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1887, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_542, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2581, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1049, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2277, ⟨-1,0,10,4,false,2⟩⟩] (by decide +kernel)

def r7_197 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,3),(2,2),(2,4),(3,3),(4,0)]
    [⟨(0,8), fromEight Layer8.r8_1657, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_309, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_284, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_319, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_198 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,-2), fromEight Layer8.r8_1985, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_320, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_322, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1555, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_317, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_300, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_313, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_304, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_285, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_291, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1591, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2338, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_881, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_199 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(0,-2), fromEight Layer8.r8_1004, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_965, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1364, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_322, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1564, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_823, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_315, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_318, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_301, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_312, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_303, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_286, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_290, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_75, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_333, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1913, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_628, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1888, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_882, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1891, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2571, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_200 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,4),(3,1),(3,3),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_311, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2244, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_201 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,2),(1,0),(1,2),(2,1),(3,1)]
    [⟨(-2,0), fromEight Layer8.r8_2339, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2339, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_313, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1576, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1576, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_202 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(3,0),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_321, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_203 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,2),(2,4),(4,0),(4,2),(4,3)]
    [⟨(0,8), fromEight Layer8.r8_1658, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_325, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_310, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_204 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,4),(4,0),(4,3)]
    [⟨(0,8), fromEight Layer8.r8_1659, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_319, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_325, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_205 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(4,0),(4,4),(5,3),(6,2),(6,3),(6,4)]
    [⟨(8,4), fromEight Layer8.r8_326, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2524, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_206 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1660, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_315, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_327, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_316, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_207 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_328, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_306, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_320, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_322, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_308, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_888, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_208 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(-2,-4), fromEight Layer8.r8_1013, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_770, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_770, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1013, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2299, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1012, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1585, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1012, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1365, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1973, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_328, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1973, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1365, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_325, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_327, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_327, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_325, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_1098, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1131, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_307, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_321, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_307, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1131, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1098, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_246, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_294, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_294, ⟨1,1,-2,2,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_246, ⟨1,-1,2,10,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_475, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_475, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1915, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1915, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_570, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1876, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_889, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1876, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_570, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2238, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2238, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_209 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(4,0),(4,4),(5,1),(6,0),(6,1),(6,2)]
    [⟨(8,4), fromEight Layer8.r8_329, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,2), fromEight Layer8.r8_2525, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_210 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(4,2),(4,4),(5,1),(6,0),(6,1),(6,2)]
    [⟨(8,0), fromEight Layer8.r8_329, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,2), fromEight Layer8.r8_2527, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_211 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(4,2),(5,1),(6,0),(6,1),(6,2)]
    [⟨(8,0), fromEight Layer8.r8_330, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,2), fromEight Layer8.r8_2529, ⟨0,-1,4,14,true,2⟩⟩] (by decide +kernel)

def r7_212 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,0),(3,2),(4,2),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_853, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_334, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_336, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2572, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_333, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_335, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_261, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_213 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(0,4),(1,2),(1,3),(1,4),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_337, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_331, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_222, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_214 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(0,4),(1,3),(1,4),(3,3)]
    [⟨(-2,6), fromEight Layer8.r8_339, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_332, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_337, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_338, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_333, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_262, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_215 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(1,4),(2,1),(3,3)]
    [⟨(0,6), fromEight Layer8.r8_338, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_334, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_216 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(1,5),(2,4),(2,5),(3,2),(4,4)]
    [] (by decide +kernel)

def r7_217 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,3),(1,5),(2,4),(2,5),(4,4)]
    [⟨(2,8), fromEight Layer8.r8_340, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_341, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1990, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_218 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,5),(2,2),(2,4),(2,5),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_342, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_341, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1991, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1134, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_219 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,3),(1,4),(2,2),(2,4),(4,3)]
    [⟨(0,4), fromEight Layer8.r8_343, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_867, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_220 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_357, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_356, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_264, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_333, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_221 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(3,0),(3,3),(3,5),(4,2)]
    [⟨(2,10), fromEight Layer8.r8_1803, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_345, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_359, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_222 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,1),(2,3),(3,0),(3,2),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_360, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_346, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_269, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_334, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_223 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(3,1),(4,0),(4,2),(4,4),(5,2)]
    [⟨(0,0), fromEight Layer8.r8_363, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_353, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_364, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_362, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1133, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1992, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_224 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(2,3),(3,0),(3,2),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_365, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_354, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_360, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_366, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_597, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_358, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_228, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_357, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_361, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_270, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_336, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_225 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,1),(2,3),(3,0),(3,2),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_365, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_271, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_853, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_226 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,3),(3,0),(3,2),(4,2)]
    [⟨(2,8), fromEight Layer8.r8_602, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_354, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_227 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,3),(4,0),(4,2),(5,2)]
    [⟨(6,2), fromEight Layer8.r8_355, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_367, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_228 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,2),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_370, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_371, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_356, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_372, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_369, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_230, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_337, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_229 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,2),(2,4),(3,0),(3,2),(3,3),(4,2)]
    [⟨(4,6), fromEight Layer8.r8_372, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_231, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_368, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_230 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,3),(3,0),(3,5),(4,2)]
    [⟨(4,6), fromEight Layer8.r8_347, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_231 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_370, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_373, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_348, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_338, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_232 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_357, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_371, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_233 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(3,0),(3,1),(3,5),(4,2)]
    [⟨(4,6), fromEight Layer8.r8_350, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_359, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_234 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,3),(3,0),(3,2),(4,2)]
    [⟨(2,8), fromEight Layer8.r8_591, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_360, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_351, ⟨-1,1,12,6,false,2⟩⟩] (by decide +kernel)

def r7_235 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,3),(3,0),(3,2),(3,4),(4,2)]
    [⟨(2,8), fromEight Layer8.r8_492, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_361, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2452, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_236 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(3,3),(4,0),(4,2),(4,4),(5,2)]
    [⟨(0,0), fromEight Layer8.r8_363, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_367, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_374, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_362, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_341, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1993, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_237 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,3),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_382, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1251, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_381, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1921, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1674, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_238 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-8,0), fromEight Layer8.r8_2524, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-8,4), fromEight Layer8.r8_2525, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-8,8), fromEight Layer8.r8_2055, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_887, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_2389, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-6,6), fromEight Layer8.r8_1468, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,-4), fromEight Layer8.r8_2082, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2151, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2177, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2559, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_386, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_390, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_393, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1255, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1661, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_383, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_388, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1254, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2733, ⟨-1,0,6,6,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2723, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2203, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_247, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_385, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_389, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_844, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1224, ⟨1,1,8,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1253, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2603, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2431, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_387, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_391, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1259, ⟨-1,0,6,12,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_326, ⟨1,1,8,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1252, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1256, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2666, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1925, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_381, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_384, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2532, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2508, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1425, ⟨-1,0,6,12,false,2⟩⟩,
     ⟨(6,14), fromEight Layer8.r8_2464, ⟨-1,0,6,14,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2721, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1681, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_274, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1686, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_2188, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2663, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2035, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2437, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_239 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_394, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_384, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1682, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_240 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,1),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_385, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_241 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_396, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1711, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_395, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_394, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2187, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_382, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_275, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_388, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1926, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1684, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_1662, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2604, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_242 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_396, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_391, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_243 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [⟨(5,5), fromEight Layer8.r8_1257, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_397, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1923, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_244 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,2),(2,3),(3,2),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_406, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_404, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_405, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_402, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_276, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1258, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_403, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_398, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2295, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1922, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1679, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_245 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(2,3),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_405, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_277, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1259, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_400, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_382, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1924, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_246 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,3),(2,0),(4,0),(4,3)]
    [] (by decide +kernel)

def r7_247 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,3),(2,0),(3,2),(4,3)]
    [] (by decide +kernel)

def r7_248 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(-8,4), fromEight Layer8.r8_1082, ⟨1,0,8,0,false,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_1257, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_1087, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-6,6), fromEight Layer8.r8_1211, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,-4), fromEight Layer8.r8_1352, ⟨1,0,4,4,false,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2506, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1095, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1351, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_421, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_427, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_393, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1272, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_369, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_384, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_416, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2256, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_250, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_420, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_426, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_429, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2181, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,14), fromEight Layer8.r8_2526, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1240, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1268, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1271, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_423, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_428, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_834, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_891, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_329, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1260, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1273, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2668, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1927, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_398, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_425, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2182, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_2391, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,14), fromEight Layer8.r8_2528, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1218, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1685, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2296, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_279, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_422, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1474, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2311, ⟨0,-1,2,10,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2718, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2651, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2642, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2533, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_331, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_249 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-8,4), fromEight Layer8.r8_2527, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_886, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_2390, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-6,6), fromEight Layer8.r8_1477, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,-4), fromEight Layer8.r8_2081, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2150, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2183, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1166, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2642, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_414, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_434, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_440, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_443, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1276, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1661, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_388, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_418, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1266, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2255, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_253, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_432, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_439, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_442, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2166, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1241, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1270, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1275, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2606, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_436, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_875, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_330, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1262, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1277, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2670, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1930, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_400, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_438, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2134, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_2386, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,14), fromEight Layer8.r8_2520, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1687, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_283, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_281, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1402, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1110, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1285, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1217, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_250 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(1,2),(2,0),(2,1),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_254, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_417, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_251 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,0),(2,1),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_449, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_257, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_420, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_252 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(3,0),(3,1),(4,1),(4,3)]
    [⟨(4,-2), fromEight Layer8.r8_2252, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_449, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_450, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_421, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_253 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(2,1),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_450, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_426, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_254 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(2,2),(3,0),(3,1),(4,1)]
    [⟨(6,4), fromEight Layer8.r8_430, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_449, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_255 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(2,3),(3,0),(3,1),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_2253, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_435, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_450, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_256 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,2),(3,2),(3,3),(4,2)]
    [⟨(4,6), fromEight Layer8.r8_402, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_288, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1263, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_451, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_420, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_257 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,3),(3,0),(3,3),(3,4),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_451, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_403, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2225, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_421, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_258 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_453, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_405, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_290, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_424, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_394, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1690, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_259 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,3),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_454, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_406, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_291, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_426, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_260 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,3),(2,2),(3,2),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_454, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_453, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_292, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_428, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_261 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(2,3),(3,0),(3,3),(3,4),(4,3)]
    [⟨(2,8), fromEight Layer8.r8_451, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_430, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_262 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_455, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_281, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1711, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_263 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_456, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_439, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_395, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_264 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,-4), fromEight Layer8.r8_1169, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_455, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_456, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_453, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_294, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_441, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_396, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1932, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_265 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,4),(3,0),(3,2),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_450, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_266 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,1),(2,3),(3,0),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_458, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_457, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_267 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,1),(3,1),(3,3),(4,0),(5,2)]
    [] (by decide +kernel)

def r7_268 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,1),(4,0),(4,4),(5,2)]
    [⟨(0,0), fromEight Layer8.r8_460, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_353, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_269 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,1),(2,3),(3,0),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_461, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_457, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_354, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_270 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,3),(3,0),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_458, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_461, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_548, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_271 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(3,0),(3,1),(3,3),(3,5),(4,2)]
    [⟨(2,6), fromEight Layer8.r8_359, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_377, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_272 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,1),(2,3),(3,0),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_464, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_457, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_462, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_378, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_360, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_273 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,3),(2,1),(2,3),(3,0),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_467, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_445, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_366, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_274 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,5),(2,3),(3,4),(4,1)]
    [⟨(4,4), fromEight Layer8.r8_379, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_275 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,0),(2,2),(3,3),(4,0),(5,2)]
    [⟨(0,4), fromEight Layer8.r8_468, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2097, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_465, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_276 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,4), fromEight Layer8.r8_470, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2207, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_381, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_469, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1693, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_289, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_277 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,2),(2,3),(3,3),(4,0),(4,2)]
    [⟨(4,8), fromEight Layer8.r8_281, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_469, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_278 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(2,3),(3,3),(4,0),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_471, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_92, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_293, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_470, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_382, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1695, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_279 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,3),(3,0),(3,3),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_295, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1697, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_2302, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_472, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_383, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_476, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_473, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_258, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2205, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_475, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1663, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_474, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2239, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_280 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(-2,0), fromEight Layer8.r8_255, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_39, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_483, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_478, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_480, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_481, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_482, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2195, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_472, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_477, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_479, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_917, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_259, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_384, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_469, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_371, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1532, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_296, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1934, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1901, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2341, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_893, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2415, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1195, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_281 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(2,1),(2,2),(4,3)]
    [⟨(-2,2), fromEight Layer8.r8_2432, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2209, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1698, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_385, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_473, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_484, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_297, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_485, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2228, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_477, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_486, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_487, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_282 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1571, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_488, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_489, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_474, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_484, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_478, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_260, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_386, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1664, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1526, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1607, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2342, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_782, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r7_283 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(1,4),(2,3),(3,0),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_298, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1699, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_479, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_387, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2211, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_490, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_284 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(-4,0), fromEight Layer8.r8_1304, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1927, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_820, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_147, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1925, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_971, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1568, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_494, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_37, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_400, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1808, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_492, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1553, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_488, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_491, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_493, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1834, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_475, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_485, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_490, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2522, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1386, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1970, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_480, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_869, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_261, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_388, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_470, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1665, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2131, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2433, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1935, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2634, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1997, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2343, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_895, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_280, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2576, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_285 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1556, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_496, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_489, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_491, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_495, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_476, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_486, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_481, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_911, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_389, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1534, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_300, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2344, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_896, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_286 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,3),(3,0),(3,4),(4,2)]
    [⟨(-2,8), fromEight Layer8.r8_619, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_390, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2210, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_492, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_287 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1543, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_497, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_493, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_495, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_487, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_482, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_918, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_391, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_112, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_301, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_897, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1193, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_288 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_494, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_496, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_497, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_483, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_393, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1535, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_208, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_289 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,4),(2,1),(3,0),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_498, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2204, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_474, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_290 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,2),(0,4),(1,1),(2,0),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_498, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_262, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_475, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_291 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(3,1),(3,3),(4,0),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_477, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_499, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_292 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(1,3),(2,3),(3,1)]
    [⟨(0,6), fromEight Layer8.r8_1528, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_478, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_499, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_501, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_500, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r7_293 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(1,3),(2,1),(3,1)]
    [⟨(0,6), fromEight Layer8.r8_1537, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_481, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_501, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_294 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,2),(3,4),(4,1),(4,3)]
    [⟨(2,8), fromEight Layer8.r8_499, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_502, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_484, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2206, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_295 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,0),(2,1),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1616, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_504, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1983, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_503, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_498, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_502, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_488, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_500, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1527, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_296 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,1),(1,2),(2,0),(2,2),(3,0)]
    [⟨(0,4), fromEight Layer8.r8_1529, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_501, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_489, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_503, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_505, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_297 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,0),(2,1),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_506, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_503, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_491, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1536, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_298 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,1),(3,1),(3,2)]
    [⟨(4,4), fromEight Layer8.r8_493, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_299 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(3,0),(3,2),(3,3),(3,4)]
    [⟨(-2,8), fromEight Layer8.r8_1704, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_508, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_475, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1667, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_507, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2247, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_300 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,2),(3,0),(4,3)]
    [⟨(0,-2), fromEight Layer8.r8_1701, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_477, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_510, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_302, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_511, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_512, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_301 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_513, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_510, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_478, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1565, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_786, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_302 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_43, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_513, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_514, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_515, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_511, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_480, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_945, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_394, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_357, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_303, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1895, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_901, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_303 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_514, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_482, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_481, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_304, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_304 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_515, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_482, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_512, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_482, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_902, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_305, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_902, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1225, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_305 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,4),(2,1),(2,2),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_484, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_516, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_510, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_306 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,2),(2,3),(4,3)]
    [⟨(0,-2), fromEight Layer8.r8_1705, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_485, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_516, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2243, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_511, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_517, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_518, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_307 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(2,1),(2,2),(4,1),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_487, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_518, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_512, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_519, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_308 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1584, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_505, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1575, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_520, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_521, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_507, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_516, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_488, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_513, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_166, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1668, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1549, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1999, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_696, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r7_309 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(1,4),(3,0),(3,2),(3,4)]
    [⟨(-2,0), fromEight Layer8.r8_1719, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1706, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_522, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_490, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2201, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_310 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1577, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_524, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_520, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_523, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_517, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_491, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_514, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_936, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_395, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1025, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_306, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1759, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_907, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r7_311 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,2),(3,1),(3,2)]
    [⟨(-4,0), fromEight Layer8.r8_1309, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_87, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1910, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_169, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_270, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1776, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_220, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1548, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_525, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_49, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_534, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1820, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_674, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_521, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_523, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2217, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_508, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_518, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_522, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1961, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2199, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1869, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_493, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_515, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_943, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_944, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_263, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_396, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_471, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_2375, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_557, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_101, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_307, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2205, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2062, ⟨1,1,-4,4,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1936, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_15, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_590, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1874, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_908, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_311, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2232, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2209, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_312 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1585, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1574, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_505, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_524, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_525, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_494, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_673, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1056, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1551, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_856, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_186, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_313 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(1,3),(2,0),(2,2),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_523, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_495, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_482, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_308, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_314 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,3),(2,0),(2,2),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_525, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_519, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_497, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1598, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_203, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_315 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(3,0),(4,2),(4,6)]
    [⟨(0,0), fromEight Layer8.r8_2126, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_526, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_509, ⟨0,1,12,0,false,2⟩⟩] (by decide +kernel)

def r7_316 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(2,6), fromEight Layer8.r8_527, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_397, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_317 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,2),(3,1),(3,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_529, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_469, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2269, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_528, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_532, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_398, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_530, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_533, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2671, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1696, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_279, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2717, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_318 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_399, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_530, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_288, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_319 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_470, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_534, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_400, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_535, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_292, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_320 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,2),(2,4),(3,1),(3,2)]
    [⟨(0,4), fromEight Layer8.r8_535, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_536, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_401, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_533, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_290, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_321 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(1,3),(2,0),(3,1),(3,2)]
    [⟨(4,4), fromEight Layer8.r8_527, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_322 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(3,1),(3,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_537, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_532, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_323 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,2),(2,3),(3,0),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_538, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_284, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_324 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(2,2),(2,3),(3,0),(3,3),(4,2)]
    [] (by decide +kernel)

def r7_325 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,2),(2,3),(3,0),(3,3),(4,2)]
    [⟨(2,6), fromEight Layer8.r8_538, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_527, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_326 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,2),(2,3),(3,3),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_540, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_282, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_539, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_528, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_402, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_327 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,3),(2,4),(3,0),(3,4),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_541, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_539, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2161, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_529, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_403, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_328 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,2),(2,3),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_542, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1285, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_540, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_280, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_530, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_404, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_329 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_544, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_543, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_286, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_531, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_405, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_330 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,3),(2,2),(2,3),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_545, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_542, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_543, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_285, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_541, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_538, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_532, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_406, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_331 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,3),(2,2),(2,3),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_545, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_544, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_283, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_533, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_332 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_546, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_543, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_534, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_333 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_546, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_544, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_294, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_535, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_471, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_334 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(1,4),(2,4),(3,0),(3,4),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_541, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_537, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_335 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,5),(2,3),(3,4),(4,1),(4,3)]
    [⟨(4,2), fromEight Layer8.r8_235, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_408, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_336 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,3),(2,0),(2,1),(3,2),(4,0)]
    [⟨(2,2), fromEight Layer8.r8_370, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_236, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_337 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(3,2),(3,4),(4,1),(4,3),(5,3)]
    [⟨(4,4), fromEight Layer8.r8_412, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_88, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_338 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(1,4),(2,1),(3,3)]
    [⟨(0,2), fromEight Layer8.r8_547, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_462, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_339 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(1,4),(2,0),(2,3),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_464, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_415, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_549, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_815, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_571, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_340 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(2,3),(2,4),(3,2),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_549, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_550, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_341 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(1,4),(2,3),(3,0),(3,3)]
    [⟨(-2,4), fromEight Layer8.r8_309, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_416, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_551, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_552, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_472, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_342 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,2),(2,3),(3,0),(3,3)]
    [⟨(0,2), fromEight Layer8.r8_551, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_417, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_473, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_343 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,3),(3,0),(3,2),(3,3)]
    [⟨(-2,4), fromEight Layer8.r8_310, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_556, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_552, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_558, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_418, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_557, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_264, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2258, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_475, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1663, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_555, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_344 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,1),(2,3),(3,0),(3,3)]
    [⟨(0,2), fromEight Layer8.r8_553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_527, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_419, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2259, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_557, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_476, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_345 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(4,3)]
    [⟨(-2,0), fromEight Layer8.r8_2672, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2271, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1708, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_477, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2719, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2297, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_420, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_551, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_559, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1278, ⟨-1,1,14,2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1286, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2395, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_311, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_528, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_562, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1287, ⟨-1,1,14,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_563, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_815, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,-2), fromEight Layer8.r8_1509, ⟨0,1,2,0,true,2⟩⟩] (by decide +kernel)

def r7_346 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(-4,2), fromEight Layer8.r8_73, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1906, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_497, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1544, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_565, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_500, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_689, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_690, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_559, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_564, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_704, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_478, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_265, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_421, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_529, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_370, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1593, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1560, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2366, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2346, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_792, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_462, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2364, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_793, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_347 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_304, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_568, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_917, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_422, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_296, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_911, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_348 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(1,4),(2,3),(3,0)]
    [⟨(-2,4), fromEight Layer8.r8_311, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_530, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2673, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_572, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_423, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_560, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_479, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_571, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_564, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_349 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,-2), fromEight Layer8.r8_40, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_496, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1558, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_960, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1855, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_565, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_574, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_745, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_552, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_561, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_569, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_480, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_304, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_266, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_424, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_531, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_356, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1602, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2347, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_912, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1885, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_540, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_350 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,3),(1,2),(1,4),(2,3),(3,0)]
    [⟨(-2,4), fromEight Layer8.r8_309, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_425, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_575, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_351 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(-2,-4), fromEight Layer8.r8_0, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_252, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1929, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_397, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_35, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_494, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_973, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1928, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_576, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_578, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_579, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_802, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1828, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_566, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1567, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_818, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_553, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_562, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_570, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_575, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_660, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_659, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_481, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_267, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_426, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_532, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_230, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1604, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_313, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1970, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_222, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1937, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2298, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2348, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_914, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2357, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1741, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1079, ⟨-1,0,10,4,false,2⟩⟩] (by decide +kernel)

def r7_352 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(1,4),(2,3),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_833, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_571, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_427, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_576, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_353 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,-2), fromEight Layer8.r8_500, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_574, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_563, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_572, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_482, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_568, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_428, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_533, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_312, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1886, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_915, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1890, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_354 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(4,3)]
    [⟨(-2,4), fromEight Layer8.r8_2263, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_484, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_430, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_580, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_559, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_581, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_355 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,1),(4,3)]
    [⟨(2,2), fromEight Layer8.r8_431, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_582, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_583, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_356 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_485, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_432, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_554, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_580, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_314, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_582, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_584, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_585, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_357 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(4,1),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_487, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_433, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_315, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_563, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_586, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_358 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1572, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_506, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_588, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_555, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_580, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_488, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_565, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_268, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_434, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1664, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1592, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1969, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2349, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_359 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_524, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_589, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_684, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_581, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_489, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_435, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1594, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1985, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2350, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_360 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(1,4),(2,3),(3,0),(3,2)]
    [⟨(-2,0), fromEight Layer8.r8_302, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_316, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_592, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_436, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_590, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_582, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_269, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_490, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_591, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_361 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(1,4),(2,1),(2,3),(3,0)]
    [⟨(-2,4), fromEight Layer8.r8_317, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_593, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_437, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_583, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_590, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_362 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(1,4),(2,3),(3,0),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_319, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_596, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_438, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_595, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_556, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2522, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_363 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]
    [⟨(-2,-4), fromEight Layer8.r8_1922, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_826, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_158, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_952, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1561, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_601, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1563, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_957, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1918, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_597, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_599, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_600, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1525, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_587, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_598, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1532, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_736, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_557, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_584, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_590, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_595, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_748, ⟨0,1,6,0,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1590, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_491, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_296, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_270, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_439, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_534, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1023, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1603, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_320, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_31, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_248, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1938, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1755, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2351, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_920, ⟨-1,0,8,2,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1859, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_404, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_364 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,3),(3,0),(3,2),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_725, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_602, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_591, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_440, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_597, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_492, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_365 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(2,1),(3,0),(3,1)]
    [⟨(-2,-4), fromEight Layer8.r8_1907, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_816, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_153, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_161, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_828, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_219, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1545, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_524, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_963, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1920, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_602, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_603, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_672, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_588, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_598, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1537, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_746, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_558, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_585, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_592, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_596, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2198, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1868, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_493, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_574, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_303, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_122, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_271, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_441, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_535, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_548, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_554, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_99, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_44, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_258, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1939, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_583, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1872, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_921, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_530, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2218, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_366 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(1,0),(2,0),(2,1),(3,0),(3,1)]
    [⟨(2,-2), fromEight Layer8.r8_506, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_601, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_524, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_494, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_496, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_443, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1581, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_367 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(2,0),(2,1),(3,0),(3,1)]
    [⟨(0,-2), fromEight Layer8.r8_1541, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_506, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_589, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_598, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_586, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_593, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_495, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_568, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_446, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_536, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_63, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_322, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_923, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_368 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(1,2),(2,0),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_604, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_551, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_369 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,4),(2,1),(3,0),(4,1),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_604, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_605, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_370 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(2,0),(3,1),(3,3),(3,4)]
    [] (by decide +kernel)

def r7_371 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(1,3),(2,0),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_605, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_553, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_372 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,4),(2,1),(2,3),(3,0),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_606, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2257, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_605, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_373 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,1),(1,3),(2,0),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_606, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_557, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_374 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(1,3),(2,0),(3,1),(3,4)]
    [] (by decide +kernel)

def r7_375 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,2),(3,0),(3,2),(3,4),(4,3)]
    [⟨(-6,4), fromEight Layer8.r8_2535, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1341, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_82, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_218, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1340, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1288, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1802, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_519, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_608, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1289, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_1084, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_607, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_559, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2244, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2698, ⟨1,0,0,14,true,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1279, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_604, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_449, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_377, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_378, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1282, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_499, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_408, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2264, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2674, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_1430, ⟨-1,0,10,12,false,2⟩⟩,
     ⟨(12,-2), fromEight Layer8.r8_1383, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2704, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_376 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,3),(2,1),(3,1),(3,3),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_609, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_562, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_608, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_377 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(3,0),(3,3),(4,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_610, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_564, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_378 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,1),(2,3),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_611, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_607, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_500, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_565, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1595, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_379 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,3),(3,1)]
    [⟨(-4,2), fromEight Layer8.r8_715, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2432, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2363, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_360, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_714, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2352, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2297, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_359, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1940, ⟨1,-1,4,10,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2623, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1889, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1576, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1597, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_236, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1777, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_537, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_450, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_272, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_235, ⟨1,-1,6,10,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2359, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_566, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_501, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_677, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_678, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1960, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_610, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_608, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_605, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_693, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_692, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_513, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_611, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1867, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_221, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_614, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_613, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_612, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1780, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1550, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_525, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_48, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_527, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_1803, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1911, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_170, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_269, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_5, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_86, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_380 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,4),(2,1),(3,0),(4,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_612, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_381 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,1),(1,3),(2,2),(3,2)]
    [⟨(-2,2), fromEight Layer8.r8_2359, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_567, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2359, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_382 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(2,3),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_610, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_570, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_383 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,1),(3,0),(3,3),(4,1),(4,3)]
    [⟨(6,4), fromEight Layer8.r8_571, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_384 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,0),(2,2),(3,0),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_524, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1579, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_611, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_615, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_609, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1605, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_385 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(3,1),(3,3),(3,4)]
    [⟨(-2,2), fromEight Layer8.r8_1960, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_575, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_386 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,1),(2,3),(3,0),(4,1),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_612, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_576, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_387 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_577, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1583, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_615, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_513, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_505, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r7_388 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,1),(1,3),(2,0),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_613, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_578, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_389 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(1,4),(2,0),(3,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_614, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_579, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_390 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,2),(1,4),(2,0),(3,3),(6,2)]
    [⟨(-2,2), fromEight Layer8.r8_2684, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_616, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_391 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,2),(3,0),(3,2),(3,4),(4,3)]
    [⟨(2,8), fromEight Layer8.r8_608, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_617, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_581, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2265, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_392 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,1),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_494, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_606, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_617, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_503, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_611, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1596, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_393 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(2,0),(3,0),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_496, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_598, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_615, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_394 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,4),(2,0),(2,2),(3,3),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_618, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_246, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_548, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2375, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_395 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(2,2),(2,5),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2106, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_619, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_620, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_374, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_460, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_396 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(2,0),(2,3),(2,5),(3,2),(4,5)]
    [⟨(0,6), fromEight Layer8.r8_468, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_835, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_466, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_397 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,3),(2,5),(3,2),(4,3),(4,5)]
    [⟨(6,8), fromEight Layer8.r8_621, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_620, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_398 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(1,4),(3,0),(3,3),(4,3)]
    [] (by decide +kernel)

def r7_399 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,3),(1,2),(1,4),(3,0),(3,3)]
    [] (by decide +kernel)

def r7_400 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(1,4),(2,1),(3,0),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_538, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_622, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_553, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_401 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(1,4),(3,0),(3,2),(3,3)]
    [⟨(4,6), fromEight Layer8.r8_556, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_402 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,1),(3,0),(3,2),(3,3)]
    [⟨(2,0), fromEight Layer8.r8_623, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_557, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_403 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,4),(3,0),(3,2),(3,3)]
    [⟨(-2,4), fromEight Layer8.r8_325, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_623, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_558, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_508, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_404 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(4,0),(4,2),(4,4),(5,3),(6,2),(6,3)]
    [⟨(4,4), fromEight Layer8.r8_624, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_509, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_326, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_405 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,4),(2,1),(2,2),(3,0),(4,3)]
    [⟨(-6,4), fromEight Layer8.r8_2701, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_348, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1350, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_1433, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_2675, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_347, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1432, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_510, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1283, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_412, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_451, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_559, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1280, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2706, ⟨-1,0,8,6,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2233, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_539, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_626, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_1083, ⟨0,1,14,0,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1291, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_625, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_627, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1801, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1290, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_499, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_238, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_77, ⟨0,-1,12,10,true,2⟩⟩,
     ⟨(12,-2), fromEight Layer8.r8_1410, ⟨0,-1,2,12,false,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2538, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_406 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(3,0),(3,1),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_625, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_540, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_628, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_407 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(2,3),(3,0),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_511, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_626, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_318, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_629, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_630, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_408 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(3,0),(3,2),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_562, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_627, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_317, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_629, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_628, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_631, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_409 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(3,0),(4,1),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_512, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_563, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_499, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_316, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_630, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_631, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_410 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(1,4),(3,0),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_625, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_564, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_411 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_632, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_501, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_626, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_513, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_565, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1564, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_412 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,2),(2,3),(3,1),(3,2)]
    [⟨(0,6), fromEight Layer8.r8_1608, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_632, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_478, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_781, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_627, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_541, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1606, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1555, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_413 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(1,4),(3,0),(3,1),(4,3)]
    [] (by decide +kernel)

def r7_414 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_633, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_634, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_945, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_304, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_301, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_925, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_415 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_633, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_635, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_300, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_416 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(0,6), fromEight Layer8.r8_1068, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_634, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_635, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_902, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_568, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_299, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_926, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2007, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_417 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(1,4),(3,0),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_315, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_637, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_636, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_569, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_418 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(1,4),(2,1),(3,0)]
    [⟨(0,4), fromEight Layer8.r8_542, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_638, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_628, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_636, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_419 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(3,0)]
    [⟨(-2,4), fromEight Layer8.r8_314, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_638, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_572, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_637, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_420 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,-2), fromEight Layer8.r8_42, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_506, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1612, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_632, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_640, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_629, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_636, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_514, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_633, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_452, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_543, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_322, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_927, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r7_421 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(-2,0), fromEight Layer8.r8_139, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_847, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_29, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_505, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1579, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1053, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_136, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_501, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_640, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1377, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_630, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_637, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_639, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_515, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_574, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_634, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_453, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_544, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_264, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_321, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_473, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_928, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_560, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_422 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,3),(1,0),(1,2),(1,4),(3,0)]
    [⟨(-2,4), fromEight Layer8.r8_310, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_641, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_639, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_423 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,-2), fromEight Layer8.r8_27, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_504, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1563, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1067, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_642, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_478, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_640, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1967, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1763, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_622, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_631, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_638, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_641, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_482, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_635, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_454, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_545, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_320, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1982, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_980, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_923, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2349, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1746, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_424 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(4,4),(5,1),(5,2),(6,0),(6,1)]
    [⟨(4,-4), fromEight Layer8.r8_643, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2683, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_425 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(2,3),(3,2),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_517, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_584, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_629, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_644, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_426 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(2,3),(4,1),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_518, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_327, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_630, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_644, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_427 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,2),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_496, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_645, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_520, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_632, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_428 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,3),(2,2),(3,1),(3,2)]
    [⟨(-2,2), fromEight Layer8.r8_180, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_645, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_521, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_588, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_501, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1973, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_429 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,2),(2,4),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_646, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2275, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_302, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1719, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_430 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,1),(2,3),(3,0),(3,1)]
    [⟨(0,-2), fromEight Layer8.r8_1899, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1608, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_647, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_936, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_296, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_633, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_308, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_929, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_431 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1)]
    [⟨(-2,0), fromEight Layer8.r8_336, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_852, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1892, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1574, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1550, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1058, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2569, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_647, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1378, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_646, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_943, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_303, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_634, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_455, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2258, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_307, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_476, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_317, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_930, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_569, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2231, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_432 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(2,1),(2,3),(3,0),(3,1)]
    [⟨(0,6), fromEight Layer8.r8_1069, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_647, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_568, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_635, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_306, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_433 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(1,4),(2,1),(3,0),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_636, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_648, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_590, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_434 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(1,2),(1,4),(3,0),(3,2)]
    [⟨(-2,0), fromEight Layer8.r8_646, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_327, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_637, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_648, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_592, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_522, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_435 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(1,2),(1,4),(3,0),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_325, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_639, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_649, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_596, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1961, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_436 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,2),(2,1),(3,0),(3,1)]
    [⟨(-2,-4), fromEight Layer8.r8_1908, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_178, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_854, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_217, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1547, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_494, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1570, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1055, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2301, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_650, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_651, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_656, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_645, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1972, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1363, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_623, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_644, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_648, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_649, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2130, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1830, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_523, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_598, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_640, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_647, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1129, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_273, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_456, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_546, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_618, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_418, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_54, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_328, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_50, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_383, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1941, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_437, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1848, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_888, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1846, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_423, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2171, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_437 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_650, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_599, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_443, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_438 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(4,0),(4,2),(5,1),(6,0),(6,1)]
    [⟨(8,-4), fromEight Layer8.r8_624, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_330, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_439 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(1,4),(3,0),(3,1),(3,4),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_652, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_605, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_440 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,4),(2,1),(2,2),(3,0),(4,3)]
    [⟨(-6,4), fromEight Layer8.r8_2702, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2515, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_351, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1357, ⟨0,1,10,4,false,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_1412, ⟨1,0,2,4,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_350, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1411, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1281, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_239, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_510, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_627, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1292, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2539, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2275, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_608, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2273, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2656, ⟨0,-1,14,8,true,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_1284, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_655, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_654, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_652, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_233, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1293, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1187, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_519, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1804, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_1327, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(12,-2), fromEight Layer8.r8_93, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_1085, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_441 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,4),(2,1),(2,2),(3,0)]
    [⟨(2,4), fromEight Layer8.r8_631, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_510, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_442 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,0),(2,2),(2,3),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_611, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_497, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_654, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_632, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_443 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(1,4),(3,0),(3,4),(4,3)]
    [⟨(4,4), fromEight Layer8.r8_655, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_613, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_444 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(1,4),(3,0),(3,4),(4,3)]
    [⟨(6,4), fromEight Layer8.r8_614, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_445 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,2),(1,3),(2,1),(2,2)]
    [⟨(0,2), fromEight Layer8.r8_615, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_640, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1558, ⟨0,-1,0,4,false,2⟩⟩] (by decide +kernel)

def r7_446 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,3),(2,1),(2,2),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_568, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_514, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_657, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1316, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_480, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_589, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_62, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_447 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(1,4),(2,1),(2,2),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_658, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_130, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_448 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1974, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_488, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_335, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1982, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_589, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_150, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1319, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1323, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1609, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_662, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_588, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1977, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_503, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_449 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1361, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_131, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_980, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1320, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_663, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_664, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_450 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(2,0),(2,1),(2,2),(3,0)]
    [⟨(0,2), fromEight Layer8.r8_520, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_662, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_645, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_489, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1975, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_451 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,0),(3,1),(3,2),(4,0)]
    [⟨(2,2), fromEight Layer8.r8_665, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_177, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_663, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_656, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_132, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1362, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_452 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0)]
    [⟨(-4,4), fromEight Layer8.r8_2427, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2337, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1742, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(0,-6), fromEight Layer8.r8_2426, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1739, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1967, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_587, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1984, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1021, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1949, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_1061, ⟨-1,1,8,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1037, ⟨-1,1,6,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_361, ⟨-1,1,6,0,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2341, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1454, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_662, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1589, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,-3), fromEight Layer8.r8_2636, ⟨-1,1,6,0,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_1326, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1324, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1321, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_893, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_657, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1591, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_1050, ⟨1,-1,0,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_983, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_336, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_2189, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1850, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_635, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_491, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1981, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1024, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2628, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_896, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2347, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1754, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2304, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2444, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_453 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,1),(2,3),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_133, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_666, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_669, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_454 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,1),(2,3),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_70, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_667, ⟨-1,0,10,6,false,2⟩⟩] (by decide +kernel)

def r7_455 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,1),(3,0),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_134, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_664, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_669, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_670, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_456 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,1),(3,0),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_71, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_671, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_457 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(3,1),(3,2)]
    [⟨(-2,0), fromEight Layer8.r8_841, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_182, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2584, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_673, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_675, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_656, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2569, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_136, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_672, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_674, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1365, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_558, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_458 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,3),(2,1),(2,2),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_657, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_588, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_588, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_459 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_658, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_676, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1377, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_672, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_460 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(1,4),(2,1),(3,1)]
    [⟨(-2,4), fromEight Layer8.r8_2333, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_659, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_677, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_673, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_461 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(1,5),(2,1),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_660, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_678, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_462 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,3),(3,1)]
    [⟨(-2,4), fromEight Layer8.r8_2355, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_677, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_679, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_661, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2570, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_676, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1378, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_674, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_463 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,4),(2,1),(2,3),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_677, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_464 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,5),(2,1),(2,3),(3,1)]
    [⟨(-2,8), fromEight Layer8.r8_680, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_678, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1327, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_7, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_465 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,4),(2,1),(2,3),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_679, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_466 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(2,3),(3,1),(3,2),(4,0)]
    [⟨(2,2), fromEight Layer8.r8_683, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_924, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_681, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1359, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_467 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,1),(2,2),(3,1),(3,2),(4,0)]
    [⟨(0,4), fromEight Layer8.r8_1512, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1674, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_687, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_685, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1353, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1347, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_151, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_684, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_681, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_1345, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1338, ⟨-1,-1,8,10,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1334, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_672, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_663, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_981, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_341, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_811, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_137, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1367, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1726, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2571, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_468 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0)]
    [⟨(2,2), fromEight Layer8.r8_691, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_688, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_685, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_682, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1335, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_664, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1368, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_469 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,1),(2,2),(3,1),(3,2),(4,0)]
    [⟨(2,4), fromEight Layer8.r8_691, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_689, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1336, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_982, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1369, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_470 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,1),(2,3),(3,2),(3,3),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_692, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_183, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_684, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_673, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1372, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_471 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,0),(2,2),(3,1),(3,2),(4,0)]
    [⟨(2,2), fromEight Layer8.r8_695, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_129, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_685, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1371, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_472 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,2),(3,1),(3,2),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2314, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2000, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2549, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2661, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(0,-8), fromEight Layer8.r8_836, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_1912, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_185, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1463, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2632, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1693, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2681, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_1310, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_697, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_696, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_695, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1326, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2510, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1349, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1348, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_110, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_167, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_692, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_683, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1405, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_1346, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1339, ⟨-1,-1,8,10,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1337, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1328, ⟨-1,1,10,0,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_83, ⟨0,1,6,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_674, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_665, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_983, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_984, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_342, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(8,-8), fromEight Layer8.r8_509, ⟨0,1,8,0,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_245, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_196, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_139, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1373, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1698, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(9,3), fromEight Layer8.r8_1903, ⟨1,-1,0,12,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2270, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2573, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2672, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2622, ⟨0,-1,4,12,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2328, ⟨0,-1,4,12,true,2⟩⟩] (by decide +kernel)

def r7_473 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,3),(3,2),(3,3),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_697, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_184, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_687, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_675, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_650, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_474 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,3),(3,2),(3,3),(4,1)]
    [⟨(2,6), fromEight Layer8.r8_698, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_692, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_689, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1340, ⟨-1,-1,6,12,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1376, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_475 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,3),(4,2),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_699, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_411, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_693, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_690, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1341, ⟨-1,-1,8,14,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2039, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_476 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,1),(3,1),(3,2),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_700, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_676, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_668, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_477 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(2,2),(3,2),(3,3),(4,1)]
    [⟨(4,6), fromEight Layer8.r8_688, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_669, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_478 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,0),(2,1),(3,2),(3,3),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_701, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_692, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1343, ⟨-1,-1,6,12,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_677, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_479 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,1),(4,2),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_702, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_413, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_693, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1344, ⟨-1,-1,8,14,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_678, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_480 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(3,2),(3,3),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_703, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1880, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_701, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_700, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_697, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_679, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_481 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,0),(3,2),(3,3),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_701, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_482 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,2),(1,5),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_102, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1352, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_660, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_704, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_483 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(1,5),(2,3),(3,1)]
    [⟨(-2,8), fromEight Layer8.r8_705, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_103, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_704, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1350, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_3, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_484 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,4),(2,1),(2,3),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_80, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_80, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_706, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_485 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,4),(2,1),(3,2),(5,2)]
    [⟨(-2,4), fromEight Layer8.r8_1077, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_706, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_707, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_709, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_486 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(2,3),(3,0),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_85, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_711, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_713, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_487 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(2,3),(3,1),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_86, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1354, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_711, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_715, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_412, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_716, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_488 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(2,3),(3,2),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_87, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_706, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_710, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_713, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_715, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_717, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_489 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,0),(3,1),(5,2)]
    [⟨(3,3), fromEight Layer8.r8_1356, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_711, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_720, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_350, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_721, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_490 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,0),(3,2),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_712, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_491 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,0),(3,2),(5,2)]
    [⟨(-2,4), fromEight Layer8.r8_1078, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2116, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1348, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_709, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_713, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_720, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_722, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_359, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2062, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_492 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,0),(3,4),(5,2)]
    [⟨(-2,8), fromEight Layer8.r8_2120, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_722, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_493 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,1),(3,2),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_714, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_494 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,1),(3,2),(5,2)]
    [⟨(3,3), fromEight Layer8.r8_1357, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_715, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_720, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_723, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_377, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_724, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_495 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,2),(3,4),(5,2)]
    [⟨(-2,8), fromEight Layer8.r8_2407, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_707, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_717, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_722, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_723, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_725, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_496 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,3),(3,1),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_200, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_726, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_674, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_623, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_497 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,0),(2,2),(2,5),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_2051, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_727, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_498 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(1,4),(2,3),(3,1)]
    [⟨(-2,4), fromEight Layer8.r8_2332, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_728, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_677, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_499 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(1,5),(2,3),(3,1)]
    [⟨(-2,8), fromEight Layer8.r8_730, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_729, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_704, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1383, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_678, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_6, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_500 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(1,4),(2,3),(3,1)]
    [⟨(-2,4), fromEight Layer8.r8_1865, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_728, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_731, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_679, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_726, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_622, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_501 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,3),(4,4)]
    [⟨(-2,2), fromEight Layer8.r8_2612, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_1384, ⟨-1,-1,4,16,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_732, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_733, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_502 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,0),(2,2),(2,5),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_620, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_707, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_503 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(0,-4), fromEight Layer8.r8_1034, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_743, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_734, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_740, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_741, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_742, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_744, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1489, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1490, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_247, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_735, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_739, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,-1), fromEight Layer8.r8_509, ⟨1,-1,4,12,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1401, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1488, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1723, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1949, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(9,1), fromEight Layer8.r8_836, ⟨-1,1,8,-4,true,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2676, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2427, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2144, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_2599, ⟨0,-1,4,12,true,2⟩⟩] (by decide +kernel)

def r7_504 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,0),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_739, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_745, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_746, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_736, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1402, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2143, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_505 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,3),(3,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_742, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_738, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1404, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2145, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_506 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,3),(4,2),(4,3),(4,4)]
    [⟨(4,8), fromEight Layer8.r8_747, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_243, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_734, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1709, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2150, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2601, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_507 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,4),(3,3),(4,2),(4,3),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_747, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2151, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_508 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(4,0),(4,1),(4,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_750, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2140, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_509 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,1),(4,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_751, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2139, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_510 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(3,1),(4,0),(4,1),(4,2),(4,4)]
    [⟨(4,0), fromEight Layer8.r8_750, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_752, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_749, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_751, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2141, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1617, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_511 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(3,2),(4,0),(4,1),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_754, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_755, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_756, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_258, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_735, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_753, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1407, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1491, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1724, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2148, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

end Triangles16.Cert.Trail
