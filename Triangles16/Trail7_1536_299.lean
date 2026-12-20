import Triangles16.Layer8
import Triangles16.TrailBridge

-- 由 src/trail_proof.py 生成，行号从零开始。
namespace Triangles16.Cert.Trail
open Finset Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

example : test (goal := Finish) (cuts := [17, 23, 30, 40])
    12 [(0,4),(1,0),(3,0),(3,2),(4,1),(5,0),(5,1)] [⟨(10,4), fromEight Layer8.r8_2293, ⟨1,0,0,0,false,2⟩⟩] = false := by decide +kernel

def r7_1536 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(3,0),(3,2),(4,1),(5,0),(5,1)]
    [⟨(6,-4), fromEight Layer8.r8_1248, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2293, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1537 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(3,2),(3,3),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_1767, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2007, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1994, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1500, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1538 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(3,1),(4,0),(4,2),(5,2),(6,0)]
    [⟨(4,4), fromEight Layer8.r8_2294, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1250, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2000, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_1539 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,1),(2,2),(3,0),(3,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1905, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2295, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1540 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,1),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_1910, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2611, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2296, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2297, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2298, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1541 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,2),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_1911, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2655, ⟨-1,1,16,4,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_702, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2297, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_412, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1542 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,2),(4,4)]
    [⟨(3,3), fromEight Layer8.r8_2656, ⟨-1,1,16,4,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2297, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_680, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_377, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1543 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,3),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_2298, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_359, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1544 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_2299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1916, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_8, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1545 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,0),(1,2),(2,1),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_2301, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1820, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1920, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2302, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1546 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,0),(2,1),(3,0),(3,1),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_2302, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1547 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,3),(2,2),(4,0),(4,3)]
    [⟨(2,2), fromEight Layer8.r8_2302, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1548 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,-2), fromEight Layer8.r8_1790, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2305, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1923, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2659, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_11, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1549 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_2299, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2305, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2307, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_12, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1550 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,1),(3,0),(3,1),(3,2),(3,4)]
    [⟨(0,2), fromEight Layer8.r8_2307, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_2300, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2306, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2308, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_13, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2459, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_1551 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(2,1),(2,2),(3,0),(3,1),(3,4)]
    [] (by decide +kernel)

def r7_1552 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,1),(2,2),(2,6)]
    [⟨(-4,4), fromEight Layer8.r8_2065, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2314, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1262, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1553 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,3),(2,1),(2,6),(4,2)]
    [⟨(-4,8), fromEight Layer8.r8_2315, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2701, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1554 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,4),(2,5),(3,3),(3,5),(4,6)]
    [⟨(2,14), fromEight Layer8.r8_2700, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2312, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2316, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1555 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,4),(2,1),(3,2),(3,6)]
    [⟨(-2,4), fromEight Layer8.r8_2064, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2317, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1266, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1556 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(2,2),(3,1),(3,3),(4,6)]
    [⟨(-2,2), fromEight Layer8.r8_1410, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1509, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2318, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1557 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,4),(1,5),(2,2),(2,4),(2,6)]
    [⟨(-4,4), fromEight Layer8.r8_2123, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2325, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_1270, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2324, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2008, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1518, ⟨0,-1,12,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2067, ⟨0,-1,12,8,true,2⟩⟩] (by decide +kernel)

def r7_1558 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(3,3),(3,4),(3,5),(4,4),(4,6)]
    [⟨(4,8), fromEight Layer8.r8_2321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2326, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1559 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(1,4),(1,5),(2,4),(2,6),(4,2)]
    [⟨(-4,8), fromEight Layer8.r8_2326, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2322, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1560 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(0,4),(1,5),(2,2),(2,4),(2,6)]
    [⟨(0,12), fromEight Layer8.r8_1275, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2328, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2070, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1561 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,5),(2,2),(2,4),(2,6),(3,2)]
    [⟨(0,12), fromEight Layer8.r8_1276, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2069, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1562 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,4),(3,5),(4,2),(4,4),(4,6)]
    [⟨(4,12), fromEight Layer8.r8_1277, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2071, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1563 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(3,3),(3,5),(4,4),(4,6)]
    [⟨(-2,2), fromEight Layer8.r8_1469, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2329, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1564 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(1,5),(2,1),(2,4),(2,6),(4,2)]
    [⟨(-4,8), fromEight Layer8.r8_2330, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2541, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_1565 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,4),(2,0),(2,1),(2,2),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1446, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2331, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2333, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_209, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1826, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2332, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1566 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(1,4),(2,0),(2,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_141, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2334, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2335, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1567 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(1,4),(2,0),(2,1),(2,2)]
    [⟨(-2,6), fromEight Layer8.r8_547, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1139, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2336, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1888, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_142, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2338, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2422, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2664, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2337, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_849, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1829, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2334, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1568 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,1),(1,4),(2,0),(2,1),(2,2)]
    [⟨(0,0), fromEight Layer8.r8_1140, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_143, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2336, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2339, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1830, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1569 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,1),(1,2),(1,4),(2,0),(2,1)]
    [⟨(0,0), fromEight Layer8.r8_1139, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1887, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2665, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_144, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2336, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2340, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1570 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(1,4),(2,0),(2,1),(2,3)]
    [⟨(0,6), fromEight Layer8.r8_1876, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_147, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2337, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2335, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1571 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,0),(1,1),(1,2),(2,2)]
    [⟨(-2,2), fromEight Layer8.r8_2334, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2341, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_149, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2344, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2666, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2343, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2660, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_846, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1833, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2342, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1176, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_356, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_1572 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,4),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1141, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2341, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1834, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1573 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,0),(1,1),(1,3),(2,2)]
    [⟨(-2,2), fromEight Layer8.r8_2335, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1874, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_153, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2343, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_847, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1154, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_357, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_1574 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,1),(2,4),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1131, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2345, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1836, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1575 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(1,4),(2,0),(2,1),(2,2)]
    [⟨(-4,6), fromEight Layer8.r8_1952, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1825, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2345, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1142, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2336, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1886, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2611, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2671, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2673, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1049, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_155, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2348, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2424, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2668, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2672, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2347, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_208, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2661, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1838, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2341, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2346, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_372, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2331, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1576 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,0),(1,1),(1,2),(2,3)]
    [⟨(-2,4), fromEight Layer8.r8_2346, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_157, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2350, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2669, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2349, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1839, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2342, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_370, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_1577 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,0),(1,1),(1,2),(1,3)]
    [⟨(-2,2), fromEight Layer8.r8_2337, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2347, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1872, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_158, ⟨0,-1,8,2,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2351, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2670, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2662, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1840, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2343, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2349, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_371, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_1578 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,4),(2,0),(2,1),(2,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_464, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_798, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_160, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2346, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2352, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2674, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_203, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1843, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2372, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2332, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1579 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(1,4),(2,0),(2,1),(2,2)]
    [⟨(-2,6), fromEight Layer8.r8_366, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1144, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2339, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_858, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_161, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2348, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_186, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1845, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2352, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2333, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1580 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,4),(1,0),(1,1),(1,2),(2,3)]
    [⟨(-2,4), fromEight Layer8.r8_2352, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2350, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1847, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1581 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(1,4),(2,0),(2,1),(3,3)]
    [⟨(0,2), fromEight Layer8.r8_2340, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_162, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2675, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2346, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_373, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_1582 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(1,4),(2,0),(2,1),(3,3)]
    [⟨(4,4), fromEight Layer8.r8_2352, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1849, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1583 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(2,2),(2,4),(3,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_201, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2678, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2332, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1853, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2379, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1584 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(2,3),(3,0),(3,2),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_2353, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2334, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1855, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_165, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_851, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1585 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(2,4),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_167, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2355, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1880, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1586 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,1),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_852, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_169, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_361, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2335, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2353, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2355, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1894, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2354, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2352, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1873, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_365, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1587 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_170, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2352, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1862, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1588 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,2),(2,3),(3,0),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_2340, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1589 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,0),(2,1),(2,2),(3,1),(4,1)]
    [⟨(2,2), fromEight Layer8.r8_2357, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2342, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1856, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1590 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(2,2),(2,3),(3,2),(4,2)]
    [⟨(6,6), fromEight Layer8.r8_1858, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1591 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(2,3),(3,0),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_2359, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1592 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(3,0),(3,1),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_856, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_185, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_360, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2354, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2357, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2359, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2358, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2339, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1869, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1144, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1593 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(2,0),(2,1),(3,1),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_2338, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2357, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2349, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1594 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,2),(2,3),(3,0),(3,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_2359, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1867, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1595 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(1,2),(2,1),(3,0),(4,2)]
    [⟨(0,2), fromEight Layer8.r8_2361, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2362, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2360, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1596 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,1),(2,1),(2,3),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_796, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2362, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1942, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2693, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2040, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1597 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,1),(2,3),(3,0),(3,2),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_716, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2363, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2695, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_413, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_5, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1598 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,1),(2,3),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_799, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_2362, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2364, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2698, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2363, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_411, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1599 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,3),(3,0),(3,2),(4,2),(4,3)]
    [⟨(-2,4), fromEight Layer8.r8_115, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2699, ⟨-1,1,14,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2365, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_380, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_4, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1600 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_705, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2366, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2701, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_376, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2365, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1601 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,3),(3,0),(3,2),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_724, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2363, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2702, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_410, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1602 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,3),(1,4),(2,2),(2,4),(4,3)]
    [⟨(0,4), fromEight Layer8.r8_2367, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2127, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1603 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,2),(3,3),(4,0),(4,2),(4,4)]
    [⟨(4,0), fromEight Layer8.r8_2369, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1943, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2368, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_809, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1604 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(2,3),(3,0),(3,3),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_730, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2371, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2372, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2704, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2297, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2366, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_375, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_1605 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(2,3),(3,0),(4,2),(4,4)]
    [⟨(-2,4), fromEight Layer8.r8_2063, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2374, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2705, ⟨-1,1,16,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_239, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_1606 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(2,4),(3,0),(4,2),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_2375, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2374, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2645, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2370, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_221, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1074, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1607 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,2),(2,3),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_807, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2376, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2364, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2706, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_409, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1608 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,2),(2,3),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_724, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2378, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1944, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2379, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2707, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_408, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1609 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,2),(2,3),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_799, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2378, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2376, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2380, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2708, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2371, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_349, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1610 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(2,3),(2,4),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_804, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2379, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2380, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2709, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2372, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_234, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2374, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1611 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,3),(2,2),(3,0),(4,2)]
    [⟨(-2,6), fromEight Layer8.r8_1793, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_2368, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2377, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1945, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2378, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2381, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1612 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,2),(2,4),(3,0),(4,2)]
    [⟨(-4,4), fromEight Layer8.r8_808, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_2369, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_1903, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2381, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1287, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1946, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2379, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_235, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2375, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1613 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,2),(2,4),(3,0),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_2381, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2380, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2373, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1614 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,3),(2,3),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_716, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1794, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2378, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2382, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2713, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_347, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1615 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,3),(2,4),(3,0),(4,2)]
    [⟨(-2,4), fromEight Layer8.r8_721, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2382, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2379, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2714, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_233, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1616 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(2,4),(3,1),(4,3)]
    [⟨(-2,6), fromEight Layer8.r8_224, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1953, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_796, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_2382, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2380, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2715, ⟨-1,-1,4,14,false,2⟩⟩] (by decide +kernel)

def r7_1617 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,0),(3,1),(3,3),(4,0),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_2382, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2381, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_1618 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,2),(1,3),(2,2),(2,4),(4,3)]
    [⟨(0,8), fromEight Layer8.r8_2383, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2384, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2372, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1619 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(2,2),(2,4),(4,3)]
    [⟨(2,6), fromEight Layer8.r8_2384, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_2385, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2380, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1620 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,3),(4,1),(4,3),(5,1),(5,2),(6,1)]
    [⟨(10,0), fromEight Layer8.r8_2386, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1420, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_1621 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(1,6),(2,0),(3,1),(3,3)]
    [⟨(4,4), fromEight Layer8.r8_2392, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1622 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,6),(2,0),(2,2),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_2387, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1623 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,5),(2,0),(2,4),(2,5),(3,3),(4,6)]
    [⟨(2,6), fromEight Layer8.r8_2395, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,14), fromEight Layer8.r8_2697, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1522, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1624 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,4),(1,5),(2,0),(2,5),(3,3),(4,6)]
    [⟨(2,14), fromEight Layer8.r8_2696, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1485, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1625 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,3),(1,5),(2,0),(2,5),(3,3),(4,6)]
    [⟨(2,14), fromEight Layer8.r8_2698, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2395, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1510, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1626 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(2,2),(3,2),(3,3),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2316, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2396, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2073, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1427, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1627 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,3),(2,0),(2,2),(3,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2397, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2398, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1429, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1628 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,3),(2,0),(2,2),(2,4),(3,2)]
    [⟨(0,8), fromEight Layer8.r8_2399, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2317, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2075, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2398, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1629 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(2,2),(2,3),(3,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2400, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1428, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1630 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(2,2),(2,4),(3,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2401, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2398, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2396, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2077, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1430, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1631 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(4,0),(4,2),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_2401, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2312, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1278, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2704, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1632 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(4,0),(4,2),(5,2),(6,0)]
    [⟨(4,4), fromEight Layer8.r8_2403, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2079, ⟨0,-1,4,12,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2314, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_1633 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_2320, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2711, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1634 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,2),(2,0),(2,1),(3,3),(6,2)]
    [⟨(-2,2), fromEight Layer8.r8_2694, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_861, ⟨0,1,12,0,false,2⟩⟩] (by decide +kernel)

def r7_1635 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,0),(3,1),(3,3),(4,0),(6,4)]
    [⟨(2,-2), fromEight Layer8.r8_1392, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_643, ⟨0,-1,12,12,true,2⟩⟩] (by decide +kernel)

def r7_1636 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,0),(3,3),(4,0),(4,1),(6,4)]
    [⟨(2,-2), fromEight Layer8.r8_1393, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_616, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1637 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,4),(2,5),(3,3),(3,4),(4,6)]
    [⟨(2,14), fromEight Layer8.r8_2703, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2400, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1638 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,3),(2,5),(3,3),(3,4),(4,6)]
    [⟨(2,14), fromEight Layer8.r8_2710, ⟨1,0,0,14,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2406, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1639 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,4),(3,1),(3,2),(4,1),(4,3),(6,2)]
    [⟨(8,-4), fromEight Layer8.r8_2406, ⟨-1,0,12,4,true,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1443, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1640 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,4),(3,1),(3,3),(4,3),(6,2)]
    [⟨(8,-4), fromEight Layer8.r8_2315, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2396, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1433, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1641 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,4),(3,1),(3,3),(4,3),(6,2)]
    [⟨(8,-4), fromEight Layer8.r8_1516, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1435, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1642 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,2),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_2318, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2395, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2706, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1643 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(3,1),(4,2),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_2402, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2120, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2709, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1644 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(3,1),(4,2),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_2397, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_2407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2116, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2708, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1645 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(4,2),(5,2),(6,0)]
    [⟨(4,8), fromEight Layer8.r8_2105, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2403, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2407, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1646 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,2),(2,6),(3,3),(4,0),(4,4)]
    [⟨(-2,10), fromEight Layer8.r8_1456, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2078, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2398, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2405, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1647 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,6),(2,3),(3,0),(3,2),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_2399, ⟨-1,0,6,12,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2106, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1648 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,1),(3,3),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_2319, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2712, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1649 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(2,4),(3,1),(4,3),(6,2)]
    [⟨(0,4), fromEight Layer8.r8_1287, ⟨-1,0,12,0,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2404, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1459, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1650 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,1),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_2408, ⟨-1,0,12,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2407, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2715, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_1651 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,4),(2,1),(2,2),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_2413, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2358, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1130, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_457, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1652 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(1,4),(2,1),(2,2)]
    [⟨(-2,2), fromEight Layer8.r8_1868, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2336, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2717, ⟨1,1,6,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_191, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2357, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2718, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2719, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1142, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1885, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2413, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2415, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_462, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1653 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,3),(2,2),(2,4),(3,1),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_618, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2355, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_200, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2332, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1865, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1654 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,5),(1,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_2417, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1146, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1655 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,5),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_2419, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1148, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1656 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,3),(2,1),(2,2),(2,4)]
    [⟨(0,8), fromEight Layer8.r8_1150, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2343, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2347, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1657 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,3),(2,2),(2,4),(3,1)]
    [⟨(0,8), fromEight Layer8.r8_463, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2353, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2346, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1871, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_1658 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,2),(2,1),(3,0),(3,1),(3,2),(4,3)]
    [⟨(2,0), fromEight Layer8.r8_2416, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2421, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2422, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1152, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1659 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,2),(2,1),(3,0),(3,1),(3,2),(3,4)]
    [⟨(2,0), fromEight Layer8.r8_2418, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2423, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1159, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2015, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1660 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,2),(2,1),(2,4),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_2420, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1160, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1661 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,5),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_2036, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1807, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1662 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(1,2),(3,0),(3,4),(5,2)]
    [⟨(6,4), fromEight Layer8.r8_2425, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1663 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,5),(1,1),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_2037, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2426, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1808, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1664 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(1,1),(1,2),(2,0),(2,1),(2,3)]
    [⟨(0,6), fromEight Layer8.r8_2428, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1304, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2427, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1665 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,5),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_2039, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1811, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2430, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1666 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,1),(1,3),(2,0),(2,1),(2,2),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_2430, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1812, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1667 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,1),(5,3)]
    [⟨(0,4), fromEight Layer8.r8_1309, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_362, ⟨-1,0,10,2,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2431, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2432, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2433, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1668 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,2),(5,3)]
    [⟨(4,4), fromEight Layer8.r8_2432, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1669 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,3),(5,3)]
    [⟨(2,-2), fromEight Layer8.r8_364, ⟨-1,0,10,2,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2433, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2434, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2062, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_1670 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,5),(5,3)]
    [⟨(6,6), fromEight Layer8.r8_2434, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1671 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,5),(3,0),(3,2),(4,1),(5,4)]
    [] (by decide +kernel)

def r7_1672 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,5),(1,0),(1,1),(1,2),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_2438, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_105, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2437, ⟨-1,1,10,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2131, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1673 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,2),(2,5),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_2441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_102, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2439, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2138, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1674 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(2,1),(2,5),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1098, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2139, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1675 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,1),(2,5),(3,0),(3,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_2442, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1676 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,5),(1,0),(1,1),(1,2),(2,3)]
    [⟨(-2,4), fromEight Layer8.r8_2443, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_107, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2445, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2440, ⟨-1,1,10,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2148, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1677 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,5),(2,0),(2,1),(2,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1113, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2443, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2446, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2155, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1678 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,5),(1,0),(1,1),(1,2),(2,3)]
    [⟨(-4,6), fromEight Layer8.r8_2449, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2446, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2445, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2450, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2174, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1679 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(2,5),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_2447, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2183, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2449, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1680 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,2),(2,5),(3,0),(3,1),(4,3)]
    [] (by decide +kernel)

def r7_1681 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,0),(1,2),(3,0),(3,4),(5,2)]
    [⟨(6,4), fromEight Layer8.r8_2454, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1682 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,3),(3,1),(5,0),(5,3)]
    [] (by decide +kernel)

def r7_1683 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(3,0),(3,2),(3,4),(4,3),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_2456, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2503, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1684 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,5),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(4,8), fromEight Layer8.r8_2459, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1815, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1685 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,2),(2,0),(2,2),(2,4),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_2461, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1817, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2462, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1686 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(1,2),(2,2),(2,3),(3,2),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_2414, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1878, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2727, ⟨-1,1,12,8,false,2⟩⟩] (by decide +kernel)

def r7_1687 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(4,8), fromEight Layer8.r8_198, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1879, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1688 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,2),(2,5),(3,4),(4,3),(4,5)]
    [⟨(4,6), fromEight Layer8.r8_2500, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2505, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1689 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,4),(1,5),(2,2),(2,4),(3,5)]
    [⟨(2,6), fromEight Layer8.r8_2507, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_1518, ⟨0,-1,12,6,true,2⟩⟩] (by decide +kernel)

def r7_1690 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(1,4),(1,5),(2,4),(3,1),(3,5)]
    [⟨(0,8), fromEight Layer8.r8_2508, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2472, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1691 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,3),(2,4),(2,5),(3,4),(4,5)]
    [⟨(2,8), fromEight Layer8.r8_2509, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2473, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1692 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(3,1),(3,2),(4,1),(5,0),(5,2),(5,4)]
    [⟨(6,0), fromEight Layer8.r8_2475, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2510, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2728, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_1693 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(2,1),(3,1),(4,3),(5,0)]
    [⟨(4,-2), fromEight Layer8.r8_2512, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2495, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1694 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,0),(2,2),(3,2),(5,1)]
    [⟨(4,8), fromEight Layer8.r8_2500, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2512, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1695 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(0,4),(1,3),(1,5),(3,3),(3,5)]
    [⟨(4,8), fromEight Layer8.r8_2482, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1696 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,1),(3,0),(3,2),(5,0),(5,2)]
    [⟨(8,2), fromEight Layer8.r8_2483, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1697 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(3,0),(3,2),(3,3),(5,0),(5,2)]
    [⟨(8,2), fromEight Layer8.r8_2491, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1698 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(3,1),(3,2),(4,3),(5,0),(5,2),(5,4)]
    [⟨(6,8), fromEight Layer8.r8_2513, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2510, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2730, ⟨-1,0,14,0,true,2⟩⟩] (by decide +kernel)

def r7_1699 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,0),(1,1),(2,2),(5,1)]
    [⟨(-4,4), fromEight Layer8.r8_2729, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_2514, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1700 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,0),(1,2),(1,4),(2,4),(3,2),(3,6)]
    [⟨(-2,4), fromEight Layer8.r8_2112, ⟨1,0,2,12,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2515, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1701 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,3),(3,2),(4,0)]
    [⟨(4,-2), fromEight Layer8.r8_2382, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2516, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1702 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,3),(1,4),(2,1),(2,3),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_2531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1821, ⟨0,-1,10,6,true,2⟩⟩] (by decide +kernel)

def r7_1703 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(1,4),(2,1),(2,3),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_2380, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2530, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1951, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2516, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2362, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1704 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,2),(2,1),(4,0),(4,3)]
    [⟨(-2,4), fromEight Layer8.r8_1823, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1700, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2532, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2302, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2522, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1705 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,3),(2,0),(2,1),(2,2),(3,4)]
    [⟨(2,2), fromEight Layer8.r8_2516, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2379, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1706 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,0),(2,2),(4,0),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_2521, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1707 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(1,4),(3,0),(3,2),(3,4)]
    [⟨(-2,8), fromEight Layer8.r8_1707, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1961, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2522, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2454, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1708 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,3),(4,4),(5,3),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_1479, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2533, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1709 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(3,1),(3,3),(3,4),(6,2)]
    [⟨(8,12), fromEight Layer8.r8_1519, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1710 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,0),(1,1),(2,2),(4,1)]
    [⟨(-4,4), fromEight Layer8.r8_2716, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_2367, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1711 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,5),(2,1),(2,2),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_2542, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2543, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1092, ⟨0,-1,10,6,true,2⟩⟩] (by decide +kernel)

def r7_1712 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,1),(2,3),(2,5),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_2200, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2547, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2550, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1713 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,3),(1,5),(2,1),(3,3)]
    [⟨(-2,6), fromEight Layer8.r8_2550, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2548, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1714 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(1,4),(2,0),(2,2),(2,4),(3,5)]
    [⟨(0,8), fromEight Layer8.r8_2545, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2548, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2551, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1715 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,3),(2,0),(2,3),(2,4),(3,3),(3,5)]
    [⟨(2,8), fromEight Layer8.r8_2542, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1101, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2441, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2212, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1716 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,3),(2,4),(3,3),(3,5),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_2289, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2213, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1717 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(2,3),(2,4),(3,3),(3,5)]
    [⟨(0,4), fromEight Layer8.r8_2555, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2214, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1718 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,3),(2,0),(2,4),(3,3),(3,5)]
    [⟨(2,10), fromEight Layer8.r8_1099, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1719 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,4),(3,3),(3,5)]
    [⟨(-2,2), fromEight Layer8.r8_1432, ⟨0,1,10,2,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1105, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2556, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1720 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,2),(4,2),(4,4),(5,1)]
    [⟨(2,6), fromEight Layer8.r8_2287, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2558, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2554, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2215, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1721 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(3,2),(4,2),(4,4),(5,1)]
    [⟨(2,6), fromEight Layer8.r8_2273, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2558, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1722 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,0),(2,1),(3,0),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_1100, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2559, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2560, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1723 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(3,4),(4,2),(4,4),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_2562, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1724 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,4),(4,2),(4,4),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_2563, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1725 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,3),(1,4),(2,3),(2,5),(4,3)]
    [⟨(0,10), fromEight Layer8.r8_1114, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2564, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2565, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2438, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2204, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1726 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(0,4),(1,3),(1,5),(2,2),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_2566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2205, ⟨0,-1,10,6,true,2⟩⟩] (by decide +kernel)

def r7_1727 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,4),(2,2),(2,3),(2,5),(4,3)]
    [⟨(0,10), fromEight Layer8.r8_1115, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2206, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1728 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,2),(2,1),(2,3),(2,5)]
    [⟨(-4,2), fromEight Layer8.r8_1409, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2219, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2571, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2572, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1729 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(1,5),(2,2),(2,3)]
    [⟨(-4,4), fromEight Layer8.r8_2568, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2573, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1121, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1730 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,3),(1,4),(2,3),(2,5),(3,2)]
    [⟨(0,10), fromEight Layer8.r8_1118, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2575, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2443, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2222, ⟨0,-1,10,6,true,2⟩⟩] (by decide +kernel)

def r7_1731 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(2,5)]
    [⟨(0,10), fromEight Layer8.r8_1119, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2576, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2444, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2223, ⟨0,-1,10,6,true,2⟩⟩] (by decide +kernel)

def r7_1732 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(1,4),(2,3),(2,5)]
    [⟨(0,10), fromEight Layer8.r8_1119, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2577, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1733 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(0,4),(1,3),(1,5),(2,2)]
    [⟨(-4,4), fromEight Layer8.r8_2582, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_2554, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2285, ⟨1,0,2,10,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2575, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2583, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2581, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2445, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1124, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2227, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1786, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1499, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1734 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,3),(2,4),(3,3),(3,5),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_2582, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2228, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1735 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,3),(2,4),(3,3),(3,5)]
    [⟨(0,8), fromEight Layer8.r8_2555, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2578, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2582, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1736 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,4),(2,2),(2,3),(2,5)]
    [⟨(-2,4), fromEight Layer8.r8_2587, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2280, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1120, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2576, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2583, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2232, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1737 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,2),(1,4),(2,3),(2,5)]
    [⟨(-2,4), fromEight Layer8.r8_2588, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2556, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2278, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_1120, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2586, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2234, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1738 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,2),(2,4),(3,3),(3,5),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_2589, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2237, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1739 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(1,5),(2,2),(3,2)]
    [⟨(-4,4), fromEight Layer8.r8_2590, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2236, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1740 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,2),(1,3),(1,5),(2,2)]
    [⟨(-4,4), fromEight Layer8.r8_2591, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2585, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2581, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2580, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2571, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2238, ⟨-1,0,4,0,true,2⟩⟩] (by decide +kernel)

def r7_1741 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,4),(2,3),(2,5),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_2592, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2586, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2240, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1742 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(1,5),(2,1),(2,2)]
    [⟨(-4,4), fromEight Layer8.r8_2593, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2549, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2241, ⟨-1,0,4,0,true,2⟩⟩] (by decide +kernel)

def r7_1743 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,4),(3,2),(3,3),(3,5)]
    [⟨(2,6), fromEight Layer8.r8_2587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2591, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1744 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(3,2),(3,3),(4,2),(5,1)]
    [⟨(4,8), fromEight Layer8.r8_2594, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2575, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2242, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1745 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,0),(2,1),(3,0),(3,2),(5,2)]
    [⟨(2,0), fromEight Layer8.r8_2560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2584, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2595, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2270, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1746 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(3,0),(3,2),(3,3),(5,2)]
    [⟨(2,0), fromEight Layer8.r8_2561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2587, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2596, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2259, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1747 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,2),(1,3),(2,0),(2,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2600, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2322, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2601, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1748 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,2),(2,6),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1286, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2321, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2600, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1749 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,2),(1,3),(2,0),(2,2),(2,4)]
    [⟨(-4,8), fromEight Layer8.r8_2122, ⟨0,1,12,4,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2602, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2324, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2599, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2597, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2088, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2601, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1750 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,2),(3,3),(4,0),(4,2),(6,2)]
    [⟨(4,0), fromEight Layer8.r8_2604, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2603, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2090, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1751 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(0,4),(0,6),(1,3),(2,0),(2,4)]
    [⟨(-4,4), fromEight Layer8.r8_2607, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_2098, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2603, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2599, ⟨-1,0,4,12,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2327, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2608, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2121, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1752 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,1),(3,2),(4,0),(6,2)]
    [⟨(2,2), fromEight Layer8.r8_2328, ⟨0,-1,4,12,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2103, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2608, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_1753 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,1),(4,0),(4,1),(6,2)]
    [⟨(4,-4), fromEight Layer8.r8_2104, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2602, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_1754 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,3),(4,0),(4,1),(6,2)]
    [⟨(4,-4), fromEight Layer8.r8_2110, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2598, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_2515, ⟨0,1,2,0,true,2⟩⟩] (by decide +kernel)

def r7_1755 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,4),(3,1),(3,2),(4,2),(6,2)]
    [⟨(6,6), fromEight Layer8.r8_2605, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2600, ⟨-1,0,12,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2607, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2115, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1756 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,3),(6,2)]
    [⟨(4,4), fromEight Layer8.r8_2609, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1757 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,2),(2,1),(3,0),(3,2),(3,4),(4,2)]
    [⟨(2,0), fromEight Layer8.r8_2469, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2611, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2016, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1758 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,5),(3,1),(3,3),(4,0),(4,4),(5,2)]
    [⟨(4,6), fromEight Layer8.r8_2612, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1759 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,4),(2,3),(2,4),(3,2),(3,4),(5,3)]
    [⟨(2,4), fromEight Layer8.r8_2614, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2613, ⟨-1,0,10,10,false,2⟩⟩] (by decide +kernel)

def r7_1760 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,2),(3,4),(4,0),(5,3)]
    [⟨(0,4), fromEight Layer8.r8_2499, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2033, ⟨-1,0,10,4,true,2⟩⟩] (by decide +kernel)

def r7_1761 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,3),(1,4),(2,0),(2,3),(3,5)]
    [⟨(1,7), fromEight Layer8.r8_2616, ⟨-1,1,16,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2617, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2544, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1762 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,2),(1,4),(2,0),(2,3),(3,5)]
    [⟨(2,6), fromEight Layer8.r8_2617, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1763 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,2),(2,3),(2,5),(3,1)]
    [] (by decide +kernel)

def r7_1764 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(2,0),(2,2),(2,3),(3,5)]
    [⟨(2,6), fromEight Layer8.r8_2619, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1765 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,5),(2,4),(2,6),(3,1),(4,4)]
    [⟨(4,6), fromEight Layer8.r8_2621, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1766 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,0),(1,5),(2,2),(2,4),(2,6)]
    [⟨(0,12), fromEight Layer8.r8_1088, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2622, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2620, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1767 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(0,4),(1,2),(1,4),(2,5),(3,3)]
    [⟨(4,6), fromEight Layer8.r8_2623, ⟨-1,0,6,10,false,2⟩⟩] (by decide +kernel)

def r7_1768 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(2,3),(3,2),(3,5)]
    [⟨(0,2), fromEight Layer8.r8_1820, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2625, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2624, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2049, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2623, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1769 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,4),(2,1),(3,2),(3,5)]
    [⟨(-2,4), fromEight Layer8.r8_2457, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2625, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2050, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1770 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,3),(1,4),(2,1),(2,3),(2,5)]
    [⟨(0,10), fromEight Layer8.r8_2052, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2626, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2429, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1821, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2458, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1771 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,2),(2,3),(3,2),(4,0)]
    [⟨(2,6), fromEight Layer8.r8_2303, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2630, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1772 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,1),(2,3),(3,2),(4,0)]
    [⟨(0,2), fromEight Layer8.r8_2516, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_2631, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_15, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2378, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2630, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2363, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2310, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2632, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1773 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,2),(2,3),(3,1),(3,2),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_2518, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2634, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2304, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1774 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,1),(2,3),(3,1),(3,2),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_2521, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2634, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2635, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_15, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1775 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(2,3),(3,0),(3,2),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_2522, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2636, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2307, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2455, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1776 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,1),(2,2),(2,3),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_2376, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2637, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2639, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2530, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2732, ⟨-1,1,14,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2630, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2364, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1777 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(1,3),(2,1),(2,3),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_2371, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2309, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2637, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2631, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1778 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(2,3),(3,3),(3,5),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_2284, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2554, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1779 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,2),(1,3),(2,0),(3,3),(3,5)]
    [⟨(-2,2), fromEight Layer8.r8_1391, ⟨-1,0,6,10,false,2⟩⟩] (by decide +kernel)

def r7_1780 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,0),(2,2),(2,3),(3,5),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_2264, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2558, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1781 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(0,4),(1,3),(2,0),(2,2),(3,5)]
    [⟨(-2,6), fromEight Layer8.r8_2642, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2269, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2560, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1782 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,3),(3,3),(3,4),(4,3),(5,0)]
    [⟨(6,4), fromEight Layer8.r8_2642, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1783 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,0),(1,2),(2,2),(2,3),(3,2),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_2644, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2254, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2643, ⟨-1,1,12,10,false,2⟩⟩] (by decide +kernel)

def r7_1784 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,5),(1,0),(1,2),(2,2),(2,3),(3,2)]
    [⟨(2,8), fromEight Layer8.r8_2588, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2255, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1785 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(1,3),(1,5),(2,0),(2,2),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_2564, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2591, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1786 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(0,5),(1,0),(1,2),(2,3),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_2566, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2587, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2258, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1787 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(1,3),(2,2),(3,3),(3,5),(4,0)]
    [⟨(2,2), fromEight Layer8.r8_2642, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2260, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1788 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,2),(2,3),(2,6),(3,1)]
    [] (by decide +kernel)

def r7_1789 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,2),(3,3),(4,0),(4,2),(5,3),(6,1)]
    [] (by decide +kernel)

def r7_1790 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(4,0),(4,2),(5,3),(6,1)]
    [⟨(4,4), fromEight Layer8.r8_2645, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1791 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,1),(3,0),(3,2),(3,3),(4,0),(5,2)]
    [⟨(8,2), fromEight Layer8.r8_2623, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_1792 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,1),(2,2),(3,2),(3,3),(4,0),(5,2)]
    [] (by decide +kernel)

def r7_1793 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,5),(1,2),(1,3),(2,0),(3,2)]
    [] (by decide +kernel)

def r7_1794 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(1,2),(1,3),(2,0),(2,3),(3,2)]
    [⟨(0,6), fromEight Layer8.r8_2650, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2432, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1795 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,5),(1,2),(2,0),(2,3),(3,2)]
    [⟨(-4,6), fromEight Layer8.r8_2466, ⟨0,1,10,4,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2650, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2628, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2433, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1796 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,5),(1,3),(2,0),(2,2),(2,4),(3,2)]
    [⟨(0,8), fromEight Layer8.r8_2436, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2625, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2460, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1797 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,3),(3,0),(3,1),(4,1),(4,4)]
    [⟨(4,-2), fromEight Layer8.r8_2458, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2652, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1798 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(2,3),(2,4),(3,3),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2326, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2605, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1799 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,1),(4,2),(6,4)]
    [⟨(4,12), fromEight Layer8.r8_2012, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2533, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1800 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,2),(2,2),(2,3),(3,0)]
    [⟨(2,6), fromEight Layer8.r8_2630, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_1801 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,2),(2,3),(3,0)]
    [⟨(-4,4), fromEight Layer8.r8_2465, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2632, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1959, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1802 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,2),(2,3),(3,0),(3,2),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_2638, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2634, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2733, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2657, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1803 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(1,3),(2,1),(2,3),(4,3)]
    [⟨(-2,4), fromEight Layer8.r8_1786, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1958, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2652, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2657, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2463, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2635, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1804 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,1),(2,3),(4,3),(5,0)]
    [⟨(0,2), fromEight Layer8.r8_2472, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2020, ⟨0,-1,10,10,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2661, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1805 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,0),(2,3),(3,3),(3,4),(4,3),(4,5)]
    [⟨(4,10), fromEight Layer8.r8_2475, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2663, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1806 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,3),(2,4),(3,3),(3,5),(4,2)]
    [⟨(2,10), fromEight Layer8.r8_2477, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2664, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2421, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1177, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1807 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,2),(2,3),(2,4),(3,3),(3,5)]
    [⟨(2,6), fromEight Layer8.r8_2666, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1178, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1808 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,3),(2,4),(3,1),(3,3),(3,5)]
    [⟨(2,10), fromEight Layer8.r8_2480, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2668, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2423, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1179, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2021, ⟨0,-1,10,10,true,2⟩⟩] (by decide +kernel)

def r7_1809 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(2,3),(3,4),(4,1),(4,3),(4,5)]
    [⟨(4,10), fromEight Layer8.r8_2487, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_2692, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1810 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,4),(3,1),(3,3),(3,5),(4,1)]
    [⟨(2,10), fromEight Layer8.r8_2489, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2023, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1811 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,3),(2,4),(3,1),(3,3),(3,5)]
    [⟨(2,10), fromEight Layer8.r8_2492, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2024, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1812 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,4),(3,1),(3,3),(3,5)]
    [⟨(-2,6), fromEight Layer8.r8_2674, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2495, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2672, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2025, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1813 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,4),(3,1),(3,3),(3,5)]
    [⟨(2,10), fromEight Layer8.r8_2496, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2673, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2026, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1814 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,4),(3,0),(3,1),(3,3),(3,5)]
    [⟨(2,10), fromEight Layer8.r8_2498, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2027, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1815 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,3),(1,4),(2,2),(2,4),(3,5)]
    [⟨(0,4), fromEight Layer8.r8_2677, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2507, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2676, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2660, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1816 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(3,1),(3,2),(4,1),(4,3),(5,0)]
    [⟨(4,6), fromEight Layer8.r8_2679, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2666, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2676, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2511, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1817 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,2),(2,4),(3,5),(4,2),(6,4)]
    [⟨(0,4), fromEight Layer8.r8_653, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2681, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_1896, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1818 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(3,6),(4,0),(4,2),(4,4),(5,3)]
    [⟨(0,0), fromEight Layer8.r8_1897, ⟨0,-1,12,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2681, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2071, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1819 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,2),(1,3),(2,2),(2,5)]
    [⟨(-4,4), fromEight Layer8.r8_2463, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2688, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2626, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2435, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2650, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1820 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,4),(2,2),(2,3),(3,5)]
    [⟨(2,6), fromEight Layer8.r8_2687, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2688, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1821 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,5),(1,0),(1,2),(1,3),(2,2),(2,3)]
    [⟨(0,2), fromEight Layer8.r8_2571, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2689, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2577, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2690, ⟨-1,1,10,10,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2277, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1822 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,2),(2,2),(2,3),(3,0),(3,2),(4,3)]
    [⟨(4,2), fromEight Layer8.r8_2664, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2717, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1823 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(2,3),(3,0),(3,1),(4,1),(5,4)]
    [⟨(4,-2), fromEight Layer8.r8_2021, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2718, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1824 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(1,4),(2,4),(3,1),(3,3),(5,3)]
    [⟨(6,10), fromEight Layer8.r8_2020, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1825 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,4),(3,1),(3,3),(5,3)]
    [⟨(-2,6), fromEight Layer8.r8_378, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2719, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2025, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1826 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,1),(3,2),(4,0),(5,3)]
    [⟨(2,2), fromEight Layer8.r8_2672, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2029, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2679, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1827 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,1),(4,0),(4,1),(5,3)]
    [⟨(2,2), fromEight Layer8.r8_2673, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2029, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2719, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2677, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1828 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(1,3),(1,5),(2,0),(2,2),(3,3)]
    [⟨(0,8), fromEight Layer8.r8_2282, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2575, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2722, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2585, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1829 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(1,3),(1,5),(2,0),(2,2),(2,3)]
    [⟨(0,6), fromEight Layer8.r8_2689, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2576, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2721, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2581, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2722, ⟨-1,0,6,10,false,2⟩⟩] (by decide +kernel)

def r7_1830 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,1),(3,2),(4,0),(4,2),(6,1)]
    [⟨(4,0), fromEight Layer8.r8_2724, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2723, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1831 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(0,5),(1,0),(1,4),(2,3),(4,5)]
    [⟨(-2,8), fromEight Layer8.r8_2727, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2514, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1832 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,5),(4,0),(4,1),(4,2),(5,1)]
    [⟨(6,2), fromEight Layer8.r8_2727, ⟨-1,0,10,10,false,2⟩⟩] (by decide +kernel)

def r7_1833 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,5),(1,0),(2,2),(2,3),(4,1),(4,5)]
    [⟨(0,2), fromEight Layer8.r8_1186, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2678, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1834 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,1),(3,2),(4,0),(6,1)]
    [⟨(2,2), fromEight Layer8.r8_2622, ⟨0,-1,4,12,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2716, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2724, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

end Triangles16.Cert.Trail
