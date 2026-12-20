import Triangles16.Layer8
import Triangles16.TrailBridge

-- 由 src/trail_proof.py 生成，行号从零开始。
namespace Triangles16.Cert.Trail
open Finset Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

example : test (goal := Finish) (cuts := [17, 23, 30, 40])
    12 [(0,1),(0,2),(1,2),(2,1),(2,3),(3,0),(3,2)] [⟨(0,-2), fromEight Layer8.r8_552, ⟨-1,0,6,2,true,2⟩⟩,⟨(0,6), fromEight Layer8.r8_1012, ⟨-1,0,6,6,false,2⟩⟩,⟨(2,0), fromEight Layer8.r8_1548, ⟨1,0,0,0,false,2⟩⟩,⟨(2,2), fromEight Layer8.r8_1545, ⟨-1,0,6,6,false,2⟩⟩,⟨(2,6), fromEight Layer8.r8_29, ⟨0,1,6,0,false,2⟩⟩,⟨(2,8), fromEight Layer8.r8_1892, ⟨-1,0,6,8,false,2⟩⟩,⟨(4,-2), fromEight Layer8.r8_675, ⟨-1,0,6,6,false,2⟩⟩,⟨(4,4), fromEight Layer8.r8_1547, ⟨-1,0,6,6,false,2⟩⟩,⟨(6,2), fromEight Layer8.r8_1551, ⟨1,0,0,0,false,2⟩⟩,⟨(6,8), fromEight Layer8.r8_1050, ⟨-1,0,6,0,true,2⟩⟩,⟨(8,2), fromEight Layer8.r8_187, ⟨1,0,0,0,false,2⟩⟩,⟨(8,6), fromEight Layer8.r8_855, ⟨-1,0,8,0,true,2⟩⟩] = false := by decide +kernel

def r7_1024 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,1),(2,3),(3,0),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_1484, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_552, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1012, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1548, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1545, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_29, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1892, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_675, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1547, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1551, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1050, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_187, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_855, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1025 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,1),(3,0),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_1524, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1837, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1552, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2149, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1751, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1026 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1666, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2002, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1552, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_76, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_831, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_163, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2150, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1525, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1752, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1855, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_672, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1027 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,1),(3,0),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1627, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1996, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1524, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_81, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2151, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1028, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1753, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1028 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(-2,-2), fromEight Layer8.r8_257, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1556, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1558, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1539, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1557, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2222, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2231, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1504, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_33, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1555, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_128, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_85, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2155, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2216, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1026, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1526, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1552, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1754, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1856, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_685, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_1029 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]
    [⟨(-4,-2), fromEight Layer8.r8_1307, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_107, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_108, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_824, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_157, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_159, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1793, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_932, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1559, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1563, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2230, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2234, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2544, ⟨-1,0,6,6,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2414, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1540, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1562, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_112, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_738, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1298, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_2199, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2224, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2232, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2235, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1898, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_34, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_123, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_24, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_87, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2159, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2217, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2229, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2638, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1027, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1527, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1524, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1313, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2639, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1755, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1859, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_691, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1904, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1779, ⟨-1,0,10,6,false,2⟩⟩] (by decide +kernel)

def r7_1030 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,1),(2,3),(3,0),(3,1)]
    [⟨(-4,2), fromEight Layer8.r8_103, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2365, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_338, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_966, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1565, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2340, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1564, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1299, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2225, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2233, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_806, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_805, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1555, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_88, ⟨1,-1,4,10,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2161, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_547, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1528, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2376, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1756, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1858, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_688, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1942, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_784, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1790, ⟨-1,0,10,6,false,2⟩⟩] (by decide +kernel)

def r7_1031 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,1),(3,0),(3,1)]
    [⟨(2,-2), fromEight Layer8.r8_1541, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_35, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1556, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2162, ⟨1,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1032 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,0),(2,1),(3,0),(3,1)]
    [⟨(-2,0), fromEight Layer8.r8_152, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1562, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2226, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_36, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1557, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1564, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2164, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1529, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1860, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_1033 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(2,0),(2,1),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_1563, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_37, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1558, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1565, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2166, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1530, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1034 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(-4,-2), fromEight Layer8.r8_1294, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_71, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_250, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_134, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_148, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_381, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_32, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1568, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1930, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2237, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2240, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_1091, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1542, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_104, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_821, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1305, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_2200, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2227, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2238, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2241, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1423, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_38, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_145, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_97, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_89, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2174, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2219, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2236, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1030, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1312, ⟨-1,1,6,-4,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1778, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1757, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1857, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_686, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1878, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_242, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2577, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2254, ⟨-1,0,10,6,false,2⟩⟩] (by decide +kernel)

def r7_1035 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_1555, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2176, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1532, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_684, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1036 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(-4,0), fromEight Layer8.r8_74, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1306, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_382, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1926, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_1097, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1543, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1556, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1568, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1571, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_81, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2228, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2239, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1501, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_39, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1389, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2177, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2220, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1031, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1533, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1666, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1513, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1176, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1512, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_1037 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_1571, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1557, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2179, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1534, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1038 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,-2), fromEight Layer8.r8_1544, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1558, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2181, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1535, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1039 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,1),(2,3),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_1560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2182, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_689, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1040 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(2,0),(2,1),(3,0),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_164, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1545, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1572, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_76, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1900, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_40, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1568, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2183, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1032, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1627, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r7_1041 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,0),(2,1),(3,0),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_1572, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1573, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1562, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2185, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1536, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1042 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,1),(1,3),(2,2),(3,1)]
    [⟨(-4,4), fromEight Layer8.r8_2586, ⟨0,1,6,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_674, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1758, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1037, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_173, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1574, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1553, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_69, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1575, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1998, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1630, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1043 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,0),(2,2),(3,0),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_1577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1579, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1546, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1578, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_101, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2242, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1480, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_41, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1576, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2186, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1035, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1759, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_695, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r7_1044 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_1576, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1555, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1045 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,2),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_1577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1556, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1046 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,0),(2,3),(3,0),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_1580, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2244, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1576, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_698, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1047 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,1),(2,0),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1581, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1547, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1899, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_42, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1561, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1577, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1580, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1048 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,1),(1,3),(2,2),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_692, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1760, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1574, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_366, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1567, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_49, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1583, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1576, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2354, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1582, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1049 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,0),(3,2)]
    [⟨(-4,-2), fromEight Layer8.r8_2483, ⟨0,1,2,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_1120, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_1631, ⟨1,0,2,4,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2521, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1463, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1154, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1466, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1655, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_2434, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1314, ⟨1,-1,4,10,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1630, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1538, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1042, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2482, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2245, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2221, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2187, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_92, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2042, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1387, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1582, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1568, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_43, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1440, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2247, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2243, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2201, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2454, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_1302, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_69, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1584, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1577, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1548, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1099, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2246, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1935, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_976, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_46, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_470, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1800, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1937, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_175, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_267, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_89, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1296, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1050 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(3,0)]
    [⟨(-2,0), fromEight Layer8.r8_696, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1761, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1575, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1043, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_172, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1583, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1569, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_58, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1578, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1549, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1584, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1051 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,0),(3,1)]
    [⟨(-2,0), fromEight Layer8.r8_185, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_858, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1044, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1570, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_49, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1566, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1579, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1550, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1585, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1052 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,1),(1,3),(3,1),(3,3)]
    [⟨(4,4), fromEight Layer8.r8_1582, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1053 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(2,0),(3,0),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_1571, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1584, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1054 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,2),(3,0),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_1585, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1055 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(2,2),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_1582, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1580, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r7_1056 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,0),(2,1),(3,0),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1584, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1572, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r7_1057 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1581, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1551, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_189, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1058 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,1),(2,2),(3,1),(3,2),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_1586, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1523, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1842, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1059 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,1),(3,0),(3,1),(3,2),(3,3)]
    [⟨(2,4), fromEight Layer8.r8_1588, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1580, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1831, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1060 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)]
    [⟨(2,-2), fromEight Layer8.r8_1751, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1589, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1591, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_75, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1756, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1525, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1590, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2250, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2260, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1781, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1763, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1829, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_658, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1061 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(3,0),(3,1),(3,2),(3,3)]
    [⟨(2,0), fromEight Layer8.r8_1580, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1590, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1830, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1062 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_1592, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1594, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2263, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_44, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1526, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1593, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2191, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2251, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1587, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1839, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_1063 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1596, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1527, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1592, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1595, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1846, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_1064 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(-4,2), fromEight Layer8.r8_23, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_4, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_764, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1011, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_538, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1598, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1595, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1597, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1376, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2039, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2264, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_729, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_728, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1528, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1593, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2192, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2252, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1786, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1580, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2371, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1843, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_669, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_457, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2362, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2650, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_795, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1065 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(-4,-2), fromEight Layer8.r8_1881, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_25, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1947, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_768, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_772, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1819, ⟨-1,1,6,0,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1006, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1599, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1017, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2417, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2262, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2266, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2268, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_119, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(2,-6), fromEight Layer8.r8_2036, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1358, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1586, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1596, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_64, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1372, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2038, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2257, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2265, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2267, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2456, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_845, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_45, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1529, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1594, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1597, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1143, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1112, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(5,-1), fromEight Layer8.r8_94, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2193, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2253, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2261, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_1958, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1046, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1588, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1394, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2047, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_1311, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_1782, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2309, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1764, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1847, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_670, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_352, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2360, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2435, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_718, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1785, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1066 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1585, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1530, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1598, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_207, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_1067 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(4,0),(4,4),(5,1),(6,0),(6,1),(6,2)]
    [⟨(8,4), fromEight Layer8.r8_1601, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,2), fromEight Layer8.r8_2055, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_1068 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,-2), fromEight Layer8.r8_1552, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1592, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1603, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_99, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2258, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1531, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1602, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2194, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2255, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1589, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1840, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_668, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_1069 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1593, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1602, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1604, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2271, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1532, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2256, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2269, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1590, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1838, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_666, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2413, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1070 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1596, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1536, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1603, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1605, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1848, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_1071 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1551, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1044, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1597, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1605, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1760, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1537, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1604, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_892, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1845, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2358, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1080, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1072 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(4,2),(5,1),(6,0),(6,1),(6,2)]
    [⟨(8,0), fromEight Layer8.r8_1600, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,2), fromEight Layer8.r8_2058, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_1073 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,1),(2,3),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_1593, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1606, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1074 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(2,0),(2,2),(2,3),(3,1)]
    [⟨(2,-2), fromEight Layer8.r8_1849, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1597, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2273, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_720, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1606, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_780, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1486, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1381, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1075 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,2),(2,3),(3,1),(3,2)]
    [⟨(0,4), fromEight Layer8.r8_1608, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1607, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_783, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1542, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1552, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2004, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1076 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1608, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1544, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1077 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,3),(2,0),(2,2),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_1548, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1598, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_204, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_726, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1078 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,3),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_1550, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1598, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2275, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1608, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_205, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1565, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_787, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1079 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,1),(2,3),(3,0),(3,1),(3,3)]
    [⟨(3,3), fromEight Layer8.r8_2281, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1580, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1080 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(2,-2), fromEight Layer8.r8_2004, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1609, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_67, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1553, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1589, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_676, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1081 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1612, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1611, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_100, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2282, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1554, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1610, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1592, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1082 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_1610, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1613, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2283, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1555, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1593, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1083 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1579, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1611, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1557, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1613, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1594, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1084 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(2,1),(2,3),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1608, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1614, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2284, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1560, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1610, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1595, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1085 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,1),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1570, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2285, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_47, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1562, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1611, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1614, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1596, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1086 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,0),(1,1),(2,1),(3,0),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1570, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1563, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1612, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1608, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r7_1087 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1)]
    [⟨(-2,0), fromEight Layer8.r8_334, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1550, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1059, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1614, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2287, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_701, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1564, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1613, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1597, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1862, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_711, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1088 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_1610, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1615, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_47, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1567, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1602, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1089 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1616, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_68, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1568, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1090 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_1616, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1563, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1607, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1611, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_57, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2280, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2288, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1615, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2278, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1603, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1609, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1091 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1574, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_677, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_45, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1092 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,2),(2,1),(2,3),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1576, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1610, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_48, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1093 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(2,1),(2,2),(2,3),(3,1)]
    [⟨(0,2), fromEight Layer8.r8_1583, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1615, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_36, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1094 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,6),(3,2),(3,3),(4,2)]
    [⟨(4,8), fromEight Layer8.r8_1617, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_988, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1286, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1095 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,5),(2,2),(2,3),(3,2)]
    [⟨(2,8), fromEight Layer8.r8_1080, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_990, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_795, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1096 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,6),(2,2),(2,3),(3,2)]
    [⟨(2,8), fromEight Layer8.r8_1621, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_991, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1620, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1097 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,6),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-2,6), fromEight Layer8.r8_1620, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1622, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_992, ⟨0,1,12,0,false,2⟩⟩] (by decide +kernel)

def r7_1098 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,6),(2,2),(3,2),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_1623, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1620, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_346, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1099 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,4),(1,6),(2,2),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_1623, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_351, ⟨-1,0,8,12,false,2⟩⟩] (by decide +kernel)

def r7_1100 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(1,3),(2,2),(3,1),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_1627, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1628, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_999, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_551, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1101 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,3),(2,2),(3,1),(3,3)]
    [⟨(2,2), fromEight Layer8.r8_1630, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1627, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_552, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1102 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,2),(2,3),(3,0)]
    [⟨(-2,4), fromEight Layer8.r8_560, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1000, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1636, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1000, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_560, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1637, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1636, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_1103 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,3),(3,0)]
    [⟨(-2,0), fromEight Layer8.r8_1316, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_561, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1627, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1001, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_572, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1639, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1636, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1641, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1104 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,2),(1,3),(2,4),(4,0)]
    [⟨(-2,6), fromEight Layer8.r8_1177, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1002, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1640, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1105 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,1),(2,3),(3,0)]
    [⟨(-6,0), fromEight Layer8.r8_223, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2557, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2629, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2679, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_2477, ⟨1,0,2,4,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1317, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_562, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_789, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(0,-6), fromEight Layer8.r8_1267, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1444, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1628, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1003, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2309, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2677, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1634, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1617, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1077, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1118, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_463, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1639, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1005, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_570, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_809, ⟨1,-1,6,10,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1642, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1635, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1618, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_1269, ⟨-1,0,6,6,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2053, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_644, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1068, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1637, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_352, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2545, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1643, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1069, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1644, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1629, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_979, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_212, ⟨0,-1,12,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_648, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_464, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1370, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1113, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2416, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1261, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1239, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1106 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,0),(2,2),(2,6),(3,3),(4,2)]
    [⟨(-2,10), fromEight Layer8.r8_415, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1643, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1287, ⟨0,-1,12,8,true,2⟩⟩] (by decide +kernel)

def r7_1107 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,3),(3,0),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_563, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1004, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1641, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_569, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1644, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1636, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_1108 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,4),(3,3),(4,0)]
    [⟨(4,4), fromEight Layer8.r8_1645, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1109 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,4),(3,3),(4,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_1656, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1457, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1011, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1110 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,3),(1,4),(3,0),(3,4),(3,6)]
    [⟨(4,6), fromEight Layer8.r8_1661, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1662, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1111 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,4),(2,3),(3,0),(3,3),(3,4),(3,6)]
    [⟨(2,4), fromEight Layer8.r8_1663, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1020, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1064, ⟨0,-1,12,12,true,2⟩⟩] (by decide +kernel)

def r7_1112 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,2),(2,3),(3,0),(3,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_972, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1666, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1627, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1664, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1665, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1663, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_371, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1661, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1023, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1332, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_554, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_356, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1318, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1113 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(2,2),(3,0),(3,2),(3,3)]
    [⟨(2,0), fromEight Layer8.r8_1628, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1665, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1024, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1114 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(1,4),(3,0),(3,3),(3,4),(3,6)]
    [⟨(4,6), fromEight Layer8.r8_1663, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1667, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_974, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1115 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,1),(2,3),(3,0),(3,2),(3,3)]
    [⟨(2,4), fromEight Layer8.r8_1668, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1664, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1116 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,1),(2,3),(3,0),(3,2),(3,3)]
    [⟨(-2,0), fromEight Layer8.r8_1934, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_641, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1934, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_975, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1630, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1056, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1630, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1668, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1025, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_557, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1667, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_641, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1056, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1665, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_357, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2587, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_1662, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1025, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1321, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1020, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_557, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_357, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1321, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2587, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1020, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_1117 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,1),(2,3),(3,0),(3,2),(3,3)]
    [⟨(2,4), fromEight Layer8.r8_1630, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_639, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1666, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_558, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1515, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_1118 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(2,1),(3,0),(3,2),(3,3)]
    [⟨(2,0), fromEight Layer8.r8_1632, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1630, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1119 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,1),(3,2),(4,0),(4,2),(6,0)]
    [⟨(4,0), fromEight Layer8.r8_1671, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1661, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1120 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,2),(1,3),(2,1),(2,2),(3,3)]
    [⟨(0,6), fromEight Layer8.r8_1664, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1322, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1675, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1620, ⟨-1,-1,2,12,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1676, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1026, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_582, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1636, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1121 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,3)]
    [⟨(-2,4), fromEight Layer8.r8_462, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1353, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1066, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1675, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1677, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1067, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1672, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1621, ⟨-1,-1,2,12,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1678, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1027, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_583, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1366, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1637, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1051, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_628, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1122 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,2),(2,3),(2,4),(3,3),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2123, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1684, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1681, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2090, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1682, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1674, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1029, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1178, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1683, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1638, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1123 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,2),(3,3)]
    [⟨(-6,2), fromEight Layer8.r8_2323, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,6), fromEight Layer8.r8_989, ⟨1,0,6,6,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2670, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2627, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2578, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_2250, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_584, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_358, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1324, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_2250, ⟨0,1,10,2,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_791, ⟨-1,-1,12,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1030, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1665, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1324, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_989, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1622, ⟨-1,1,0,0,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1671, ⟨1,-1,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_638, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1055, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_358, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2578, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1624, ⟨-1,1,2,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1673, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1622, ⟨-1,-1,0,12,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_791, ⟨1,-1,0,0,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1094, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_459, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1639, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1675, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1030, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_584, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2627, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2323, ⟨-1,0,6,12,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1624, ⟨-1,-1,2,12,false,2⟩⟩,
     ⟨(6,-6), fromEight Layer8.r8_1208, ⟨0,1,6,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_384, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1680, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1639, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1055, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2670, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_384, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_459, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_638, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1094, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_1208, ⟨-1,0,12,6,false,2⟩⟩] (by decide +kernel)

def r7_1124 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,2),(1,3),(2,0),(2,2),(3,3)]
    [⟨(-4,4), fromEight Layer8.r8_2555, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_609, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1666, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1511, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1639, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1676, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1031, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_585, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1641, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_394, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_458, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_637, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1125 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,3),(2,4),(3,1),(3,3),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_1685, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1179, ⟨0,-1,10,8,true,2⟩⟩] (by decide +kernel)

def r7_1126 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(1,3),(2,0),(2,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_629, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1316, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1052, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1639, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1445, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_593, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1678, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1032, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_586, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1644, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_457, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_636, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1127 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,3),(2,4),(3,1),(3,3),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_1690, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1682, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1685, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1679, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1033, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1645, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1128 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,3),(2,4),(3,3),(4,0),(4,4)]
    [⟨(0,8), fromEight Layer8.r8_1683, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1686, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1034, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1646, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2118, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1129 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,2),(2,3),(2,4),(3,3),(4,4)]
    [⟨(0,8), fromEight Layer8.r8_1684, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1687, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1690, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1649, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1130 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,1),(3,0),(3,1),(4,1),(4,3),(6,1)]
    [⟨(4,6), fromEight Layer8.r8_1691, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1672, ⟨-1,0,12,6,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1635, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_1131 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,1),(2,2),(3,1),(4,0),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1694, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1646, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1695, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1674, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1693, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2091, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1132 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,1),(2,3),(3,0),(3,2)]
    [⟨(-6,0), fromEight Layer8.r8_1216, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_1102, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2059, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_477, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_631, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_808, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(0,-6), fromEight Layer8.r8_1216, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_477, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1692, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1644, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1053, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2310, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2662, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_1626, ⟨1,1,-4,6,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1078, ⟨-1,1,6,-4,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1102, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1644, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1035, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_590, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_2313, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_808, ⟨1,-1,6,10,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1626, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1691, ⟨1,1,6,-4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1623, ⟨1,1,-4,6,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2059, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_631, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1053, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1675, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_360, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2548, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1078, ⟨1,1,6,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_1623, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1035, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1668, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1326, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_694, ⟨0,-1,12,6,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2310, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_590, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_360, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1326, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1781, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2662, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2548, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1781, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2313, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_694, ⟨-1,0,12,6,false,2⟩⟩] (by decide +kernel)

def r7_1133 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(2,1),(2,3),(3,0),(3,2)]
    [⟨(0,-2), fromEight Layer8.r8_511, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1641, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1644, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_630, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1676, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_592, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1380, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1134 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(2,2),(2,4),(2,6),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_378, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1623, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1677, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1643, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1135 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,1),(2,2),(3,1),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1640, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1679, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1696, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1136 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,1),(2,2),(3,1),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1638, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1694, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1137 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,2),(2,1),(2,3),(3,0),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_622, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1632, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1632, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1692, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1036, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_595, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_622, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1680, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1036, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_975, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2636, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_595, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2636, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1138 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,3),(2,1),(2,3),(3,0),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1632, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_596, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1139 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,0),(1,3),(2,2),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2092, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1697, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1704, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1651, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1073, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1140 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(2,1),(2,2),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2093, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1698, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1705, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1652, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1701, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1702, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1141 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,3),(2,2),(4,0),(4,3)]
    [⟨(-4,4), fromEight Layer8.r8_1798, ⟨0,1,8,4,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1700, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1707, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1653, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1076, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1142 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,1),(2,2),(3,3),(4,0)]
    [⟨(0,0), fromEight Layer8.r8_1701, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1432, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1708, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1656, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1143 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,0),(1,3),(2,2),(4,0),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1073, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1653, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1144 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,2),(3,2),(4,0),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1703, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1652, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1145 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,2),(4,0),(4,3),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1076, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1651, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1146 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,3),(4,0),(4,2),(4,3)]
    [⟨(6,2), fromEight Layer8.r8_1631, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1709, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1147 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,1),(2,2),(3,1),(4,4)]
    [⟨(0,8), fromEight Layer8.r8_1711, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1640, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2115, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1713, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1710, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1712, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1148 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,3),(2,0),(2,1),(2,2),(4,4)]
    [⟨(0,8), fromEight Layer8.r8_1714, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1645, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1715, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1149 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,2),(2,4),(4,2),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_1720, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1717, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1655, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1150 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,2),(2,4),(4,2),(4,4)]
    [⟨(0,4), fromEight Layer8.r8_1721, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1718, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1722, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2116, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1434, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1656, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1719, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1151 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,3),(1,4),(2,2),(2,4),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2121, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1499, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1725, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1724, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1334, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1723, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2088, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1669, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1040, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1709, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1152 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(3,2),(3,3),(4,0),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1683, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1710, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1726, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1727, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,12), fromEight Layer8.r8_2122, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1681, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1723, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1338, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2098, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1153 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(3,2),(4,0),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1728, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1729, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1682, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2100, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1154 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1711, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1686, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1683, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1155 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,2),(2,4),(3,2),(3,3),(4,0),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1720, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1712, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1687, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1727, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1156 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(2,4),(3,2),(4,0),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1722, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1715, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1690, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1729, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1343, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1157 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,2),(2,3),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2102, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1345, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1693, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1730, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1714, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1702, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1158 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(2,2),(2,3),(3,3),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2107, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1732, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1711, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1731, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1159 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,2),(2,3),(3,1),(4,0),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1733, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_1187, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1160 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,0),(1,1),(2,2),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2103, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1347, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1724, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1697, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1725, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1716, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1057, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1161 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,1),(2,2),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2104, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1409, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1726, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1698, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1727, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1717, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1694, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1162 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,2),(3,2),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2105, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1699, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1730, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1718, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1703, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1163 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,2),(2,3),(4,0),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1733, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1719, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1729, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1701, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1411, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2112, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1164 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,2),(4,0),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1734, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1732, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2113, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1165 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(1,1),(2,2),(2,3),(4,0),(4,2)]
    [⟨(4,-4), fromEight Layer8.r8_2120, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1718, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2678, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1733, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1166 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(1,3),(1,5),(2,2),(2,3)]
    [⟨(-2,8), fromEight Layer8.r8_806, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1735, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1079, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2311, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1049, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_793, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1167 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,2),(1,5),(2,2),(2,3)]
    [⟨(2,6), fromEight Layer8.r8_1735, ⟨-1,0,4,10,false,2⟩⟩] (by decide +kernel)

def r7_1168 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1738, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_399, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1169 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1359, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1739, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1740, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1517, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_400, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1170 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,0),(2,1),(2,3),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_816, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1738, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1171 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,2),(2,3),(3,2),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_1741, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_848, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1737, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_402, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1172 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(3,0),(3,1),(4,3)]
    [⟨(2,-2), fromEight Layer8.r8_2363, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_839, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1741, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1173 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,4),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1358, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_414, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1174 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,1),(2,0),(2,1),(2,2)]
    [⟨(0,0), fromEight Layer8.r8_1362, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_817, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1743, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1744, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_418, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1175 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,0),(2,1),(2,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1745, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1366, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1747, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_824, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1748, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2321, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1746, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_814, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2312, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_420, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1737, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2366, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1193, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1176 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1749, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1370, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1747, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1750, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1508, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1194, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1177 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(2,1),(2,2),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_1750, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1748, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1484, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_426, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1178 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(-2,6), fromEight Layer8.r8_1953, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_784, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1364, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1752, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_822, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1753, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2322, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1751, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_430, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1745, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1179 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3)]
    [⟨(-2,2), fromEight Layer8.r8_1751, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1756, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1368, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1742, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1754, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_826, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1755, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2323, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2313, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_431, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1738, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1746, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1195, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1180 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-4,0), fromEight Layer8.r8_734, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_760, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1752, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1367, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1743, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2317, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2327, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2277, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_825, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1757, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2009, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2324, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2328, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1754, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1513, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2314, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_432, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1739, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1747, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1196, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1181 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(1,4),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1365, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_823, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1752, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1758, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1515, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_434, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1749, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1182 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(2,3)]
    [⟨(0,0), fromEight Layer8.r8_1371, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1754, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1759, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_436, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1183 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,3),(2,0),(2,1),(2,2)]
    [⟨(-4,0), fromEight Layer8.r8_243, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_776, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2269, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1758, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1760, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_599, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1373, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1744, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1761, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2278, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_828, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1757, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_858, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2010, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2325, ⟨-1,1,8,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1759, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1466, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_439, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1740, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1750, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1197, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_289, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1184 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(1,4),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1372, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1760, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_440, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1185 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(1,2),(2,0),(2,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1762, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_819, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_1186 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,4),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1763, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_818, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1762, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1187 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,1),(1,2),(2,0),(2,1),(2,3)]
    [⟨(0,6), fromEight Layer8.r8_1764, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_820, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1742, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1188 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(2,2),(3,0),(3,1),(4,3)]
    [⟨(-6,4), fromEight Layer8.r8_2683, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_985, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_1392, ⟨1,0,2,4,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_214, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1391, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_655, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2330, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_409, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_625, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1762, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1766, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2318, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2703, ⟨-1,0,8,6,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2276, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_830, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1767, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2633, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2012, ⟨-1,-1,14,6,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2326, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_2329, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1745, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1765, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_216, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2315, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_449, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_376, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_1333, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(12,-2), fromEight Layer8.r8_1428, ⟨0,-1,2,12,false,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2696, ⟨0,-1,8,14,true,2⟩⟩] (by decide +kernel)

def r7_1189 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(2,0),(2,1),(2,3),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1765, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1746, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1190 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,2),(2,0),(2,1),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_1766, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1747, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1191 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(2,3),(3,0),(3,1),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_613, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1767, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_450, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1192 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(6,4), fromEight Layer8.r8_1751, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1765, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1193 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(1,4),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,0), fromEight Layer8.r8_1377, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1763, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1752, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1766, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1194 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(4,0), fromEight Layer8.r8_831, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1756, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1195 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,1),(2,2),(3,2),(4,2)]
    [⟨(4,6), fromEight Layer8.r8_1741, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1762, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1746, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1196 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,0),(2,1),(2,2),(3,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1506, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1769, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1768, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1747, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1197 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,1),(2,3),(3,0),(3,3),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_605, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1768, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1749, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_610, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1198 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,3),(2,0),(2,2),(3,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1442, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1769, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1750, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1380, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1199 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,1),(2,2),(3,2),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_1450, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1769, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1757, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1379, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_1200 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(1,4),(2,0),(2,2),(2,4),(6,0)]
    [⟨(0,8), fromEight Layer8.r8_1979, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1770, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1201 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,1),(3,1),(4,4),(5,2),(6,0)]
    [⟨(4,-4), fromEight Layer8.r8_1773, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2685, ⟨-1,0,14,0,true,2⟩⟩] (by decide +kernel)

def r7_1202 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,1),(1,2),(2,1),(3,0),(5,3)]
    [⟨(0,2), fromEight Layer8.r8_1294, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1775, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1203 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(1,0),(1,2),(2,1),(2,3),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_1777, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1778, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1774, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2317, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1776, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1204 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,5),(1,0),(2,1),(2,3),(3,1)]
    [⟨(2,4), fromEight Layer8.r8_1777, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1205 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,5),(1,0),(2,1),(2,3),(3,1)]
    [⟨(-4,6), fromEight Layer8.r8_2434, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1778, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1126, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_984, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1206 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(3,2),(3,4),(4,3),(4,4),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_1782, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2419, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1207 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,0),(3,3),(4,2),(4,3),(5,1)]
    [⟨(6,2), fromEight Layer8.r8_1780, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1208 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,5),(1,0),(1,1),(2,3),(3,1)]
    [] (by decide +kernel)

def r7_1209 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,2),(2,3),(3,0),(3,2),(5,3)]
    [⟨(4,2), fromEight Layer8.r8_1784, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1210 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,5),(1,0),(1,2),(2,3),(3,1)]
    [⟨(0,6), fromEight Layer8.r8_1786, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1777, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1211 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,5),(1,0),(1,2),(2,3),(3,1)]
    [⟨(-4,6), fromEight Layer8.r8_2466, ⟨1,0,4,10,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1786, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1778, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1212 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,2),(3,1),(3,2),(5,4)]
    [⟨(4,2), fromEight Layer8.r8_1787, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1213 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,0),(3,2),(3,3),(4,3),(5,1)]
    [⟨(4,6), fromEight Layer8.r8_1790, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1214 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,3),(3,2),(3,3),(4,3),(5,1)]
    [⟨(5,5), fromEight Layer8.r8_1789, ⟨-1,1,14,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1790, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1787, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1779, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1215 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(3,0),(3,1),(3,3),(4,3),(5,1)]
    [⟨(8,4), fromEight Layer8.r8_1780, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1216 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(1,5),(3,1),(3,3),(4,4),(5,3)]
    [⟨(4,6), fromEight Layer8.r8_1791, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1217 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,5),(3,0),(3,3)]
    [⟨(0,6), fromEight Layer8.r8_1790, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1218 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,2),(2,5),(3,0)]
    [⟨(2,2), fromEight Layer8.r8_1792, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1785, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1219 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,0),(3,1),(4,3),(5,1)]
    [⟨(8,0), fromEight Layer8.r8_1786, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1220 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(3,1),(3,3),(4,4),(5,3)]
    [⟨(2,10), fromEight Layer8.r8_1791, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1788, ⟨-1,-1,4,16,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1794, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_96, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_1221 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(3,1),(3,3),(4,2),(4,4),(5,3)]
    [⟨(4,4), fromEight Layer8.r8_1793, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1794, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1795, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1108, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1222 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,5),(2,1),(3,0),(3,4),(4,1)]
    [⟨(4,4), fromEight Layer8.r8_1801, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1223 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(3,0),(3,2),(3,3),(4,3),(5,0),(5,2)]
    [⟨(8,2), fromEight Layer8.r8_1800, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1224 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(1,5),(3,0),(3,5),(4,2)]
    [⟨(4,6), fromEight Layer8.r8_1802, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1803, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1225 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(3,1),(4,4),(5,1),(5,3)]
    [⟨(6,4), fromEight Layer8.r8_1804, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1803, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1226 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(3,2),(3,4),(4,2),(4,3),(5,2)]
    [⟨(8,2), fromEight Layer8.r8_1805, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2646, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1227 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,5),(2,1),(2,3),(3,0),(3,1),(4,1)]
    [⟨(6,4), fromEight Layer8.r8_1811, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1813, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1228 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,1),(1,3),(2,0),(2,1),(3,1),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_1813, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1812, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1229 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(3,0),(3,2),(3,3),(4,2),(4,3),(5,2)]
    [⟨(6,8), fromEight Layer8.r8_1806, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2464, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1808, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1875, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1230 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(3,0),(3,2),(3,3),(3,4),(4,3),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_1816, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1815, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1814, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1806, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2647, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1231 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(4,2),(5,4)]
    [⟨(0,0), fromEight Layer8.r8_2648, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1818, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1817, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1232 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,4),(2,1),(2,3),(2,5),(4,0),(5,2)]
    [⟨(0,10), fromEight Layer8.r8_2468, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1819, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1233 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,5),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1800, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1820, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1808, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1814, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1234 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,3),(2,5),(3,3),(3,4),(4,0)]
    [⟨(4,8), fromEight Layer8.r8_1809, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_1235 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(4,1),(5,3)]
    [⟨(2,2), fromEight Layer8.r8_1810, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1821, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1236 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,5),(3,1),(3,3),(4,0),(5,1),(5,3)]
    [⟨(8,4), fromEight Layer8.r8_1822, ⟨-1,0,10,10,false,2⟩⟩] (by decide +kernel)

def r7_1237 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(3,0),(3,2),(3,3),(4,3),(5,2)]
    [] (by decide +kernel)

def r7_1238 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(1,1),(2,0),(2,2),(4,1)]
    [⟨(-2,2), fromEight Layer8.r8_729, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_845, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1824, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1825, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1954, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1239 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(3,3),(3,4),(4,0),(4,3)]
    [⟨(2,-2), fromEight Layer8.r8_1813, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1824, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_1240 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,0),(1,1),(2,1),(2,2)]
    [⟨(0,0), fromEight Layer8.r8_132, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1833, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_817, ⟨0,-1,8,4,true,2⟩⟩] (by decide +kernel)

def r7_1241 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,4),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-6,6), fromEight Layer8.r8_1473, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_2613, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2127, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_867, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2170, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_1811, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1162, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2651, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1824, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1836, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_445, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_1160, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2489, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2498, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(-1,7), fromEight Layer8.r8_1089, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2723, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_2618, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1130, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1830, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_442, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2469, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2484, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2496, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_990, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_133, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1838, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1845, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2165, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2418, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2480, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2495, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2725, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1844, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_211, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1883, ⟨1,1,6,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2472, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2492, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_2499, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2627, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_821, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1834, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1843, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2135, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2487, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(7,7), fromEight Layer8.r8_2497, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2384, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_231, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1826, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1841, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_284, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1805, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1403, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_727, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1135, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2031, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_2393, ⟨-1,0,12,8,false,2⟩⟩] (by decide +kernel)

def r7_1242 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(-8,6), fromEight Layer8.r8_1209, ⟨1,0,8,0,false,2⟩⟩,
     ⟨(-6,-2), fromEight Layer8.r8_2467, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_2048, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-6,4), fromEight Layer8.r8_1093, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-6,6), fromEight Layer8.r8_1799, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_1146, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2361, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_1395, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_390, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-3,3), fromEight Layer8.r8_2490, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(-3,5), fromEight Layer8.r8_2503, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1792, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_459, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1831, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1843, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_429, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2485, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2501, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_803, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_134, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1839, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1847, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2180, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2419, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2481, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2500, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1846, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_207, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_890, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1884, ⟨1,1,8,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2473, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2493, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2504, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(3,9), fromEight Layer8.r8_2468, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2626, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_820, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1835, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2184, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2470, ⟨1,1,8,-2,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2488, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_2502, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2531, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_229, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1827, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1842, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_444, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1812, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1476, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2731, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2652, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1824, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_414, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1161, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2682, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2453, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1807, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1243 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,0),(1,1),(2,1),(2,3)]
    [⟨(2,4), fromEight Layer8.r8_1839, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1244 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,4),(2,0),(2,1),(3,1),(3,3)]
    [⟨(2,-2), fromEight Layer8.r8_812, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_135, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1849, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2505, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1843, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1245 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,4),(1,0),(1,1),(2,1),(2,3)]
    [⟨(-2,4), fromEight Layer8.r8_1849, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1847, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1246 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_210, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1853, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1851, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1826, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2385, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_1247 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,1),(2,3),(3,1),(3,2),(4,1)]
    [⟨(0,2), fromEight Layer8.r8_206, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1854, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1853, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1852, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1827, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_816, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2516, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1248 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [⟨(4,2), fromEight Layer8.r8_1855, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2506, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1828, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_822, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1249 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,1),(2,2),(3,1),(3,2),(4,1)]
    [⟨(0,4), fromEight Layer8.r8_1176, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1857, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1856, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1850, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2511, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2507, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1855, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1833, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_227, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_137, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_825, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_1250 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,0),(2,2),(2,3),(3,2),(3,3),(4,2)]
    [⟨(2,6), fromEight Layer8.r8_1858, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1851, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2508, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1834, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_827, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1251 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,1),(2,2),(3,1),(3,2),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_1860, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1859, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1858, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1856, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1852, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2509, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1835, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_226, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_826, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2530, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1252 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,1),(2,0),(2,2),(3,1),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_828, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_139, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_228, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1857, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1861, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1154, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_1253 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(2,0),(2,1),(3,1),(3,2),(4,1)]
    [⟨(4,4), fromEight Layer8.r8_1856, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1839, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1254 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,1),(3,1),(3,2),(4,1)]
    [⟨(4,4), fromEight Layer8.r8_1857, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1840, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1255 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(0,4), fromEight Layer8.r8_205, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1862, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2512, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1858, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1853, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1843, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_458, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_831, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2380, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1256 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,0),(1,2),(2,1),(3,1),(3,2),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_1862, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1860, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1854, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1847, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1257 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,4),(2,0),(2,2),(3,1),(3,2)]
    [⟨(2,6), fromEight Layer8.r8_1867, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1828, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1258 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,2),(1,4),(2,0),(2,2),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_1868, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1829, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1259 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,1),(1,4),(2,0),(2,2),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_1131, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1868, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1869, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1830, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1260 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(1,4),(2,0),(2,2),(3,1)]
    [⟨(-2,6), fromEight Layer8.r8_591, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1869, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_998, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1832, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1867, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1870, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1261 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,0),(1,2),(2,1),(2,2)]
    [⟨(2,2), fromEight Layer8.r8_1833, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1262 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,2),(2,3),(3,0),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_1837, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1263 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,1),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_1840, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1872, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1264 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(1,4),(2,0),(2,3),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_1865, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2373, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2628, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_204, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1843, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1873, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1871, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_797, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_461, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1265 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(1,4),(2,0),(2,1),(2,3)]
    [⟨(0,2), fromEight Layer8.r8_1876, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_164, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1848, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1872, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1874, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1266 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,4),(2,0),(2,1),(2,3),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1873, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1849, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_1267 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(2,3),(2,4),(3,0),(3,3),(4,2)]
    [⟨(2,6), fromEight Layer8.r8_1841, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2519, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1268 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(2,1),(2,2),(2,3),(3,2),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_1878, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2518, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1269 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,1),(1,3),(2,2),(2,4),(3,0)]
    [⟨(0,8), fromEight Layer8.r8_2521, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1878, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_196, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1864, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1270 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,2),(2,4),(3,0),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1237, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2381, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1879, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_202, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1853, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1880, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1865, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_548, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1271 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(3,0),(3,4),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,4), fromEight Layer8.r8_1884, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1468, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_1272 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(3,2),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,0), fromEight Layer8.r8_1881, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1476, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_1273 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(3,2),(4,1),(4,4),(5,0),(5,1),(5,2)]
    [⟨(6,0), fromEight Layer8.r8_1882, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1473, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_1274 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(3,2),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,0), fromEight Layer8.r8_1883, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1478, ⟨0,-1,6,12,true,2⟩⟩] (by decide +kernel)

def r7_1275 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(3,2),(3,4),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,0), fromEight Layer8.r8_1884, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1477, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_1276 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,2),(2,3),(3,0),(3,3),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_1867, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1277 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(2,0),(2,1),(2,2),(3,2),(4,1)]
    [⟨(0,4), fromEight Layer8.r8_1150, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1886, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1885, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1857, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1278 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(1,4),(2,0),(2,1),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_1880, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_171, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1862, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1873, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1279 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(3,0),(3,2),(4,1),(5,0),(5,1)]
    [⟨(6,-4), fromEight Layer8.r8_1863, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1883, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1280 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(1,4),(2,0),(2,1)]
    [⟨(0,4), fromEight Layer8.r8_1887, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_148, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1888, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1876, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1281 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,3),(2,0),(2,2),(3,2),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_1892, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1891, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1483, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_532, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1282 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,1),(1,3),(2,0),(2,2),(3,2)]
    [⟨(-4,4), fromEight Layer8.r8_717, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1894, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_597, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1398, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1889, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1760, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1893, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1740, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1895, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1464, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_534, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1892, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1201, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_298, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1283 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,1),(1,3),(2,0),(3,2)]
    [⟨(4,4), fromEight Layer8.r8_1889, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1284 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(3,0),(3,1),(3,2),(4,4)]
    [⟨(2,0), fromEight Layer8.r8_2362, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2430, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1824, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1285 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,3),(2,0),(2,2),(3,2),(3,3)]
    [⟨(4,8), fromEight Layer8.r8_1482, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_538, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1286 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,3),(2,0),(2,2),(3,2)]
    [⟨(-4,4), fromEight Layer8.r8_723, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_591, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1486, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1889, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2515, ⟨-1,1,10,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1462, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1287 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(2,2),(2,3),(3,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_830, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1890, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1898, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1741, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1504, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_806, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2395, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2533, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_540, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1825, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2364, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1195, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1288 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,2),(3,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_850, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1899, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1898, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1480, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1289 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,3),(2,0),(2,2),(3,2),(3,3),(4,4)]
    [⟨(4,8), fromEight Layer8.r8_1405, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1191, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2680, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1290 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,0),(2,2),(2,3),(3,2),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_1900, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1501, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1291 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,3),(2,0),(2,2),(2,3),(3,2),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_1900, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1891, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1898, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1423, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2534, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_542, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1292 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,0),(2,2),(3,2),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1487, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1892, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1899, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1900, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1440, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_543, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1199, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1293 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,0),(2,2),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_1893, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1901, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1448, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1899, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1294 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(2,0),(2,2),(2,3),(3,2)]
    [⟨(2,2), fromEight Layer8.r8_1895, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1901, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1418, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1900, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1295 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,2),(1,3),(2,0),(3,2)]
    [⟨(0,6), fromEight Layer8.r8_1756, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_1296 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,1),(2,2),(2,4),(3,0),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_1903, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_862, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1902, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1297 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(3,1),(3,2),(3,3),(4,1),(4,2)]
    [⟨(2,4), fromEight Layer8.r8_1906, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1905, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2517, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1002, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1904, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2421, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_1298 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,2),(2,4),(4,0)]
    [⟨(-4,4), fromEight Layer8.r8_2396, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1781, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2422, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1909, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1009, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1905, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1912, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1911, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1910, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1913, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_88, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1299 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,4),(3,3),(4,0)]
    [⟨(4,4), fromEight Layer8.r8_1910, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1300 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,4),(3,2),(4,0)]
    [⟨(0,8), fromEight Layer8.r8_1011, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1906, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2535, ⟨-1,-1,8,12,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_699, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1911, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_90, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1301 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,2),(2,4),(3,3),(4,0)]
    [⟨(0,8), fromEight Layer8.r8_1013, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1910, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1907, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1908, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1914, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1302 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(2,4),(4,0)]
    [⟨(0,8), fromEight Layer8.r8_1018, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1912, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1915, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1303 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,2),(2,4),(4,0),(4,2)]
    [⟨(0,8), fromEight Layer8.r8_1019, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1913, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1915, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1914, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1304 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(3,0),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1916, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1920, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1918, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2520, ⟨1,-1,-6,8,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1808, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_1305 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(3,0),(3,1),(3,3),(4,0),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_1923, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2523, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1916, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1306 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(3,0),(3,1),(4,0),(4,1),(4,3)]
    [⟨(4,0), fromEight Layer8.r8_1921, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1926, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1925, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2524, ⟨1,-1,-6,8,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1029, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_1307 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(3,0),(3,1),(3,2),(4,0),(4,1)]
    [⟨(4,2), fromEight Layer8.r8_1927, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2525, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1917, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2423, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_1308 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(3,0),(3,1),(3,2),(4,0),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_1906, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1929, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1931, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2526, ⟨1,-1,-4,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1919, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1309 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(3,0),(3,1),(4,0),(4,1)]
    [⟨(4,-2), fromEight Layer8.r8_1907, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1922, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1927, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2527, ⟨1,-1,-2,8,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1033, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_1310 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(3,0),(3,1),(3,3),(4,0),(4,1)]
    [⟨(4,0), fromEight Layer8.r8_1923, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1928, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2528, ⟨1,-1,-6,8,false,2⟩⟩] (by decide +kernel)

def r7_1311 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,0),(3,1),(4,0),(4,1)]
    [⟨(0,2), fromEight Layer8.r8_1932, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1924, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1930, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), fromEight Layer8.r8_2529, ⟨1,-1,-6,8,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1926, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1312 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,6),(2,2),(3,5),(4,0),(4,2),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1933, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1903, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1274, ⟨0,-1,0,12,false,2⟩⟩] (by decide +kernel)

def r7_1313 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,1),(1,3),(2,2),(4,0)]
    [⟨(-2,2), fromEight Layer8.r8_1776, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1038, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1925, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1935, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1909, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1934, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1314 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,3),(2,2),(3,3),(4,0)]
    [⟨(0,8), fromEight Layer8.r8_1039, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1934, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1315 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,3),(2,0),(2,2),(4,0)]
    [⟨(0,8), fromEight Layer8.r8_1041, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1935, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1926, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1314, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1936, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1316 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,2),(3,3),(4,0)]
    [⟨(-2,6), fromEight Layer8.r8_2424, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1934, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1927, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1910, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1937, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1317 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,1),(1,3),(2,2),(4,0)]
    [⟨(-2,2), fromEight Layer8.r8_1780, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1928, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1318 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,2),(3,2),(4,0)]
    [⟨(2,4), fromEight Layer8.r8_1929, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1911, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1319 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(2,0),(2,2),(4,0)]
    [⟨(0,0), fromEight Layer8.r8_1935, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1930, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1912, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1938, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1939, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1320 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,0),(1,2),(1,4),(3,4),(4,1)]
    [⟨(6,4), fromEight Layer8.r8_1940, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1321 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,3),(3,1),(3,3),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_1940, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1937, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1322 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,2),(1,4),(2,0),(3,3),(4,1)]
    [⟨(-2,2), fromEight Layer8.r8_213, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1931, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_699, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2536, ⟨-1,1,12,8,false,2⟩⟩] (by decide +kernel)

def r7_1323 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,0),(1,4),(2,3),(3,4),(4,1)]
    [] (by decide +kernel)

def r7_1324 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,0),(1,3),(2,2),(4,0),(4,3)]
    [] (by decide +kernel)

def r7_1325 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,3),(2,0),(2,2),(4,0),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1936, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1939, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1932, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1915, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1941, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1326 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,0),(1,4),(3,2),(3,4),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_1940, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1327 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(1,3),(2,1),(2,3),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1898, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_840, ⟨0,1,2,0,true,2⟩⟩] (by decide +kernel)

def r7_1328 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(3,2),(3,3),(4,1),(4,2),(4,3)]
    [⟨(2,4), fromEight Layer8.r8_1942, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1904, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2537, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1809, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_1329 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,0),(2,2),(3,2),(3,3),(4,1),(4,2)]
    [⟨(6,2), fromEight Layer8.r8_1905, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1330 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,0),(3,2),(3,3),(4,1),(4,2)]
    [⟨(-2,2), fromEight Layer8.r8_78, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_785, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2538, ⟨-1,-1,6,12,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1906, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1942, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1331 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(3,1),(4,0),(4,4)]
    [⟨(0,0), fromEight Layer8.r8_1045, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1909, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2398, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1943, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1332 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,3),(3,1),(4,4)]
    [⟨(2,2), fromEight Layer8.r8_1911, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_95, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2539, ⟨-1,-1,4,16,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1944, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_788, ⟨-1,0,10,8,false,2⟩⟩] (by decide +kernel)

def r7_1333 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(3,1),(4,2),(4,4)]
    [⟨(2,2), fromEight Layer8.r8_1912, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1944, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1946, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1945, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_1943, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1334 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,2),(2,4),(3,1),(4,4)]
    [⟨(2,2), fromEight Layer8.r8_1913, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1946, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1335 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,0),(2,4),(3,1),(4,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_1946, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1336 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(3,1),(3,2),(4,0),(4,1),(4,2)]
    [⟨(4,-2), fromEight Layer8.r8_1942, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1951, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1953, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1919, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2540, ⟨1,1,6,-4,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1810, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_1337 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1947, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_4, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1950, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1954, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1812, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_1338 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,2),(3,1),(3,4),(4,0),(4,1),(4,2)]
    [⟨(2,0), fromEight Layer8.r8_1954, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1948, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1952, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1811, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_1339 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,0),(2,2),(3,1),(4,0),(4,1)]
    [⟨(6,-2), fromEight Layer8.r8_5, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_1955, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1947, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1340 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,2),(3,1),(3,4),(4,0),(4,1)]
    [⟨(2,0), fromEight Layer8.r8_1955, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1948, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1341 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(3,1),(3,2),(4,0),(4,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_1956, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1925, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1949, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1342 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(3,1),(3,2),(4,0),(4,1)]
    [⟨(6,0), fromEight Layer8.r8_1930, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1956, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1343 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,4),(3,1),(3,2),(4,0),(4,1)]
    [⟨(3,5), fromEight Layer8.r8_2541, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_785, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1931, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1953, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_214, ⟨0,-1,8,10,true,2⟩⟩] (by decide +kernel)

def r7_1344 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(2,1),(3,0),(3,4),(4,1)]
    [] (by decide +kernel)

def r7_1345 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(1,2),(3,0),(3,4),(4,1)]
    [⟨(6,4), fromEight Layer8.r8_1960, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1346 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(1,2),(3,0),(3,2),(3,4)]
    [⟨(-2,0), fromEight Layer8.r8_1048, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1961, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1957, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1960, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2425, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1347 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(1,2),(3,0),(3,3),(3,4)]
    [] (by decide +kernel)

def r7_1348 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,0),(3,0),(3,2),(3,4),(4,1)]
    [⟨(2,4), fromEight Layer8.r8_1960, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1349 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(1,1),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,4), fromEight Layer8.r8_1963, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1523, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_32, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_1350 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(2,0),(2,1),(2,2),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1539, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1964, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1965, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_35, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_1351 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1964, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1967, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1540, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1615, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2553, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2556, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1966, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_792, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2543, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1051, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_34, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_1352 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1965, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1541, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1966, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_33, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_1353 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1963, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1967, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1583, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_786, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_37, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r7_1354 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(3,2)]
    [⟨(-2,4), fromEight Layer8.r8_700, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1322, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1969, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1542, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1614, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2554, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1769, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1964, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1968, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_669, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1052, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_42, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1355 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(2,0),(2,1),(2,3),(3,2)]
    [⟨(2,0), fromEight Layer8.r8_1543, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1968, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1506, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1965, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1356 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,3),(3,2)]
    [⟨(-2,0), fromEight Layer8.r8_551, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1968, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1545, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1605, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1874, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2555, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1966, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_714, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1053, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_41, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1895, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_683, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1357 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(1,3),(2,0),(2,2),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1613, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1971, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1964, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_40, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1546, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1358 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,2),(1,3),(2,0),(2,2),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1606, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1971, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1965, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_39, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1359 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(2,0),(2,2),(3,0),(3,1),(3,3)]
    [⟨(0,0), fromEight Layer8.r8_1056, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1889, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1582, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1970, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_892, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1869, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1360 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,1),(3,3)]
    [⟨(-4,4), fromEight Layer8.r8_1105, ⟨0,1,6,4,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1171, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_1656, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1442, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_490, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_14, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2045, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2491, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1058, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1548, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_553, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2645, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_116, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2442, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2552, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_2061, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_2054, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1464, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_43, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1968, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1870, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2200, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_2392, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), fromEight Layer8.r8_2425, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2546, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2558, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2563, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_1116, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1971, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1973, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_679, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2562, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_2049, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_1398, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1582, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1597, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_237, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1778, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_354, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_712, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1873, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2298, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,-2), fromEight Layer8.r8_355, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1784, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_713, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2433, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2609, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1361 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,2),(2,3),(3,3)]
    [⟨(0,4), fromEight Layer8.r8_1549, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1969, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_703, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1973, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1564, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1362 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,3),(1,1),(2,0),(2,1),(2,2)]
    [⟨(0,4), fromEight Layer8.r8_1975, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1526, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1974, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_50, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1363 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,3),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), fromEight Layer8.r8_1973, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1528, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_731, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1364 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), fromEight Layer8.r8_1979, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_52, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1365 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,3),(1,1),(1,2),(2,0),(2,1)]
    [⟨(-2,4), fromEight Layer8.r8_100, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1981, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1531, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2566, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1974, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1980, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1366 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,3),(1,1),(2,0),(2,1),(2,3)]
    [⟨(2,0), fromEight Layer8.r8_1533, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1980, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1367 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1)]
    [⟨(-2,2), fromEight Layer8.r8_1972, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1534, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1981, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1975, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1368 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1)]
    [⟨(0,2), fromEight Layer8.r8_1981, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1536, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1572, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1977, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1369 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-4,2), fromEight Layer8.r8_125, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1985, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_99, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_685, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1974, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1986, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2569, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2585, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1885, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1554, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1611, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1888, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2446, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2575, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2586, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1984, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2547, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1066, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1964, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1370 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(2,2)]
    [⟨(0,0), fromEight Layer8.r8_1975, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1557, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1986, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1578, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_54, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1371 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3)]
    [⟨(-2,0), fromEight Layer8.r8_999, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1587, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_75, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1368, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1976, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1984, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1981, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2587, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1561, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1603, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1872, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2447, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2578, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2588, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_919, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2548, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2584, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1067, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_53, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1966, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1982, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1901, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2415, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_681, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1372 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,3),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,-2), fromEight Layer8.r8_688, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1985, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1969, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1560, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1607, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2579, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1587, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_794, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1373 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-2,0), fromEight Layer8.r8_1523, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1969, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_63, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_664, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1977, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1986, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2570, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2583, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2450, ⟨1,1,-4,6,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1887, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1562, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1569, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1886, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2448, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2580, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2573, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1981, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_782, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2549, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1967, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1983, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_192, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1374 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,3),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,4), fromEight Layer8.r8_68, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1983, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1553, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1628, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1375 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(2,3)]
    [⟨(-6,2), fromEight Layer8.r8_2041, ⟨1,0,6,6,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_1385, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_843, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_1956, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_2478, ⟨1,0,2,4,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2518, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1628, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1987, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_67, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1065, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_2590, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2593, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_1447, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1980, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1977, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1764, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2428, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,-1), fromEight Layer8.r8_2466, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2572, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2591, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2452, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1119, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1150, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1568, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1596, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1876, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2449, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2582, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2592, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_1450, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1984, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_670, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_671, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_117, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2550, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2589, ⟨-1,1,10,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1068, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_62, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1968, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1963, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1775, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2455, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1418, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1141, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_1359, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_2471, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_1111, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2037, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1376 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,-2), fromEight Layer8.r8_781, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1967, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1567, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1985, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1987, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1377 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,1),(1,2),(2,2),(3,2)]
    [⟨(0,2), fromEight Layer8.r8_1591, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1970, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1987, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1982, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_1378 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,1),(2,3),(3,2),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_1988, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1379 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,1),(2,0),(2,1),(2,2),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1224, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1989, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1990, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1991, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1401, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1380 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(2,1),(2,2),(2,4),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_555, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1514, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1994, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1995, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1414, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1900, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_636, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1381 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(2,1),(2,2),(2,4)]
    [⟨(-4,4), fromEight Layer8.r8_1220, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_554, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1996, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1743, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1512, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2597, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_846, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1997, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2603, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1415, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1994, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1901, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1382 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,3),(2,1),(2,2),(2,4)]
    [⟨(-4,4), fromEight Layer8.r8_1221, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1909, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_557, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1889, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1998, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1744, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1999, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1463, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2598, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2280, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_847, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1997, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_856, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2604, ⟨-1,1,12,4,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1419, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1759, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2271, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1995, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1895, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_590, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_297, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1234, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1383 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(1,1),(2,1),(2,2),(3,6)]
    [⟨(-4,4), fromEight Layer8.r8_1223, ⟨1,0,4,12,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2000, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1420, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1384 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,3),(2,2),(2,3),(3,4)]
    [⟨(-2,2), fromEight Layer8.r8_2376, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_628, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1898, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1421, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_793, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2605, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2396, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2001, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_849, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1994, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1763, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1745, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1385 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(1,3),(2,1),(2,3),(3,4)]
    [⟨(-2,4), fromEight Layer8.r8_1227, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_570, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1891, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1424, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2001, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1995, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1749, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_606, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1386 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,3),(1,1),(1,2),(1,3),(2,4)]
    [⟨(-2,2), fromEight Layer8.r8_583, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2001, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1755, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1426, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2606, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_1997, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2002, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1387 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,6),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,0), fromEight Layer8.r8_1219, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1436, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1388 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,2),(2,3),(3,2),(3,4),(4,1)]
    [⟨(-6,4), fromEight Layer8.r8_2654, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1325, ⟨0,1,2,4,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_224, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(-2,12), fromEight Layer8.r8_1355, ⟨1,0,2,12,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_654, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2408, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2003, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_627, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_349, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2397, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2653, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2289, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2003, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_850, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2283, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2700, ⟨-1,0,8,14,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2404, ⟨1,-1,6,14,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2600, ⟨-1,-1,6,14,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_232, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_607, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1766, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1745, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2401, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_559, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_2680, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(10,-4), fromEight Layer8.r8_1342, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2284, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_375, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(12,10), fromEight Layer8.r8_1427, ⟨0,-1,10,12,true,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2697, ⟨0,-1,0,14,false,2⟩⟩] (by decide +kernel)

def r7_1389 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,2),(2,3),(3,2),(3,4)]
    [⟨(-6,4), fromEight Layer8.r8_1263, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1690, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2380, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1236, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1191, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,12), fromEight Layer8.r8_2073, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_629, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_1899, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2407, ⟨-1,-1,14,2,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1769, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1994, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1437, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_795, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_1620, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2607, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2398, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2005, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_851, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_2282, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2601, ⟨-1,-1,2,14,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1511, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2004, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1752, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2003, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_580, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2554, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1390 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,2),(2,3),(3,1),(3,2),(3,4)]
    [⟨(2,4), fromEight Layer8.r8_2004, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2002, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1751, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1766, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1391 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(2,1),(2,2),(2,3),(3,2),(3,4)]
    [⟨(0,2), fromEight Layer8.r8_609, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2005, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1438, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2002, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1753, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2003, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_581, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1392 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1614, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_611, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_565, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2006, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1749, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2003, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_632, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1610, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_566, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1613, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1393 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,3),(3,1),(3,2),(3,4)]
    [⟨(2,8), fromEight Layer8.r8_1439, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1998, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2004, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1394 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,2)]
    [⟨(-6,4), fromEight Layer8.r8_667, ⟨1,0,6,6,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_2295, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2334, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_666, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_227, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_226, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1964, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2006, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1454, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_1615, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-1,1), fromEight Layer8.r8_1894, ⟨-1,-1,8,2,true,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_1998, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_855, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_668, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_587, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2344, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1758, ⟨-1,-1,8,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2005, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_1750, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2338, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_573, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_912, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_913, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_852, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_1995, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_1892, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2373, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1611, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1441, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1229, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_1856, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_797, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2303, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1026, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1602, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_300, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_402, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_757, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r7_1395 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,2),(1,3),(2,2),(2,4),(3,1)]
    [⟨(-2,6), fromEight Layer8.r8_2003, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1996, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1444, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2005, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_812, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1505, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2007, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1747, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_561, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1226, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2372, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1396 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(1,3),(2,1),(2,2),(2,4),(3,1)]
    [⟨(-2,6), fromEight Layer8.r8_1766, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2007, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2001, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1746, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1890, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_560, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1225, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_1397 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,1),(1,2),(1,3),(2,2),(2,4),(3,1)]
    [⟨(-2,2), fromEight Layer8.r8_617, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2003, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2005, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1445, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2285, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_798, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1481, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2001, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1748, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_562, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1227, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2371, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1398 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,2),(1,3),(2,1),(2,2),(2,4)]
    [⟨(-2,6), fromEight Layer8.r8_2004, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1447, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1997, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1503, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1754, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2007, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_582, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1231, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_1399 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-8,4), fromEight Layer8.r8_1258, ⟨0,1,0,8,true,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_2509, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_1687, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2384, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_1232, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_274, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(-4,12), fromEight Layer8.r8_1492, ⟨0,1,12,4,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_584, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_1893, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2005, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,10), fromEight Layer8.r8_2256, ⟨0,1,10,2,false,2⟩⟩,
     ⟨(-1,3), fromEight Layer8.r8_2403, ⟨-1,-1,12,0,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_1757, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1997, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_1449, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_803, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,12), fromEight Layer8.r8_992, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2602, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2608, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,7), fromEight Layer8.r8_2399, ⟨-1,-1,0,12,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2288, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_854, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_854, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_2288, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2399, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2608, ⟨-1,-1,0,12,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2602, ⟨-1,-1,0,12,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_992, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_803, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1449, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1997, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_1757, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2403, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2256, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2005, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_1893, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_584, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_1492, ⟨0,-1,4,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_274, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1232, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2384, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1687, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2509, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_1258, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

def r7_1400 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,3),(2,1),(2,2),(2,4),(3,1)]
    [⟨(0,8), fromEight Layer8.r8_1452, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1995, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2007, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1502, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_569, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1228, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_1401 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,1),(2,0),(2,1),(2,2),(2,4)]
    [⟨(-4,8), fromEight Layer8.r8_2011, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1241, ⟨0,-1,12,4,true,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2010, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2008, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2009, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1472, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_1991, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1402 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,1),(1,3),(2,0),(2,1),(2,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_2012, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1474, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1403 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,6),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(10,2), fromEight Layer8.r8_1475, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2012, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1404 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,2),(2,2),(3,2),(3,4),(4,1)]
    [⟨(-6,4), fromEight Layer8.r8_2655, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_1344, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1343, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_234, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2287, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(-2,12), fromEight Layer8.r8_1354, ⟨1,0,2,12,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_626, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2402, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1768, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_1767, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_608, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,10), fromEight Layer8.r8_345, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,12), fromEight Layer8.r8_346, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,7), fromEight Layer8.r8_2405, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_2695, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2003, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2003, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2695, ⟨-1,0,8,14,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_2405, ⟨1,-1,6,14,true,2⟩⟩,
     ⟨(6,-4), fromEight Layer8.r8_346, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_345, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_608, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1767, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_1768, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2402, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_626, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(10,-4), fromEight Layer8.r8_1354, ⟨-1,0,10,4,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2287, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_234, ⟨-1,0,10,8,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_1343, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,10), fromEight Layer8.r8_1344, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2655, ⟨-1,0,14,8,false,2⟩⟩] (by decide +kernel)

def r7_1405 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(2,1),(3,0),(3,1),(3,2),(3,4),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_2015, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1136, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1406 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,5),(1,0),(1,1),(1,2),(2,1),(3,0),(5,2)]
    [⟨(0,2), fromEight Layer8.r8_2019, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2017, ⟨-1,0,10,10,false,2⟩⟩] (by decide +kernel)

def r7_1407 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,3),(2,5),(3,4),(4,3),(4,4),(5,0)]
    [⟨(4,2), fromEight Layer8.r8_2020, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_2017, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1408 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(2,5),(3,4),(4,2),(5,0)]
    [⟨(8,6), fromEight Layer8.r8_2025, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_415, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1409 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(4,0),(4,2),(4,4),(5,3),(5,4),(6,2)]
    [⟨(4,4), fromEight Layer8.r8_2030, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1374, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1410 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,2),(1,6),(2,0),(2,2),(4,1)]
    [⟨(0,0), fromEight Layer8.r8_1086, ⟨0,-1,12,8,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2031, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1411 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(2,0),(2,2),(2,4),(4,2),(6,4)]
    [⟨(0,4), fromEight Layer8.r8_526, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(12,0), fromEight Layer8.r8_1902, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1412 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,0),(2,3),(4,1),(4,3),(5,2),(6,3)]
    [⟨(8,10), fromEight Layer8.r8_2034, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_1089, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1413 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(2,0),(2,4),(3,4),(3,5),(4,4),(4,6)]
    [⟨(4,12), fromEight Layer8.r8_1245, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2035, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1414 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,1),(2,2),(2,6),(3,3),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_2539, ⟨1,0,0,12,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2274, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1415 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,4),(2,2),(2,6),(3,3),(4,0)]
    [⟨(-2,10), fromEight Layer8.r8_1458, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_2279, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1416 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(3,0),(3,3),(4,0),(4,1),(5,0),(5,2)]
    [⟨(4,2), fromEight Layer8.r8_2039, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2038, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_1799, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r7_1417 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(3,3),(4,0),(4,1),(5,0),(5,2)]
    [⟨(2,-2), fromEight Layer8.r8_2040, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_594, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2039, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2640, ⟨-1,1,14,4,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1299, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1418 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(3,4),(4,1),(4,2),(5,1),(5,3)]
    [⟨(4,4), fromEight Layer8.r8_2040, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1419 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(2,0),(2,2),(2,5),(3,0),(3,1)]
    [⟨(2,2), fromEight Layer8.r8_2042, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1420 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(4,0),(4,2),(4,5),(5,3)]
    [⟨(4,4), fromEight Layer8.r8_2045, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1421 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,3),(0,4),(0,5),(1,4),(2,5),(3,3)]
    [⟨(-2,8), fromEight Layer8.r8_2048, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2047, ⟨-1,0,6,10,false,2⟩⟩] (by decide +kernel)

def r7_1422 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,2),(3,0),(3,1),(3,3),(5,1),(5,3)]
    [⟨(8,4), fromEight Layer8.r8_2049, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1423 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,0),(2,1),(2,5),(4,3),(4,5),(5,2)]
    [⟨(4,6), fromEight Layer8.r8_2061, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1424 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,0),(1,3),(1,5),(2,2),(3,3),(3,5)]
    [⟨(4,8), fromEight Layer8.r8_2054, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1425 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(0,4),(2,0),(2,2),(2,5),(3,3)]
    [⟨(-4,4), fromEight Layer8.r8_2045, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_1803, ⟨1,0,2,10,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2056, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2060, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2062, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_468, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1426 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(2,1),(2,2),(3,0),(4,3),(5,1)]
    [⟨(2,-2), fromEight Layer8.r8_2063, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1804, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2060, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2641, ⟨-1,1,14,6,false,2⟩⟩] (by decide +kernel)

def r7_1427 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,6),(1,1),(2,0),(2,2),(4,2)]
    [⟨(0,0), fromEight Layer8.r8_1252, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2065, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1428 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,3),(2,0),(2,2),(2,3),(2,4),(6,4)]
    [⟨(0,8), fromEight Layer8.r8_1253, ⟨0,-1,8,12,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_1489, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1989, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2066, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2067, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1429 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,3),(2,4),(2,6),(3,5),(4,0),(4,4)]
    [⟨(2,10), fromEight Layer8.r8_1490, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2068, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1254, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1430 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(2,4),(2,6),(3,5),(4,0),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_2069, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1255, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1431 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(2,4),(2,6),(3,5),(4,0),(4,4),(6,3)]
    [⟨(4,4), fromEight Layer8.r8_2071, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1256, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1432 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(4,8), fromEight Layer8.r8_2072, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1491, ⟨0,1,12,0,false,2⟩⟩] (by decide +kernel)

def r7_1433 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(2,0),(2,2),(3,2),(3,3),(4,2),(4,4)]
    [⟨(2,6), fromEight Layer8.r8_2073, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2074, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1492, ⟨0,1,12,0,false,2⟩⟩] (by decide +kernel)

def r7_1434 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(2,2),(3,2),(4,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1280, ⟨1,0,4,12,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2077, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2073, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1354, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1435 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(3,2),(3,3),(4,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1264, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2073, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1355, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1436 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,3),(2,0),(3,2),(4,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1281, ⟨1,0,4,12,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2078, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1356, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1437 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(2,4),(3,2),(4,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1279, ⟨1,0,4,12,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2078, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2077, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1357, ⟨1,0,0,12,true,2⟩⟩] (by decide +kernel)

def r7_1438 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,2),(2,6),(3,3),(4,0),(6,2)]
    [⟨(2,-2), fromEight Layer8.r8_2705, ⟨-1,0,12,12,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1292, ⟨0,-1,12,12,true,2⟩⟩] (by decide +kernel)

def r7_1439 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,4),(3,3),(3,4),(4,2),(4,4),(6,2)]
    [⟨(4,4), fromEight Layer8.r8_2084, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_2081, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1440 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,6),(1,2),(1,3),(2,0),(2,2),(4,2)]
    [⟨(2,2), fromEight Layer8.r8_2066, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2088, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1441 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,2),(2,4),(3,5),(4,3),(6,4)]
    [⟨(8,4), fromEight Layer8.r8_2110, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_2114, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1442 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(2,4),(2,6),(3,2),(4,0),(4,4)]
    [⟨(4,4), fromEight Layer8.r8_2112, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2114, ⟨0,1,12,0,false,2⟩⟩] (by decide +kernel)

def r7_1443 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,1),(2,4),(2,6),(3,3),(4,0)]
    [⟨(2,-2), fromEight Layer8.r8_2713, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2116, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,8), fromEight Layer8.r8_1283, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1444 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,2),(2,4),(3,3),(3,4),(4,4),(6,2)]
    [⟨(6,10), fromEight Layer8.r8_2082, ⟨-1,0,12,10,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2117, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2084, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1445 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(2,2),(2,6),(4,0)]
    [⟨(2,2), fromEight Layer8.r8_2119, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2095, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2118, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1446 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(3,3),(4,0),(5,2),(6,4)]
    [⟨(4,12), fromEight Layer8.r8_1284, ⟨0,-1,12,12,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2120, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,2), fromEight Layer8.r8_2714, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r7_1447 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(2,6),(3,3),(4,5),(6,4)]
    [⟨(8,0), fromEight Layer8.r8_1293, ⟨-1,0,12,0,true,2⟩⟩,
     ⟨(10,14), fromEight Layer8.r8_2641, ⟨-1,0,12,0,true,2⟩⟩] (by decide +kernel)

def r7_1448 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,6),(1,3),(2,0),(2,4),(2,5),(4,2),(4,4)]
    [⟨(-4,4), fromEight Layer8.r8_1282, ⟨1,0,4,12,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2120, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2116, ⟨-1,0,8,12,false,2⟩⟩,
     ⟨(6,14), fromEight Layer8.r8_2707, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1449 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,2),(2,0),(2,2),(2,3),(3,2)]
    [⟨(2,6), fromEight Layer8.r8_1602, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1966, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1450 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,3),(3,2)]
    [⟨(2,6), fromEight Layer8.r8_1595, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1968, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1451 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,2),(2,0),(2,2),(2,3),(3,2),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_1590, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1868, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1970, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,5), fromEight Layer8.r8_2642, ⟨-1,1,12,6,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2345, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_1452 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,2),(2,0),(2,2),(2,3),(3,2)]
    [⟨(2,6), fromEight Layer8.r8_1593, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_1871, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_1971, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1453 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,2),(1,0),(1,1),(2,1),(2,2),(3,0)]
    [⟨(0,2), fromEight Layer8.r8_1592, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_1974, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1984, ⟨0,-1,4,6,true,2⟩⟩] (by decide +kernel)

def r7_1454 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,5),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-8,8), fromEight Layer8.r8_2057, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(-6,-2), fromEight Layer8.r8_2616, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(-6,2), fromEight Layer8.r8_866, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-6,6), fromEight Layer8.r8_1475, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_447, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(-6,10), fromEight Layer8.r8_61, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(-4,0), fromEight Layer8.r8_2727, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(-4,8), fromEight Layer8.r8_1165, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(-4,12), fromEight Layer8.r8_59, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), fromEight Layer8.r8_2533, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_2453, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,2), fromEight Layer8.r8_2139, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2154, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2162, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_1795, ⟨0,1,10,2,false,2⟩⟩,
     ⟨(-1,5), fromEight Layer8.r8_2157, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(0,-4), fromEight Layer8.r8_2733, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_1092, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2130, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2160, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2166, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_2124, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_991, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_70, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2146, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2159, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2165, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1978, ⟨-1,-1,12,4,true,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2136, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(3,5), fromEight Layer8.r8_2153, ⟨-1,1,12,8,false,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2732, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2156, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2164, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), fromEight Layer8.r8_1600, ⟨1,1,8,-4,false,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2128, ⟨-1,-1,4,12,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2323, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_1305, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2155, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2163, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,7), fromEight Layer8.r8_2158, ⟨-1,1,14,8,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2509, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2132, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2152, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2161, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_1404, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1335, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2149, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,10), fromEight Layer8.r8_1137, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_287, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,14), fromEight Layer8.r8_2046, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_240, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(12,12), fromEight Layer8.r8_19, ⟨-1,0,12,0,true,2⟩⟩,
     ⟨(14,2), fromEight Layer8.r8_1789, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(14,6), fromEight Layer8.r8_2537, ⟨-1,0,14,10,false,2⟩⟩] (by decide +kernel)

def r7_1455 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(-10,8), fromEight Layer8.r8_2044, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(-8,-2), fromEight Layer8.r8_1096, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-8,2), fromEight Layer8.r8_1251, ⟨0,1,0,8,true,2⟩⟩,
     ⟨(-8,6), fromEight Layer8.r8_1210, ⟨1,0,8,0,false,2⟩⟩,
     ⟨(-8,8), fromEight Layer8.r8_392, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(-8,10), fromEight Layer8.r8_52, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(-6,0), fromEight Layer8.r8_2019, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-6,8), fromEight Layer8.r8_1148, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(-4,-2), fromEight Layer8.r8_2119, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(-4,2), fromEight Layer8.r8_2140, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,4), fromEight Layer8.r8_2169, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2177, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-3,5), fromEight Layer8.r8_2172, ⟨-1,1,10,10,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1094, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2155, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2175, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), fromEight Layer8.r8_2181, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_992, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_71, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2148, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2174, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), fromEight Layer8.r8_2180, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), fromEight Layer8.r8_1979, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), fromEight Layer8.r8_2137, ⟨-1,1,10,10,false,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2168, ⟨-1,1,10,10,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2171, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2179, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_1601, ⟨1,1,10,-2,false,2⟩⟩,
     ⟨(3,3), fromEight Layer8.r8_2129, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2324, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1304, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2144, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2178, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1128, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2529, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,3), fromEight Layer8.r8_2126, ⟨1,1,10,-2,false,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_2173, ⟨-1,1,12,10,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2507, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_1774, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2133, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2167, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2176, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,12), fromEight Layer8.r8_1478, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2690, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1334, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2127, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2150, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1164, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,12), fromEight Layer8.r8_448, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,14), fromEight Layer8.r8_2058, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,4), fromEight Layer8.r8_2727, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_60, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2643, ⟨0,-1,0,12,false,2⟩⟩,
     ⟨(12,6), fromEight Layer8.r8_1436, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1456 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,5),(1,0),(1,1),(2,1),(2,3)]
    [⟨(2,4), fromEight Layer8.r8_2148, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1457 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,5),(2,0),(2,1),(3,1),(3,3)]
    [⟨(2,6), fromEight Layer8.r8_2186, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2155, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1458 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,5),(1,0),(1,1),(2,1),(2,3)]
    [⟨(-4,2), fromEight Layer8.r8_2142, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), fromEight Layer8.r8_2187, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2186, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), fromEight Layer8.r8_996, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_74, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2174, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2325, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(4,0), fromEight Layer8.r8_1306, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1127, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1337, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1459 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,5),(3,0),(3,1),(4,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_2187, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2177, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2123, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

def r7_1460 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,3),(2,5),(3,0),(3,1),(4,1)]
    [⟨(6,4), fromEight Layer8.r8_2183, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2187, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1461 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,4),(2,5),(2,6),(3,5),(4,2),(4,6)]
    [⟨(2,10), fromEight Layer8.r8_2188, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_2128, ⟨0,1,12,0,false,2⟩⟩] (by decide +kernel)

def r7_1462 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(3,0),(3,1),(3,3),(4,1),(4,2),(5,1)]
    [⟨(6,4), fromEight Layer8.r8_2189, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2131, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2471, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1463 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(3,2),(3,4),(4,2),(4,3),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_2193, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2192, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2191, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2190, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2132, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2473, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1464 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(3,1),(3,3),(4,1),(4,2),(5,1)]
    [⟨(6,-2), fromEight Layer8.r8_2192, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2134, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2472, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1465 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,2),(3,1),(3,3),(4,1),(4,2),(5,1)]
    [⟨(8,0), fromEight Layer8.r8_2135, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2474, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1466 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(3,2),(3,3),(4,2),(4,3),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_2195, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2190, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,5), fromEight Layer8.r8_2188, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2143, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1097, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_1308, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_1467 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,3),(3,0),(3,2),(4,2),(4,3),(5,2)]
    [⟨(6,8), fromEight Layer8.r8_2191, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2155, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1468 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,2),(4,2),(4,3),(5,2)]
    [⟨(2,8), fromEight Layer8.r8_2197, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2195, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2156, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1469 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(3,0),(3,2),(4,2),(4,3),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_2197, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2192, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2161, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1470 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,2),(3,0),(3,2),(4,2),(4,3),(5,2)]
    [⟨(6,8), fromEight Layer8.r8_2193, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2164, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1471 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,1),(4,1),(4,2),(5,1)]
    [⟨(6,4), fromEight Layer8.r8_2196, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2194, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2174, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r7_1472 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,1),(1,5),(2,0),(2,2),(3,1)]
    [⟨(0,0), fromEight Layer8.r8_1098, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2198, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2199, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2130, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1473 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,3),(1,5),(2,0),(3,1),(3,3)]
    [⟨(-2,6), fromEight Layer8.r8_2201, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2200, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1126, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1348, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1474 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(5,3)]
    [⟨(-2,6), fromEight Layer8.r8_1020, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(0,0), fromEight Layer8.r8_2482, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2131, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2204, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2205, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1475 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(5,2)]
    [⟨(2,2), fromEight Layer8.r8_2138, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2212, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2213, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2214, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1476 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,5),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), fromEight Layer8.r8_1099, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2217, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2143, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2216, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2202, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1477 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,5),(1,0),(1,2),(2,1),(2,2),(2,3)]
    [⟨(-4,6), fromEight Layer8.r8_2220, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), fromEight Layer8.r8_1100, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2216, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2219, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2144, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2218, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2327, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2511, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1338, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1478 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,5),(2,0),(2,2),(3,1),(3,2)]
    [⟨(4,2), fromEight Layer8.r8_2145, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1479 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,5),(1,0),(2,1),(2,2),(2,3)]
    [⟨(-4,6), fromEight Layer8.r8_2221, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2219, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1125, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1339, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1480 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(5,2)]
    [⟨(0,6), fromEight Layer8.r8_1101, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2146, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2198, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2212, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2204, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), fromEight Layer8.r8_2222, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2223, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2224, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,-2), fromEight Layer8.r8_2225, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2226, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1481 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(1,3),(2,2),(2,3),(3,0),(5,3)]
    [⟨(2,4), fromEight Layer8.r8_2147, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_1482 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(5,2)]
    [⟨(-2,0), fromEight Layer8.r8_2328, ⟨0,-1,4,10,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_1102, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(2,-4), fromEight Layer8.r8_1347, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_1777, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2148, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2213, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2205, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2222, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2227, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2228, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1483 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,3),(2,5),(3,0),(3,4),(4,3)]
    [⟨(4,8), fromEight Layer8.r8_2152, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2229, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1104, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1484 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,3),(1,5),(2,0),(2,4),(3,3),(4,3)]
    [⟨(2,8), fromEight Layer8.r8_2154, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2230, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1103, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_1485 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(1,5),(2,0),(2,4),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_2233, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2206, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2231, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2156, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2232, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2223, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_86, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1105, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1794, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_1486 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,3),(1,5),(2,0),(2,4),(3,2),(3,3)]
    [⟨(2,8), fromEight Layer8.r8_2160, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2234, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1106, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1487 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,3),(1,5),(2,0),(2,4),(3,3)]
    [⟨(2,8), fromEight Layer8.r8_2163, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2235, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_1107, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_1488 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,2),(1,4),(2,3),(2,5),(3,0),(3,4)]
    [⟨(-2,8), fromEight Layer8.r8_1345, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2207, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2167, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2236, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1489 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(1,5),(2,0),(2,4),(4,3)]
    [⟨(-2,6), fromEight Layer8.r8_2208, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2169, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2237, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1490 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(1,5),(2,0),(2,4)]
    [⟨(-2,6), fromEight Layer8.r8_2209, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2218, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2171, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2238, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2231, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2239, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1491 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,3),(1,5),(2,0),(2,4),(3,2)]
    [⟨(-2,6), fromEight Layer8.r8_2210, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2175, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2240, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1492 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(0,4),(1,3),(1,5),(2,0),(2,4)]
    [⟨(-2,6), fromEight Layer8.r8_2211, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2178, ⟨-1,0,4,10,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2241, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1493 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,0),(4,0),(4,2),(5,1)]
    [⟨(0,4), fromEight Layer8.r8_1125, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2243, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2242, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2227, ⟨-1,0,10,4,false,2⟩⟩,
     ⟨(8,-4), fromEight Layer8.r8_2215, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(8,8), fromEight Layer8.r8_1349, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_1494 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,0),(2,4),(3,2),(4,2),(4,4),(5,3)]
    [⟨(4,4), fromEight Layer8.r8_2243, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2228, ⟨-1,0,10,8,false,2⟩⟩] (by decide +kernel)

def r7_1495 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,5),(3,0),(4,1),(4,3),(5,3)]
    [] (by decide +kernel)

def r7_1496 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(0,5),(1,0),(2,1),(2,3),(3,3)]
    [⟨(-4,6), fromEight Layer8.r8_2245, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2236, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(4,10), fromEight Layer8.r8_1122, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_1346, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1497 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,5),(3,0),(4,1),(4,3),(5,3)]
    [⟨(4,6), fromEight Layer8.r8_2245, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1498 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,1),(2,3),(2,5),(3,0),(4,1),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_2246, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2237, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1123, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_2681, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r7_1499 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(2,1),(2,5),(3,0),(4,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_2246, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1500 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(2,1),(2,5),(3,0),(3,3),(4,1),(4,3)]
    [⟨(4,6), fromEight Layer8.r8_2247, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2239, ⟨-1,0,8,10,false,2⟩⟩] (by decide +kernel)

def r7_1501 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(3,0),(3,2),(3,5),(4,3),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_2248, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1502 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(3,0),(3,2),(3,3),(3,4),(4,3),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_2253, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), fromEight Layer8.r8_2252, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), fromEight Layer8.r8_2251, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2202, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2190, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,0), fromEight Layer8.r8_1109, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2481, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1503 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,3),(3,1),(3,2),(3,3),(4,2),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_2254, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2478, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1504 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(1,3),(3,1),(3,2),(3,3),(4,2),(5,1)]
    [⟨(4,4), fromEight Layer8.r8_2256, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), fromEight Layer8.r8_2252, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(10,6), fromEight Layer8.r8_2480, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_1505 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(2,4),(5,3)]
    [⟨(0,0), fromEight Layer8.r8_2493, ⟨0,-1,8,10,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2204, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2257, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1506 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(3,1),(5,3)]
    [⟨(0,0), fromEight Layer8.r8_2491, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(2,0), fromEight Layer8.r8_1780, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2205, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2249, ⟨-1,0,10,6,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2258, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2259, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1507 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,1),(2,0),(2,2),(2,3),(4,2),(5,3)]
    [⟨(0,0), fromEight Layer8.r8_2494, ⟨0,-1,6,10,true,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2257, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), fromEight Layer8.r8_2259, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1508 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,4),(2,3),(2,5),(3,0),(4,3)]
    [⟨(0,10), fromEight Layer8.r8_2485, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2261, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1509 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,4),(2,3),(2,5),(3,0),(4,3),(5,3)]
    [⟨(0,10), fromEight Layer8.r8_2502, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2262, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1510 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,4),(2,2),(2,3),(2,5),(3,0),(4,3)]
    [⟨(0,2), fromEight Layer8.r8_2264, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2500, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2263, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2265, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2206, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1511 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,4),(2,3),(2,5),(3,0),(4,2),(4,3)]
    [⟨(0,10), fromEight Layer8.r8_2504, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2266, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1512 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(1,1),(1,4),(2,3),(2,5),(3,0),(4,3)]
    [⟨(0,10), fromEight Layer8.r8_2501, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2267, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1513 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,2),(1,4),(2,3),(2,5),(3,0)]
    [⟨(-2,4), fromEight Layer8.r8_2260, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), fromEight Layer8.r8_2269, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2483, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2254, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2270, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2207, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1514 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,3),(1,4),(2,1),(2,3),(2,5),(3,0)]
    [⟨(0,10), fromEight Layer8.r8_2486, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2270, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2261, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1515 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,3),(1,4),(2,2),(2,3),(2,5),(3,0)]
    [⟨(0,10), fromEight Layer8.r8_2495, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2271, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), fromEight Layer8.r8_2264, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1516 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(2,2),(2,3),(3,1),(4,4),(6,0)]
    [⟨(2,10), fromEight Layer8.r8_93, ⟨0,-1,10,12,true,2⟩⟩,
     ⟨(4,-4), fromEight Layer8.r8_2274, ⟨1,0,0,4,false,2⟩⟩] (by decide +kernel)

def r7_1517 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(2,2),(3,0),(3,2),(3,3),(4,3),(5,2)]
    [⟨(2,8), fromEight Layer8.r8_2276, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), fromEight Layer8.r8_2195, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1518 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(3,0),(3,2),(3,3),(4,3),(5,2)]
    [⟨(4,4), fromEight Layer8.r8_2276, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2252, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1519 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(2,0),(2,2),(3,1),(3,2),(4,2),(5,1)]
    [⟨(0,4), fromEight Layer8.r8_1124, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2278, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2277, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2255, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), fromEight Layer8.r8_2219, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2196, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1520 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,0),(2,1),(2,2),(3,0),(3,2),(5,2)]
    [⟨(2,4), fromEight Layer8.r8_2227, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), fromEight Layer8.r8_2258, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2280, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1521 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(2,4),(3,2),(3,3),(3,5),(4,0),(5,3)]
    [⟨(2,2), fromEight Layer8.r8_2281, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1522 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,3),(2,5),(3,0),(4,3),(5,3)]
    [] (by decide +kernel)

def r7_1523 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,2),(1,4),(2,3),(2,5),(3,0),(4,3)]
    [] (by decide +kernel)

def r7_1524 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(1,4),(2,1),(2,3),(2,5),(3,0),(4,3)]
    [⟨(0,6), fromEight Layer8.r8_2261, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1525 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(1,5),(2,0),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_2283, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2263, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2282, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2231, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1526 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,2),(1,3),(1,5),(2,0),(2,2),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_2284, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,4), fromEight Layer8.r8_2282, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2285, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2232, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1527 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,2),(2,3),(2,5),(3,0),(4,3)]
    [⟨(-6,4), fromEight Layer8.r8_2693, ⟨0,1,0,6,true,2⟩⟩,
     ⟨(-4,10), fromEight Layer8.r8_1429, ⟨0,1,10,4,false,2⟩⟩,
     ⟨(-2,-4), fromEight Layer8.r8_2640, ⟨-1,0,8,4,true,2⟩⟩,
     ⟨(-2,4), fromEight Layer8.r8_2281, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2248, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(0,6), fromEight Layer8.r8_2264, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), fromEight Layer8.r8_2512, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(1,5), fromEight Layer8.r8_2279, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(2,-2), fromEight Layer8.r8_2621, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), fromEight Layer8.r8_2283, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), fromEight Layer8.r8_2276, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(3,1), fromEight Layer8.r8_2125, ⟨-1,-1,14,6,true,2⟩⟩,
     ⟨(4,-6), fromEight Layer8.r8_1054, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,2), fromEight Layer8.r8_2287, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2197, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,14), fromEight Layer8.r8_2708, ⟨1,0,0,14,true,2⟩⟩,
     ⟨(5,7), fromEight Layer8.r8_2274, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(6,4), fromEight Layer8.r8_2284, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), fromEight Layer8.r8_2233, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), fromEight Layer8.r8_95, ⟨1,0,0,10,true,2⟩⟩,
     ⟨(7,3), fromEight Layer8.r8_2286, ⟨-1,1,14,6,false,2⟩⟩,
     ⟨(8,2), fromEight Layer8.r8_2275, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(8,10), fromEight Layer8.r8_1434, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(10,2), fromEight Layer8.r8_1791, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(10,12), fromEight Layer8.r8_1435, ⟨0,1,12,0,false,2⟩⟩,
     ⟨(12,-2), fromEight Layer8.r8_114, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(14,4), fromEight Layer8.r8_2699, ⟨0,-1,10,14,true,2⟩⟩] (by decide +kernel)

def r7_1528 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,0),(0,4),(2,0),(2,2),(2,5),(3,3),(4,6)]
    [⟨(2,14), fromEight Layer8.r8_1788, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,4), fromEight Layer8.r8_2286, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1529 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,1),(1,2),(1,3),(1,5),(2,0),(3,3)]
    [⟨(-2,2), fromEight Layer8.r8_2287, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), fromEight Layer8.r8_2265, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), fromEight Layer8.r8_2285, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1530 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,4),(2,3),(2,5),(3,0),(4,2),(4,3)]
    [] (by decide +kernel)

def r7_1531 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(0,4),(1,3),(1,5),(2,0),(3,2),(3,3)]
    [] (by decide +kernel)

def r7_1532 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,1),(1,1),(1,4),(2,3),(2,5),(3,0),(4,3)]
    [] (by decide +kernel)

def r7_1533 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,2),(0,4),(1,2),(1,3),(1,5),(2,0),(2,2)]
    [⟨(0,6), fromEight Layer8.r8_2277, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,2), fromEight Layer8.r8_2288, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), fromEight Layer8.r8_2238, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), fromEight Layer8.r8_2282, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1534 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,3),(0,4),(1,0),(1,2),(1,4),(3,2),(5,0)]
    [⟨(-2,4), fromEight Layer8.r8_1770, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(10,8), fromEight Layer8.r8_2290, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1535 : Row Finish [12, 17, 23, 30, 40] :=
  accept 12 [(0,4),(1,0),(3,2),(4,1),(5,0),(5,1),(5,2)]
    [⟨(6,0), fromEight Layer8.r8_2293, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(12,2), fromEight Layer8.r8_448, ⟨0,-1,8,12,true,2⟩⟩] (by decide +kernel)

end Triangles16.Cert.Trail
