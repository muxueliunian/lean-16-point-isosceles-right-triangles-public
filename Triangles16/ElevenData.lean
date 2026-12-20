import Triangles16.ElevenTarget

-- 由 src/eleven_cert.py 生成。
namespace Triangles16.Cert.Eleven
open Finset Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def r10_0 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
    [⟨(4,6), target, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r10_1 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(4,-2), target, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,6), target, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r10_2 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [] (by decide +kernel)

def r10_3 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(6,6), target, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r10_4 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r10_5 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r10_6 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(2,3),(3,0),(3,2),(4,3)]
    [] (by decide +kernel)

def r10_7 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,0),(3,2),(4,1),(4,3)]
    [] (by decide +kernel)

def r10_8 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(2,1),(2,3),(3,0),(3,2)]
    [] (by decide +kernel)

def r10_9 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2),(2,3),(3,2)]
    [] (by decide +kernel)

def r10_10 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(2,4),(3,1),(3,3),(4,2)]
    [] (by decide +kernel)

def r10_11 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,2),(1,3),(2,0),(2,2),(2,3),(2,4),(3,1),(3,3),(4,2),(4,4)]
    [] (by decide +kernel)

def r10_12 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,4),(3,1)]
    [] (by decide +kernel)

def r10_13 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [] (by decide +kernel)

def r10_14 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [] (by decide +kernel)

def r10_15 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [] (by decide +kernel)

def r10_16 : Trail.Row Classified [43] :=
  Trail.accept 43 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,0),(3,2)]
    [] (by decide +kernel)

def r9_0 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)]
    [] (by decide +kernel)

def r9_1 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [] (by decide +kernel)

def r9_2 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)]
    [] (by decide +kernel)

def r9_3 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
    [⟨(2,6), r10_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_4 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
    [⟨(2,4), r10_0, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r10_9, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r9_5 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(3,1),(3,2),(3,3)]
    [] (by decide +kernel)

def r9_6 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,2),(3,1),(3,2),(3,3)]
    [⟨(4,2), r10_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_7 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,4), r10_1, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_8 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,2), r10_1, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_9 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(4,-2), r10_0, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r10_1, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_10 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(0,4),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [] (by decide +kernel)

def r9_11 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(0,4),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [] (by decide +kernel)

def r9_12 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,0), r10_2, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r10_3, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_13 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(3,2),(4,3)]
    [] (by decide +kernel)

def r9_14 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,2), r10_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r10_2, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r10_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_15 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), r10_14, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,2), r10_5, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r10_3, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r10_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_16 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(2,0), r10_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r10_5, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_17 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(3,0),(3,2),(4,3)]
    [⟨(4,6), r10_6, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_18 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,0),(3,2),(4,3)]
    [⟨(2,8), r10_6, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r10_7, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_19 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(0,2), r10_5, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,6), r10_2, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(3,3), r10_6, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,0), r10_2, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_20 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), r10_4, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,4), r10_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), r10_2, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(3,1), r10_7, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), r10_8, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-2), r10_3, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), r10_1, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_21 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,2),(4,1),(4,3)]
    [⟨(6,0), r10_7, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_22 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(2,0),(2,2),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2)]
    [] (by decide +kernel)

def r9_23 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(2,0),(2,2),(2,4),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [] (by decide +kernel)

def r9_24 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(2,0),(2,1),(2,2),(2,4),(3,1),(3,2),(4,2)]
    [] (by decide +kernel)

def r9_25 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2),(2,3),(3,2)]
    [⟨(0,6), r10_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r10_12, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r9_26 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(2,0),(2,1),(2,2),(2,4),(3,1),(3,3),(4,2)]
    [⟨(2,6), r10_10, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r10_11, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r9_27 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(2,1),(2,3),(3,2)]
    [⟨(-2,4), r10_10, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,4), r10_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r10_8, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_28 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2),(2,3)]
    [⟨(6,4), r10_9, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_29 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2),(4,1)]
    [⟨(6,0), r10_9, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r9_30 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(6,2), r10_10, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r9_31 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,2),(1,4),(2,1),(2,2),(2,3),(3,2)]
    [⟨(-2,4), r10_10, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,2), r10_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r10_9, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), r10_7, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,8), r10_7, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r9_32 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(3,1),(3,3),(4,2)]
    [⟨(4,8), r10_10, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r9_33 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-2,0), r10_13, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), r10_1, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r10_13, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), r10_13, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,6), r10_13, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,1), r10_10, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,3), r10_10, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-2), r10_1, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,6), r10_1, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,1), r10_10, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), r10_10, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(4,-2), r10_13, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,6), r10_13, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), r10_13, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r10_1, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), r10_13, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r9_34 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)]
    [] (by decide +kernel)

def r9_35 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [] (by decide +kernel)

def r9_36 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(0,4),(1,1),(1,3),(2,0),(2,1),(2,2),(2,4),(4,2)]
    [] (by decide +kernel)

def r9_37 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(-2,2), r10_12, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,0), r10_16, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,2), r10_14, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,-2), r10_12, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), r10_14, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,6), r10_0, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), r10_9, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,4), r10_0, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r10_9, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r9_38 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,2)]
    [⟨(3,1), r10_11, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), r10_11, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(4,-2), r10_0, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,6), r10_0, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,2), r10_1, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_39 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,3),(2,0),(2,2),(2,3),(2,4),(3,3),(4,2),(4,4)]
    [⟨(6,2), r10_11, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_40 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(2,0),(2,1),(2,2),(2,4),(3,1),(3,3),(4,0),(4,2)]
    [⟨(2,2), r10_11, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r9_41 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [] (by decide +kernel)

def r9_42 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(1,1),(2,0),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [] (by decide +kernel)

def r9_43 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(2,4),(3,1)]
    [⟨(2,6), r10_12, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_44 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(2,4),(3,1)]
    [⟨(2,4), r10_12, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r10_8, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,4), r10_11, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r9_45 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,4)]
    [⟨(6,2), r10_12, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_46 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,3),(1,0),(1,2),(1,4),(2,1),(2,2),(2,3),(3,2),(3,4)]
    [⟨(-2,4), r10_11, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,2), r10_7, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,6), r10_12, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(8,2), r10_6, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r9_47 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(0,4),(1,1),(1,2),(1,3),(2,2),(2,4),(3,1)]
    [⟨(-2,6), r10_6, ⟨1,0,2,8,true,2⟩⟩] (by decide +kernel)

def r9_48 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(0,4),(1,1),(1,2),(1,3),(2,0),(2,2),(2,4)]
    [] (by decide +kernel)

def r9_49 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,4), r10_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_50 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,0), r10_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_51 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,3),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(0,2), r10_14, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_52 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), r10_14, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_53 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,-2), r10_14, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r9_54 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,2), r10_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r10_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r9_55 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,0),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [] (by decide +kernel)

def r9_56 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,0),(1,2),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)]
    [] (by decide +kernel)

def r9_57 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,0)]
    [⟨(6,4), r10_16, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r9_58 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,3),(3,0),(3,2)]
    [⟨(-2,4), r10_7, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(2,8), r10_8, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r10_7, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,4), r10_16, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(8,2), r10_8, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r9_59 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,3),(1,4),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [] (by decide +kernel)

def r9_60 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,2)]
    [⟨(2,0), r10_14, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r9_61 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(3,2),(3,4),(4,1)]
    [⟨(0,2), r10_6, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r10_6, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,0), r10_6, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), r10_6, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r9_62 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,2),(1,1),(1,3),(1,5),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [] (by decide +kernel)

def r9_63 : Trail.Row Classified [32, 43] :=
  Trail.accept 32 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,0),(3,2),(5,2)]
    [] (by decide +kernel)

def r8_0 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,0),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r8_1 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,2), r9_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_2 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,3),(2,0),(2,2),(3,0),(3,1),(3,3)]
    [⟨(4,2), r9_2, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r8_3 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)]
    [⟨(0,6), r9_2, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r9_1, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), r9_2, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r8_4 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(3,1),(3,2),(3,3),(4,1),(4,2)]
    [⟨(8,0), r9_22, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_5 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(2,0),(2,1),(3,0),(3,1),(3,2),(4,0),(4,1)]
    [] (by decide +kernel)

def r8_6 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(0,3),(1,1),(1,3),(2,0),(2,2),(2,4),(4,2)]
    [⟨(0,8), r9_23, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r8_7 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(0,4),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [] (by decide +kernel)

def r8_8 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,4),(1,1),(2,0),(2,1),(2,2),(3,1),(3,3),(4,2)]
    [] (by decide +kernel)

def r8_9 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
    [⟨(2,4), r9_3, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r9_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r9_25, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r8_10 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,3),(2,0),(2,2),(3,1),(3,2),(3,3)]
    [⟨(0,0), r9_35, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,4), r9_6, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r9_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r9_5, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r9_32, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,4), r9_27, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r8_11 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,2), r9_7, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r9_8, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_12 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,0), r9_7, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r9_7, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r8_13 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), r9_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r9_3, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r9_7, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_14 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,2), r9_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r9_4, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r9_8, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r9_5, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,2), r9_28, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r8_15 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(4,-2), r9_6, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r9_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r9_9, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,6), r9_6, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r8_16 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(3,1)]
    [⟨(2,6), r9_10, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_17 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,4),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [] (by decide +kernel)

def r8_18 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,4),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(0,4), r9_11, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_19 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(0,4),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,0), r9_10, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r9_11, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_20 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,2),(1,4),(2,3),(3,0),(3,2),(3,3),(3,4)]
    [] (by decide +kernel)

def r8_21 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,4), r9_12, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_22 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(4,3)]
    [⟨(6,4), r9_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_23 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,0),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), r9_55, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,4), r9_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r9_49, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_24 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), r9_53, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,2), r9_16, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), r9_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r9_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), r9_13, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,6), r9_12, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), r9_10, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,0), r9_50, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r9_3, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_25 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), r9_52, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,4), r9_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r9_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r9_29, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r8_26 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,2),(3,1),(3,2)]
    [⟨(4,2), r9_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r9_6, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_27 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(1,1),(1,3),(2,0),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r8_28 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(3,2),(4,3)]
    [⟨(2,8), r9_17, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r9_18, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_29 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,0),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), r9_19, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), r9_17, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(6,0), r9_56, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_30 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), r9_16, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), r9_19, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), r9_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r9_18, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(4,-2), r9_12, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(5,1), r9_11, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), r9_7, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_31 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,0), r9_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_7, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r8_32 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(2,1),(2,2),(2,3),(3,2),(4,3)]
    [⟨(0,6), r9_13, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r9_18, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r9_21, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_33 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,2), r9_16, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,0), r9_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r9_19, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_34 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(3,1)]
    [⟨(0,0), r9_16, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(3,1), r9_21, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(4,-2), r9_15, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r9_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_9, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_35 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]
    [⟨(2,-2), r9_16, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,4), r9_16, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), r9_16, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r9_16, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r8_36 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(4,0), r9_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_9, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r8_37 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)]
    [⟨(0,4), r9_12, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), r9_12, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r8_38 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0)]
    [⟨(0,2), r9_14, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r9_14, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r8_39 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2),(4,0)]
    [⟨(8,4), r9_41, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r8_40 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(3,0),(3,1),(4,0),(4,1),(4,2)]
    [] (by decide +kernel)

def r8_41 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(3,1),(3,2),(4,0),(4,1),(4,2)]
    [⟨(6,6), r9_22, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_42 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(4,8), r9_23, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_22, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), r9_62, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r8_43 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(2,0),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [] (by decide +kernel)

def r8_44 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(2,4),(3,1),(4,0),(4,1),(4,2)]
    [⟨(6,6), r9_23, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_45 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(2,0),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [] (by decide +kernel)

def r8_46 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2),(3,2)]
    [⟨(-2,4), r9_24, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(4,6), r9_25, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r9_43, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r8_47 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(1,0),(1,1),(1,2),(1,4),(2,1),(3,2)]
    [⟨(-2,4), r9_24, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r8_48 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(2,0),(2,1),(2,2),(2,4),(3,1),(4,2)]
    [⟨(0,0), r9_39, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,4), r9_24, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,6), r9_26, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(6,4), r9_24, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r9_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r9_39, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r8_49 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,3),(3,2)]
    [⟨(-2,4), r9_26, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), r9_27, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r9_25, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r9_44, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r8_50 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(2,1),(3,2)]
    [⟨(-2,4), r9_26, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,6), r9_27, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_51 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)]
    [⟨(-2,0), r9_0, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), r9_12, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), r9_12, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), r9_0, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,0), r9_20, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,6), r9_20, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,1), r9_35, ⟨-1,-1,8,2,true,2⟩⟩,
     ⟨(1,3), r9_58, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(1,5), r9_35, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(3,1), r9_35, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), r9_58, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(3,5), r9_35, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(4,0), r9_20, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), r9_20, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,0), r9_0, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r9_12, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r9_12, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), r9_0, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r8_52 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2)]
    [] (by decide +kernel)

def r8_53 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2),(2,3)]
    [⟨(0,6), r9_28, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_25, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_54 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2)]
    [⟨(4,6), r9_28, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_55 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,0),(1,1),(1,2),(1,4),(2,1),(2,3)]
    [⟨(-2,4), r9_27, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,4), r9_28, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,4), r9_28, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_27, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_56 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)]
    [⟨(2,6), r9_24, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), r9_24, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r8_57 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)]
    [⟨(2,-2), r9_29, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), r9_24, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,-2), r9_25, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,4), r9_45, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r8_58 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,3),(2,0),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(0,8), r9_36, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,2), r9_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r9_24, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), r9_26, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,8), r9_40, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r8_59 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(2,1),(2,3),(3,1),(3,2),(4,1)]
    [⟨(4,-2), r9_30, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r9_29, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r9_27, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r8_60 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(2,3),(3,2)]
    [⟨(-2,4), r9_26, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,6), r9_31, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r9_25, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r9_29, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), r9_46, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,8), r9_21, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r8_61 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(3,1),(4,2)]
    [⟨(4,8), r9_30, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), r9_32, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_62 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-2,2), r9_8, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), r9_33, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r9_30, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,3), r9_30, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(2,-2), r9_9, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,6), r9_9, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,1), r9_26, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), r9_26, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(6,2), r9_38, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r8_63 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,3),(2,0),(2,1),(2,2),(2,4),(3,3),(4,2)]
    [⟨(2,2), r9_30, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,2), r9_30, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r8_64 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-2,0), r9_49, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), r9_7, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), r9_50, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), r9_49, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), r9_33, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r9_54, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,1), r9_32, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,3), r9_27, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(2,-2), r9_7, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,6), r9_20, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,1), r9_27, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), r9_31, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(4,-2), r9_50, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,6), r9_14, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), r9_54, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r9_20, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), r9_14, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r8_65 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [] (by decide +kernel)

def r8_66 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,0),(1,2),(1,4),(2,1),(2,2),(2,3)]
    [⟨(-2,4), r9_32, ⟨0,1,8,2,false,2⟩⟩,
     ⟨(2,2), r9_28, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r9_28, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,4), r9_31, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_67 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(0,2), r9_35, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r9_34, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r9_11, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r8_68 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,2),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,0), r9_34, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_69 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(3,1),(3,3),(4,0),(4,1),(4,2),(5,1),(5,3)]
    [] (by decide +kernel)

def r8_70 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,1),(2,3),(3,0),(3,1),(3,2),(4,1),(4,3)]
    [] (by decide +kernel)

def r8_71 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(2,4),(4,2)]
    [⟨(2,6), r9_36, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_72 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(2,0),(2,2),(2,4),(3,2),(4,2)]
    [⟨(6,2), r9_36, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r8_73 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(0,0), r9_57, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,0), r9_51, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,6), r9_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_3, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r9_29, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r8_74 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(-2,2), r9_44, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(-2,6), r9_10, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,0), r9_58, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,8), r9_11, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), r9_46, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r9_52, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), r9_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r9_59, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), r9_62, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r9_6, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), r9_27, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,-2), r9_13, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), r9_2, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), r9_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r9_18, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), r9_31, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,2), r9_63, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r8_75 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(2,0),(2,1),(2,2),(3,0),(3,2)]
    [⟨(2,2), r9_38, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r9_6, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,6), r9_6, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,2), r9_8, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_76 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,3),(2,0),(2,2),(2,3),(2,4),(4,2),(4,4)]
    [⟨(6,6), r9_39, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_77 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,1),(2,2),(2,4),(3,3),(4,0),(4,2)]
    [⟨(6,2), r9_40, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_78 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(3,2)]
    [⟨(-2,0), r9_45, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(-2,4), r9_41, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), r9_57, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,0), r9_53, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r9_55, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), r9_34, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(1,1), r9_23, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(2,-4), r9_43, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,-2), r9_60, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,6), r9_56, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), r9_22, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), r9_39, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), r9_40, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), r9_37, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r9_38, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r9_4, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,1), r9_36, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,2), r9_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r9_28, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r8_79 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(2,4),(3,1),(4,0),(4,2),(4,3)]
    [] (by decide +kernel)

def r8_80 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(0,4),(1,2),(1,3),(2,0),(2,2),(2,4),(4,2)]
    [⟨(2,2), r9_39, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,6), r9_40, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r8_81 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(0,4),(1,1),(1,2),(1,3),(2,2),(3,3)]
    [⟨(4,0), r9_47, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,8), r9_13, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r8_82 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,2),(3,0),(3,1),(3,3),(4,0),(4,2)]
    [] (by decide +kernel)

def r8_83 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(2,2), r9_41, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_84 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(2,0),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(0,0), r9_42, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r9_41, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r9_23, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,-2), r9_10, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r8_85 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(2,0),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(2,2), r9_42, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_86 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(2,0),(2,1),(2,2),(2,4),(3,1)]
    [⟨(2,-2), r9_63, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), r9_22, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), r9_43, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r9_44, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r9_39, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r8_87 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(2,4)]
    [⟨(2,6), r9_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r9_43, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_88 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(2,4)]
    [⟨(0,8), r9_42, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), r9_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r9_44, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r9_40, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r8_89 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,0),(1,2),(1,3),(1,4),(2,2),(2,3),(3,4)]
    [⟨(6,4), r9_43, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r8_90 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,0),(1,2),(1,4),(2,2),(2,3),(3,2),(3,4)]
    [⟨(-2,4), r9_40, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,6), r9_43, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(4,2), r9_46, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r9_17, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r8_91 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(0,3),(1,0),(1,2),(1,4),(2,3),(3,2),(3,4)]
    [⟨(-2,4), r9_36, ⟨0,1,8,2,false,2⟩⟩] (by decide +kernel)

def r8_92 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,1),(2,2)]
    [⟨(-2,0), r9_51, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,2), r9_19, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), r9_15, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), r9_14, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,3), r9_46, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,6), r9_20, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), r9_44, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,0), r9_54, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), r9_38, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,4), r9_3, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r8_93 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(0,4),(1,1),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-4,4), r9_39, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,2), r9_21, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), r9_46, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), r9_45, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(4,0), r9_48, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(4,6), r9_41, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,2), r9_47, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r9_13, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r8_94 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(0,4),(1,2),(1,3),(2,0),(2,2),(2,4)]
    [⟨(2,2), r9_48, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_95 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,4), r9_15, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), r9_12, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,3), r9_47, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(6,4), r9_19, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), r9_60, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r8_96 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(0,4),(1,1),(1,3),(2,1),(2,2),(2,4)]
    [⟨(4,0), r9_42, ⟨0,-1,8,4,true,2⟩⟩] (by decide +kernel)

def r8_97 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,0),(1,2),(1,4),(2,1),(2,3),(3,2),(3,4)]
    [] (by decide +kernel)

def r8_98 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,1),(0,2),(0,4),(1,1),(1,3),(2,2),(2,4)]
    [⟨(-4,4), r9_36, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,0), r9_42, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r8_99 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-2,2), r9_25, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,0), r9_37, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,2), r9_15, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,6), r9_1, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), r9_42, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(2,-2), r9_25, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), r9_15, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,1), r9_42, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,3), r9_48, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(3,5), r9_42, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(4,6), r9_15, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), r9_25, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,3), r9_42, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(6,0), r9_1, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r9_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r9_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r9_25, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r8_100 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,0), r9_49, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r9_50, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_101 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(0,2), r9_52, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r9_51, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r9_34, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_102 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,3),(3,0),(3,2)]
    [⟨(0,6), r9_35, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), r9_52, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r8_103 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [⟨(2,6), r9_2, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r8_104 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), r9_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), r9_51, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), r9_54, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r9_63, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(4,-2), r9_0, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(5,1), r9_62, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), r9_49, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_105 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,-2), r9_52, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r9_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r9_55, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r9_2, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r8_106 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), r9_55, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), r9_54, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r9_1, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r9_50, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_107 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(4,4), r9_56, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r9_59, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r8_108 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,1),(1,2),(2,1),(2,2),(2,3),(3,0)]
    [⟨(2,0), r9_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_57, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r8_109 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,3),(3,0)]
    [⟨(-2,4), r9_18, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(0,-2), r9_47, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,4), r9_34, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,-2), r9_21, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,4), r9_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r9_58, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_110 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(0,4),(1,1),(1,2),(1,3),(2,2),(2,4),(4,0)]
    [] (by decide +kernel)

def r8_111 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,1),(1,2),(2,1),(2,3),(3,0),(3,2)]
    [⟨(2,0), r9_58, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r9_57, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r8_112 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,2),(2,1),(2,2),(2,3),(3,0),(3,2),(3,3)]
    [] (by decide +kernel)

def r8_113 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,1),(2,2),(3,3)]
    [⟨(4,0), r9_57, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,2), r9_57, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r8_114 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(0,4),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2)]
    [⟨(0,0), r9_41, ⟨0,-1,8,4,true,2⟩⟩] (by decide +kernel)

def r8_115 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(0,4),(1,0),(1,1),(1,2),(2,1),(2,2)]
    [] (by decide +kernel)

def r8_116 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,2),(1,1),(1,4),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(2,6), r9_59, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_117 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(0,4),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(-2,4), r9_59, ⟨1,0,2,0,false,2⟩⟩] (by decide +kernel)

def r8_118 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,2),(1,4),(2,0),(2,1),(2,3),(3,2)]
    [⟨(2,6), r9_59, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r8_119 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,2)]
    [⟨(0,2), r9_60, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r9_0, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r8_120 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(2,3),(3,2)]
    [⟨(2,0), r9_52, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), r9_60, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_121 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,0),(2,2),(3,2)]
    [⟨(0,2), r9_56, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,2), r9_60, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r8_122 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3)]
    [⟨(2,0), r9_53, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(6,4), r9_60, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_123 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(2,0), r9_54, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,6), r9_54, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r8_124 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,1),(2,2),(2,4)]
    [⟨(4,0), r9_45, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r8_125 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,3),(1,0),(1,2),(2,1),(2,2),(2,3),(3,2),(3,4)]
    [⟨(0,2), r9_18, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r9_46, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r9_47, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(8,2), r9_61, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r8_126 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,2)]
    [⟨(0,4), r9_19, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,0), r9_19, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,3), r9_61, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(4,6), r9_19, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r9_19, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r8_127 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(0,5),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(-2,4), r9_62, ⟨1,0,2,0,false,2⟩⟩] (by decide +kernel)

def r8_128 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(0,3),(0,5),(1,0),(1,2),(2,1),(2,2),(2,3)]
    [] (by decide +kernel)

def r8_129 : Trail.Row Classified [23, 32, 43] :=
  Trail.accept 23 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(3,2),(5,2)]
    [⟨(4,6), r9_63, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_0 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,0),(1,1),(2,0),(2,1),(2,2),(3,1)]
    [⟨(2,4), r8_1, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_69, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(6,0), r8_65, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), r8_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,3),(2,0),(2,2),(3,0),(3,1)]
    [⟨(0,0), r8_2, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,2), r8_3, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,6), r8_2, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_2 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,2),(3,1),(3,2),(4,1),(4,2)]
    [⟨(6,6), r8_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r8_41, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_3 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,3),(4,1)]
    [⟨(0,6), r8_42, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(2,2), r8_4, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,-2), r8_6, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_4 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(0,3),(1,3),(2,0),(2,2),(2,4),(4,2)]
    [⟨(0,8), r8_44, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,2), r8_6, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_5 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,1),(1,1),(2,0),(2,2),(3,1),(4,0)]
    [⟨(0,4), r8_43, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r7_6 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(2,0),(2,2),(2,4),(3,1),(4,2)]
    [⟨(2,2), r8_6, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), r8_79, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r7_7 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1)]
    [⟨(-4,0), r8_115, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,2), r8_52, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,4), r8_115, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(-2,-2), r8_1, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), r8_92, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), r8_51, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,4), r8_92, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(-2,6), r8_1, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), r8_102, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(-1,3), r8_102, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(0,-2), r8_24, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,6), r8_24, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,-1), r8_2, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,1), r8_74, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,3), r8_74, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(1,5), r8_2, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(2,-4), r8_5, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(2,-2), r8_30, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,6), r8_30, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), r8_5, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(3,-1), r8_118, ⟨-1,-1,6,4,true,2⟩⟩,
     ⟨(3,1), r8_10, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), r8_10, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,5), r8_118, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(4,-2), r8_104, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), r8_64, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,4), r8_64, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,6), r8_104, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,-2), r8_65, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,0), r8_100, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r8_12, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), r8_100, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), r8_65, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_8 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,4),(1,1),(2,0),(2,1),(2,2),(3,1),(4,2)]
    [⟨(6,6), r8_8, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r8_110, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_9 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
    [⟨(2,2), r8_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r8_46, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_10 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(2,0),(2,2),(3,1),(3,2),(3,3)]
    [⟨(2,6), r8_10, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r8_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r8_49, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_11 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,0), r8_11, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r8_12, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r8_11, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(5,1), r8_8, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,3), r8_8, ⟨1,-1,2,10,true,2⟩⟩,
     ⟨(8,2), r8_52, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_12 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,2), r8_13, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r8_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r8_9, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r8_11, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r8_53, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_13 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,2),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), r8_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r8_11, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), r8_54, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_14 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(-2,0), r8_43, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), r8_43, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,-4), r8_82, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,2), r8_15, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r8_82, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,-2), r8_10, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r8_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r8_14, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,6), r8_10, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,-4), r8_20, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,8), r8_20, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(8,2), r8_55, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_15 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,4),(1,1),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,4), r8_16, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_16 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,4),(1,1),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(2,4), r8_17, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_18, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r8_8, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_17 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,0), r8_16, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_19, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_18 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,2), r8_21, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_19 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), r8_105, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), r8_103, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), r8_23, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r8_24, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_25, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_20, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), r8_22, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,6), r8_21, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r8_47, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), r8_7, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(5,3), r8_16, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,-2), r8_112, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), r8_100, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r8_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r8_124, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), r8_57, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_20 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,3),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), r8_102, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,2), r8_27, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r8_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r8_25, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r8_61, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,6), r8_10, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r8_59, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_21 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(4,3)]
    [⟨(2,2), r8_17, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), r8_28, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_22 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(2,1),(2,2),(2,3),(3,1),(3,2)]
    [⟨(2,4), r8_29, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_23 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,2), r8_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r8_21, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), r8_11, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_24 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,-2), r8_29, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r8_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r8_31, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_28, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(5,1), r8_18, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), r8_12, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_25 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]
    [⟨(0,0), r8_35, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), r8_33, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), r8_34, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_32, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(4,-2), r8_24, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r8_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r8_19, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), r8_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_26 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(2,0),(2,1),(3,0),(3,1)]
    [⟨(2,2), r8_34, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r8_25, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), r8_14, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_27 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,4),(2,2),(3,0),(3,2),(3,4),(4,3)]
    [] (by decide +kernel)

def r7_28 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,3),(3,1)]
    [⟨(0,6), r8_107, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), r8_29, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r8_27, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_29 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,4),(2,1),(2,2),(3,0),(4,3)]
    [] (by decide +kernel)

def r7_30 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,2), r8_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_14, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_31 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,0), r8_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r8_31, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_13, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_32 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(2,1),(2,3),(3,0),(3,1)]
    [⟨(4,-2), r8_61, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,4), r8_10, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r7_33 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,1),(1,2),(2,1),(3,0),(3,1)]
    [⟨(4,-2), r8_26, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r8_34, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r8_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_15, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_34 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,3),(1,4),(2,1),(2,2),(3,0),(4,3)]
    [] (by decide +kernel)

def r7_35 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0)]
    [⟨(0,2), r8_33, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,4), r8_122, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(2,-2), r8_95, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,4), r8_38, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_81, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(4,-2), r8_37, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(6,2), r8_24, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_36 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(2,0),(2,1),(2,2),(3,1),(3,2),(4,0)]
    [⟨(2,2), r8_39, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r8_83, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_37 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(1,1),(2,0),(2,2),(3,1),(3,2),(4,0)]
    [⟨(0,4), r8_96, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-4), r8_6, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,2), r8_39, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r8_84, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_38 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(3,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), r8_40, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_39 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,2),(3,1),(4,0),(4,1),(4,2)]
    [⟨(0,0), r8_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r8_43, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r8_44, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), r8_7, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,0), r8_40, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_41, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r8_42, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), r8_127, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_40 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(0,3),(1,0),(1,3),(2,2),(3,4),(4,1)]
    [] (by decide +kernel)

def r7_41 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(3,2)]
    [⟨(-2,4), r8_48, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,4), r8_47, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r8_50, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r8_4, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(4,4), r8_46, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_49, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r8_86, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_42 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)]
    [⟨(-2,4), r8_21, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), r8_31, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,4), r8_51, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r8_36, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,3), r8_111, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(3,1), r8_67, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), r8_109, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(4,0), r8_30, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), r8_34, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,0), r8_119, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,2), r8_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_95, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_43 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,2)]
    [⟨(-2,4), r8_47, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,4), r8_52, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r8_54, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), r8_110, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(4,0), r8_5, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(4,6), r8_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r8_89, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,4), r8_46, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_44 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,1),(1,2),(1,4),(2,1),(2,3)]
    [⟨(-2,4), r8_50, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,4), r8_54, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), r8_55, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r8_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_49, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_45 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)]
    [⟨(2,2), r8_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), r8_56, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,-2), r8_46, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,4), r8_87, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_46 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,2),(2,4),(3,2),(3,3),(4,2)]
    [⟨(0,8), r8_71, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(2,6), r8_58, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_56, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r8_48, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,0), r8_76, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(8,8), r8_80, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_47 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(1,1),(2,0),(2,2),(3,0),(3,1),(4,0)]
    [⟨(0,4), r8_98, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,-2), r8_59, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,-4), r8_58, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), r8_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), r8_49, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,4), r8_88, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_48 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(3,2)]
    [⟨(-2,4), r8_58, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,2), r8_46, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_60, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r8_90, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_49 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(4,2)]
    [⟨(0,0), r8_91, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,4), r8_47, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,8), r8_58, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), r8_61, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_50 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(1,0),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-4,0), r8_41, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,4), r8_40, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,2), r8_14, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), r8_83, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,2), r8_62, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,8), r8_40, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(1,1), r8_58, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,3), r8_63, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-2), r8_78, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,4), r8_62, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_14, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,-1), r8_6, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(3,1), r8_48, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), r8_58, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(4,-4), r8_87, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,-2), r8_122, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,8), r8_41, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), r8_6, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(6,-2), r8_108, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), r8_122, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), r8_78, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), r8_87, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,4), r8_83, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_51 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-2,2), r8_11, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,0), r8_62, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), r8_64, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r8_61, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,3), r8_59, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(2,-2), r8_13, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,6), r8_34, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,1), r8_49, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), r8_60, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(4,6), r8_33, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), r8_123, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r8_92, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,4), r8_38, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r7_52 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(2,2)]
    [⟨(0,0), r8_62, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,4), r8_64, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_50, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,2), r8_36, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r7_53 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2),(2,3)]
    [⟨(0,6), r8_66, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r8_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_60, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_54 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,3),(1,0),(1,2),(1,4),(2,1),(2,2)]
    [⟨(-2,4), r8_61, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(2,2), r8_54, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_66, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_55 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]
    [⟨(-2,-2), r8_0, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-2,0), r8_23, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), r8_31, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r8_106, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), r8_23, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), r8_64, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(0,6), r8_106, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,1), r8_66, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(1,3), r8_55, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(2,-2), r8_31, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,6), r8_31, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,1), r8_55, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), r8_66, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(4,-2), r8_106, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,4), r8_64, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_23, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), r8_106, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r8_31, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), r8_23, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), r8_0, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_56 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(1,1),(2,0),(2,1),(2,2),(3,1),(4,0)]
    [⟨(0,4), r8_93, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,-2), r8_60, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), r8_57, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,4), r8_39, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(2,6), r8_81, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-4), r8_48, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,-2), r8_60, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), r8_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_39, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r8_81, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), r8_93, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_57 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(2,0),(2,2),(2,3),(2,4),(4,2)]
    [⟨(0,0), r8_72, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,8), r8_77, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(2,6), r8_58, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,2), r8_63, ⟨-1,0,8,8,false,2⟩⟩] (by decide +kernel)

def r7_58 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(2,0),(2,2),(2,3),(3,1),(4,2)]
    [⟨(0,0), r8_97, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,6), r8_61, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r8_63, ⟨-1,0,8,8,false,2⟩⟩,
     ⟨(6,6), r8_61, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,0), r8_97, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_59 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-2,2), r8_15, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,-2), r8_75, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,0), r8_62, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,4), r8_62, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,6), r8_75, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,2), r8_15, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r7_60 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,2),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,0), r8_67, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r8_68, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r8_19, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_61 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(2,0),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(6,-2), r8_70, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r7_62 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(0,0), r8_109, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,-2), r8_125, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r8_101, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), r8_73, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_74, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r8_116, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r8_50, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,-2), r8_81, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(6,0), r8_103, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r8_125, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), r8_60, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_63 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,0),(1,1),(1,2),(2,1),(2,3),(3,2)]
    [⟨(0,2), r8_74, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,8), r8_59, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(4,4), r8_73, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,0), r8_111, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_64 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,2)]
    [⟨(2,4), r8_78, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r8_73, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), r8_13, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_65 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,0),(1,2),(2,0),(2,1),(3,0),(3,2)]
    [⟨(-2,0), r8_88, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(-2,4), r8_84, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), r8_111, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(0,6), r8_67, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,-4), r8_90, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), r8_120, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,2), r8_78, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_107, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), r8_42, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), r8_76, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), r8_77, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), r8_74, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r8_75, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_10, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,1), r8_71, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-4), r8_22, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,2), r8_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), r8_7, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), r8_28, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), r8_66, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(10,0), r8_129, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(10,4), r8_128, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_66 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(-6,4), r8_69, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,-2), r8_110, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(-4,2), r8_86, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,4), r8_70, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), r8_16, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,0), r8_109, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,2), r8_121, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(-2,4), r8_74, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,8), r8_18, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), r8_79, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(0,-2), r8_93, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), r8_105, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,4), r8_78, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,8), r8_117, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,10), r8_127, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r8_44, ⟨-1,-1,10,2,true,2⟩⟩,
     ⟨(1,3), r8_80, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(1,5), r8_72, ⟨-1,1,2,-2,true,2⟩⟩,
     ⟨(2,6), r8_15, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,8), r8_55, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_44, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), r8_80, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(3,5), r8_72, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,-2), r8_93, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(4,0), r8_105, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r8_78, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,8), r8_117, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,10), r8_127, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(5,3), r8_79, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(6,0), r8_109, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r8_121, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), r8_74, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), r8_18, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,-2), r8_110, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), r8_86, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), r8_70, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,6), r8_16, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), r8_69, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r7_67 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(0,0), r8_85, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r8_84, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r8_83, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r8_44, ⟨0,-1,8,8,true,2⟩⟩,
     ⟨(6,-2), r8_16, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(6,6), r8_82, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r8_40, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), r8_128, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r7_68 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)]
    [⟨(0,4), r8_73, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,0), r8_73, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,6), r8_108, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_69 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(1,1),(2,0),(2,1),(2,2),(2,4)]
    [⟨(-2,2), r8_20, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(0,8), r8_85, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,-2), r8_129, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), r8_41, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(2,4), r8_87, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_88, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r8_86, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r8_80, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_70 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,0),(1,2),(1,3),(1,4),(2,3),(3,4)]
    [⟨(4,4), r8_89, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_86, ⟨-1,0,6,8,false,2⟩⟩] (by decide +kernel)

def r7_71 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1),(2,2)]
    [⟨(-4,2), r8_4, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-2,0), r8_101, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,2), r8_29, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,4), r8_25, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), r8_39, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), r8_23, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,4), r8_92, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r8_82, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,3), r8_90, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,6), r8_36, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r8_54, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_42, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), r8_86, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), r8_91, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,-2), r8_124, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), r8_104, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), r8_78, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,0), r8_113, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,2), r8_119, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), r8_73, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), r8_17, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), r8_89, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_72 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(0,4),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-4,4), r8_80, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,6), r8_90, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), r8_87, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(2,2), r8_93, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r8_94, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_83, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,6), r8_22, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_73 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,4), r8_26, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,0), r8_21, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), r8_95, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_29, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,6), r8_121, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r7_74 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(0,4),(1,3),(2,1),(2,2),(2,4)]
    [⟨(-4,4), r8_79, ⟨1,0,4,8,true,2⟩⟩,
     ⟨(2,2), r8_96, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_75 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(1,2),(1,4),(2,3),(3,2),(3,4)]
    [⟨(-2,4), r8_72, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(0,6), r8_91, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r8_97, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_76 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,1)]
    [⟨(-4,2), r8_46, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,0), r8_73, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,2), r8_95, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r8_99, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), r8_96, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(0,-2), r8_57, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), r8_24, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,1), r8_84, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,3), r8_93, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(1,5), r8_98, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(2,6), r8_34, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r8_53, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,1), r8_43, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), r8_88, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), r8_97, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,-2), r8_114, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(4,0), r8_106, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r8_92, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_78, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), r8_68, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r8_9, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r7_77 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,3),(2,0),(2,1),(2,2),(3,1)]
    [⟨(-2,-2), r8_8, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(-2,2), r8_49, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,6), r8_19, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,0), r8_74, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), r8_26, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,8), r8_19, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), r8_60, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,0), r8_25, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), r8_99, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r8_85, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,3), r8_94, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,6), r8_26, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), r8_49, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(5,1), r8_45, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,3), r8_85, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(6,-2), r8_32, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,0), r8_3, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), r8_25, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r8_74, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r8_32, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), r8_60, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,8), r8_8, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_78 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,1),(2,2),(3,1),(3,3),(4,0),(4,2)]
    [⟨(4,0), r8_90, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,4), r8_89, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_79 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(1,0),(1,1),(1,2),(2,1),(2,2),(3,1)]
    [⟨(0,2), r8_31, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,0), r8_92, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r7_80 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,8), r8_76, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(6,2), r8_86, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r7_81 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,0),(1,2),(1,4),(2,2),(3,2),(3,4)]
    [⟨(-2,4), r8_77, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,6), r8_90, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_82 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(0,3),(1,0),(1,2),(2,1),(2,2)]
    [⟨(-2,4), r8_26, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,2), r8_92, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_75, ⟨0,-1,0,4,false,2⟩⟩] (by decide +kernel)

def r7_83 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(0,4),(1,1),(1,2),(2,2),(2,4)]
    [⟨(-4,4), r8_76, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(2,6), r8_93, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r8_94, ⟨-1,0,4,8,false,2⟩⟩] (by decide +kernel)

def r7_84 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,1),(1,2),(1,3),(2,0),(2,2),(3,1)]
    [⟨(0,4), r8_25, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(4,2), r8_95, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r8_120, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_85 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,2),(2,0),(2,2),(4,0),(4,2)]
    [⟨(0,0), r8_85, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,8), r8_71, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r8_98, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r7_86 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [] (by decide +kernel)

def r7_87 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]
    [⟨(2,2), r8_100, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r8_115, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_88 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(1,0),(1,2),(2,1),(2,3),(3,0)]
    [⟨(0,6), r8_67, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), r8_101, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r8_102, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_89 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,2), r8_104, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_90 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]
    [⟨(4,-2), r8_1, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), r8_104, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_91 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(2,0),(2,1),(2,3),(3,0),(3,1)]
    [] (by decide +kernel)

def r7_92 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), r8_105, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-2), r8_101, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r8_104, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r8_106, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_3, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,1), r8_129, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(5,1), r8_127, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(5,3), r8_128, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,-2), r8_68, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), r8_100, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r8_103, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r8_114, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), r8_39, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r7_93 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,2), r8_105, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_94 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,0),(3,2)]
    [⟨(-2,0), r8_96, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,4), r8_98, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(2,2), r8_105, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,8), r8_91, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(4,-2), r8_2, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,6), r8_102, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_95 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,4), r8_107, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r8_116, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r7_96 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,0),(1,2),(2,1),(3,0),(3,1),(3,2)]
    [⟨(4,6), r8_107, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r8_117, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r7_97 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,3),(1,1),(1,2),(2,1),(2,3),(3,0)]
    [⟨(-2,4), r8_28, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(2,0), r8_109, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r8_108, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_111, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_98 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,2),(2,1),(2,3),(3,0),(3,2),(3,3)]
    [⟨(4,4), r8_112, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_99 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,2),(3,3)]
    [⟨(-2,2), r8_32, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), r8_81, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(0,2), r8_68, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,6), r8_112, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(0,8), r8_81, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r8_109, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,2), r8_113, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_68, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,8), r8_32, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,2), r8_109, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_100 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,1),(1,2),(2,1),(2,3),(3,0),(3,2)]
    [⟨(0,2), r8_111, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), r8_111, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,4), r8_113, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_101 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(0,4),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(0,0), r8_83, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,6), r8_114, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_102 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(0,4),(1,1),(1,3),(2,0),(2,1),(2,2)]
    [⟨(0,0), r8_84, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), r8_114, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r8_98, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,2), r8_19, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_103 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,4),(2,1),(2,2),(3,0),(3,1),(4,3)]
    [] (by decide +kernel)

def r7_104 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,4),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,0), r8_70, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,6), r8_116, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_105 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,4),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(-2,4), r8_116, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,6), r8_117, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_106 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,1),(3,3)]
    [⟨(0,4), r8_102, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,-2), r8_97, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), r8_120, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(4,2), r8_121, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r8_107, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,4), r8_118, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r7_107 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(0,4), r8_123, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), r8_104, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), r8_122, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_108 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3)]
    [⟨(0,2), r8_122, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_119, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_109 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(0,2), r8_123, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r8_106, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_110 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1),(2,3)]
    [⟨(2,0), r8_105, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r8_122, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r8_120, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_111 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(1,1),(1,3),(2,1),(2,2),(2,4)]
    [⟨(0,8), r8_96, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r8_124, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r8_88, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_112 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,0),(2,2),(2,3),(3,2),(3,4),(4,1)]
    [] (by decide +kernel)

def r7_113 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,0),(1,2),(2,2),(2,3),(3,2),(3,4)]
    [⟨(2,8), r8_90, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r8_125, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_114 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,2)]
    [⟨(-2,2), r8_126, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r8_95, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(0,0), r8_33, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,3), r8_125, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,6), r8_30, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), r8_92, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_115 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,0),(0,2),(1,1),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-2,2), r8_32, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), r8_125, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), r8_114, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), r8_124, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(0,8), r8_93, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r8_93, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(4,2), r8_124, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r8_114, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(6,2), r8_125, ⟨-1,0,6,8,false,2⟩⟩,
     ⟨(6,6), r8_32, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r7_116 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,3),(1,0),(1,2),(2,2),(3,2),(3,4),(4,1)]
    [] (by decide +kernel)

def r7_117 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,5),(2,0),(2,1),(2,2),(3,1)]
    [⟨(0,0), r8_69, ⟨0,-1,10,6,true,2⟩⟩] (by decide +kernel)

def r7_118 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(0,5),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(0,6), r8_127, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_119 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,1),(1,4),(2,2),(2,3),(2,5),(3,0),(4,3)]
    [] (by decide +kernel)

def r7_120 : Trail.Row Classified [16, 23, 32, 43] :=
  Trail.accept 16 [(0,2),(1,1),(1,2),(1,4),(2,0),(2,1),(2,2)]
    [] (by decide +kernel)

def r6_0 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,1),(3,1),(4,4)]
    [] (by decide +kernel)

def r6_1 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(2,0),(2,1),(3,0),(3,3),(4,1)]
    [] (by decide +kernel)

def r6_2 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(2,1),(2,3),(3,0),(4,1)]
    [] (by decide +kernel)

def r6_3 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(2,2),(2,3),(3,1),(3,2)]
    [⟨(4,2), r7_0, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r6_4 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,1),(1,3),(3,3)]
    [] (by decide +kernel)

def r6_5 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,1),(3,1),(3,3)]
    [] (by decide +kernel)

def r6_6 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(4,2), r7_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_7 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,0),(2,0),(2,2),(3,1)]
    [] (by decide +kernel)

def r6_8 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,2),(1,3),(2,0),(5,1)]
    [] (by decide +kernel)

def r6_9 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(3,3),(4,0),(4,2),(5,1),(5,2)]
    [] (by decide +kernel)

def r6_10 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(4,0),(4,2),(5,1),(5,2)]
    [] (by decide +kernel)

def r6_11 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,2),(2,0),(2,5),(3,2)]
    [] (by decide +kernel)

def r6_12 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,3),(2,0),(2,2),(3,0),(3,1)]
    [⟨(2,2), r7_1, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_13 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,3),(2,0),(2,2),(5,2)]
    [] (by decide +kernel)

def r6_14 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(3,0),(4,1),(4,3),(5,0),(5,1)]
    [] (by decide +kernel)

def r6_15 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,2),(3,0),(4,1),(5,0),(5,1)]
    [] (by decide +kernel)

def r6_16 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(1,2),(2,2),(4,0)]
    [⟨(0,4), r7_38, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r6_17 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,2),(1,3),(2,0),(4,1)]
    [] (by decide +kernel)

def r6_18 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(2,3),(4,1)]
    [⟨(4,2), r7_3, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_19 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(2,0),(2,2),(4,0)]
    [⟨(0,4), r7_39, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,-2), r7_3, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r7_2, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(4,-4), r7_4, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(6,2), r7_5, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_20 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,3),(2,0),(2,2),(4,2)]
    [⟨(4,8), r7_4, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_21 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(2,0),(3,2),(4,0)]
    [] (by decide +kernel)

def r6_22 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(2,0),(3,1),(4,0)]
    [⟨(4,4), r7_5, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_23 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(3,2),(3,3),(4,1),(4,2)]
    [] (by decide +kernel)

def r6_24 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,0),(3,1),(3,2),(4,0),(4,1)]
    [] (by decide +kernel)

def r6_25 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,0),(2,2),(2,4),(3,1)]
    [⟨(2,2), r7_3, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,4), r7_6, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_26 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,4)]
    [] (by decide +kernel)

def r6_27 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1)]
    [⟨(-2,0), r7_114, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), r7_42, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,4), r7_79, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-1,1), r7_88, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(0,-2), r7_35, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(1,1), r7_62, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,3), r7_63, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(2,-2), r7_114, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), r7_7, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_23, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,1), r7_10, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), r7_32, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(4,-2), r7_107, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,0), r7_51, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(4,4), r7_52, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,6), r7_89, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r6_28 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(1,2),(2,0),(2,1)]
    [⟨(0,4), r7_52, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(2,0), r7_7, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,4), r7_52, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_29 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,1),(1,3),(4,3)]
    [] (by decide +kernel)

def r6_30 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(0,2),(1,0),(1,2),(2,1)]
    [⟨(-2,0), r7_82, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,4), r7_82, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(2,2), r7_7, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_31 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,4),(1,0),(1,1),(2,0),(3,1)]
    [] (by decide +kernel)

def r6_32 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,0),(1,1),(2,0),(3,1),(3,3)]
    [] (by decide +kernel)

def r6_33 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,0),(1,1),(2,0),(2,3),(3,1)]
    [] (by decide +kernel)

def r6_34 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(1,0),(2,0),(2,2),(3,1)]
    [] (by decide +kernel)

def r6_35 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,2),(3,1),(3,2),(3,3)]
    [⟨(2,2), r7_10, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r7_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r7_41, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r6_36 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,0), r7_12, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r7_13, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_91, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,-2), r7_9, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r7_11, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r7_8, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(8,2), r7_43, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_37 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(0,2),(1,0),(1,2),(3,1)]
    [⟨(2,2), r7_11, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r6_38 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), r7_14, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r7_10, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r7_12, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r7_13, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), r7_44, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_39 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,3),(0,4),(1,2),(1,4),(3,3)]
    [] (by decide +kernel)

def r6_40 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,1),(2,3),(3,0),(3,2),(4,2)]
    [] (by decide +kernel)

def r6_41 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,3),(3,0),(3,2),(3,3),(4,2)]
    [] (by decide +kernel)

def r6_42 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,2),(2,3),(3,0),(3,2),(4,2)]
    [] (by decide +kernel)

def r6_43 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(6,2), r7_15, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r6_44 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(1,3),(2,0),(4,3)]
    [] (by decide +kernel)

def r6_45 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,1),(1,2),(2,1)]
    [⟨(-4,2), r7_43, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,-2), r7_0, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,0), r7_71, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), r7_42, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,4), r7_76, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(-1,1), r7_106, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(-1,3), r7_94, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(0,-2), r7_19, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), r7_7, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r7_76, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r7_65, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(1,3), r7_66, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(1,5), r7_94, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(2,-2), r7_24, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,6), r7_42, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,8), r7_43, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,1), r7_14, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), r7_65, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(3,5), r7_106, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-2), r7_92, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), r7_55, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,4), r7_7, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,6), r7_71, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,0), r7_92, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r7_24, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), r7_19, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), r7_0, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r6_46 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(2,0),(2,1),(3,1),(3,3)]
    [⟨(4,4), r7_16, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_47 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,3),(2,2),(3,2),(3,3),(4,2)]
    [⟨(6,2), r7_16, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r6_48 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(6,2), r7_17, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r6_49 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,2),(2,3),(3,3),(4,0),(4,2)]
    [] (by decide +kernel)

def r6_50 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,1),(2,2),(3,1),(3,2)]
    [⟨(0,0), r7_93, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,2), r7_19, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_18, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,3), r7_15, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(6,0), r7_87, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r7_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r7_45, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_51 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(0,4),(1,1),(2,0),(3,1)]
    [] (by decide +kernel)

def r6_52 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(1,3),(3,1)]
    [⟨(2,2), r7_18, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r6_53 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(1,2),(2,2),(3,0)]
    [⟨(0,4), r7_86, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r6_54 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,2),(1,4),(3,0),(3,3),(3,4)]
    [] (by decide +kernel)

def r6_55 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(4,2), r7_18, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_56 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(2,1),(2,2),(4,3)]
    [] (by decide +kernel)

def r6_57 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,0),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r6_58 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(2,0),(2,2),(3,1),(3,2)]
    [⟨(0,0), r7_94, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,6), r7_20, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r7_19, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r7_49, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,-2), r7_98, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,6), r7_10, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r7_111, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), r7_47, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_59 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,3),(2,0),(2,2),(3,1),(3,2)]
    [⟨(2,2), r7_20, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_60 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(2,0),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r6_61 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,2),(2,0),(2,3),(3,2)]
    [⟨(4,2), r7_20, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r6_62 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,2),(2,3),(3,0),(3,3),(4,2)]
    [] (by decide +kernel)

def r6_63 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,3),(2,2),(2,3),(3,3),(4,2)]
    [⟨(4,8), r7_8, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r6_64 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [] (by decide +kernel)

def r6_65 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,3),(2,0),(2,1),(4,0)]
    [] (by decide +kernel)

def r6_66 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,-2), r7_22, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r7_23, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r7_24, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r7_21, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(4,-2), r7_18, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(5,1), r7_16, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), r7_11, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r7_120, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_67 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,0),(2,1),(3,0),(3,1)]
    [⟨(2,2), r7_25, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r7_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r7_19, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r7_23, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r7_17, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), r7_12, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_68 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,4),(1,1),(2,0),(3,1),(3,3)]
    [] (by decide +kernel)

def r6_69 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,4),(1,1),(1,3),(2,0),(3,1)]
    [] (by decide +kernel)

def r6_70 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,3),(2,1),(3,1),(3,3),(4,2)]
    [⟨(4,4), r7_21, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(6,-2), r7_27, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r6_71 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(2,3),(3,1)]
    [⟨(0,6), r7_95, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), r7_22, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(3,3), r7_27, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), r7_28, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_72 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(2,0),(2,3),(3,1),(3,3)]
    [] (by decide +kernel)

def r6_73 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(2,0),(3,1),(3,3),(3,4)]
    [] (by decide +kernel)

def r6_74 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,1)]
    [⟨(2,2), r7_24, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), r7_28, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_75 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,4),(2,1),(3,0),(4,1),(4,3)]
    [] (by decide +kernel)

def r6_76 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(2,0),(2,2),(3,0)]
    [⟨(0,4), r7_96, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,-2), r7_28, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r6_77 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,0),(3,0),(3,1)]
    [⟨(4,2), r7_25, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_78 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,1),(2,0),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_79 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,2),(1,4),(3,0),(3,3)]
    [] (by decide +kernel)

def r6_80 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,2),(1,4),(3,0),(3,2),(3,3)]
    [] (by decide +kernel)

def r6_81 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(2,2),(3,0),(4,3)]
    [⟨(2,4), r7_21, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r7_29, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_82 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,2),(2,3),(3,1),(3,2)]
    [⟨(3,3), r7_29, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,2), r7_22, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r7_91, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r6_83 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,1),(2,2),(2,3),(3,0),(3,1)]
    [⟨(6,4), r7_9, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r6_84 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,1),(1,2),(1,4),(3,0)]
    [] (by decide +kernel)

def r6_85 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,4), r7_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_23, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_13, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_86 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(0,3),(1,2),(1,4),(3,0)]
    [] (by decide +kernel)

def r6_87 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,4), r7_31, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_24, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_88 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,2),(2,1),(2,2),(3,0),(3,1)]
    [⟨(2,0), r7_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r7_31, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_12, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_89 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,1),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r6_90 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(2,3),(3,0),(3,1)]
    [⟨(2,4), r7_32, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r7_49, ⟨0,1,2,0,true,2⟩⟩] (by decide +kernel)

def r6_91 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(1,2),(1,4),(3,0),(3,2)]
    [] (by decide +kernel)

def r6_92 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,3),(1,2),(1,4),(3,0),(3,2)]
    [] (by decide +kernel)

def r6_93 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,1),(3,0),(3,1)]
    [⟨(2,4), r7_33, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_25, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_94 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,2),(2,1),(3,0),(3,1)]
    [⟨(-2,0), r7_5, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(2,2), r7_33, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r7_20, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r7_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r7_30, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_32, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_14, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_95 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,0),(2,2),(2,3),(3,1)]
    [⟨(2,2), r7_28, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(3,3), r7_34, ⟨-1,-1,4,10,false,2⟩⟩] (by decide +kernel)

def r6_96 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,0),(1,2),(1,3),(2,1),(2,2)]
    [⟨(2,2), r7_31, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r6_97 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,1),(1,2),(2,1),(3,2)]
    [⟨(0,2), r7_19, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,4), r7_35, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), r7_84, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,0), r7_110, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r6_98 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,0),(2,2),(3,1),(3,2),(4,0)]
    [⟨(2,2), r7_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), r7_4, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,2), r7_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r7_67, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_99 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(2,2),(3,1),(3,2),(4,0)]
    [⟨(4,0), r7_37, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_100 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,0),(1,1),(2,1),(2,2),(3,0)]
    [⟨(4,0), r7_35, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_101 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(2,0),(3,1),(3,2),(4,0)]
    [⟨(4,4), r7_37, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_102 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,1),(1,5),(3,1)]
    [] (by decide +kernel)

def r6_103 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,2),(2,1),(2,3),(5,2)]
    [] (by decide +kernel)

def r6_104 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,2),(2,3),(3,0),(5,2)]
    [] (by decide +kernel)

def r6_105 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,2),(2,3),(3,2),(5,2)]
    [] (by decide +kernel)

def r6_106 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(1,5),(3,1)]
    [] (by decide +kernel)

def r6_107 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(3,1),(4,0),(4,1),(4,2)]
    [⟨(4,4), r7_39, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r7_38, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), r7_118, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r6_108 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(3,1),(3,3),(4,0),(4,1),(4,2)]
    [⟨(10,2), r7_117, ⟨0,-1,6,10,true,2⟩⟩] (by decide +kernel)

def r6_109 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,0),(2,0),(2,4),(3,1)]
    [] (by decide +kernel)

def r6_110 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(2,1),(2,2),(3,2),(4,0)]
    [] (by decide +kernel)

def r6_111 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(2,0),(2,2),(3,2),(4,0)]
    [⟨(0,4), r7_74, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(4,-4), r7_6, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(6,2), r7_37, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_112 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,1),(2,3),(3,0),(4,3),(5,1)]
    [] (by decide +kernel)

def r6_113 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)]
    [⟨(-2,-2), r7_90, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,0), r7_25, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,2), r7_25, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r7_90, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), r7_1, ⟨-1,1,6,2,false,2⟩⟩,
     ⟨(0,-4), r7_87, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,-2), r7_51, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,4), r7_51, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(0,6), r7_87, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,-1), r7_20, ⟨-1,1,6,2,false,2⟩⟩,
     ⟨(1,1), r7_77, ⟨-1,1,6,2,false,2⟩⟩,
     ⟨(1,3), r7_20, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(2,-4), r7_11, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(2,-2), r7_7, ⟨0,1,2,0,false,2⟩⟩,
     ⟨(2,4), r7_7, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,6), r7_11, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,-1), r7_20, ⟨1,-1,2,6,true,2⟩⟩,
     ⟨(3,1), r7_77, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), r7_20, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(4,-4), r7_87, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), r7_51, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,4), r7_51, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,6), r7_87, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,1), r7_1, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(6,-2), r7_90, ⟨-1,0,6,2,false,2⟩⟩,
     ⟨(6,0), r7_25, ⟨-1,0,6,2,false,2⟩⟩,
     ⟨(6,2), r7_25, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,4), r7_90, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r6_114 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,3),(3,2),(3,4),(5,2)]
    [] (by decide +kernel)

def r6_115 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,3),(3,2),(4,3),(5,2)]
    [] (by decide +kernel)

def r6_116 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,3),(4,1),(4,3),(5,2)]
    [] (by decide +kernel)

def r6_117 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,0),(1,3),(2,2),(4,1)]
    [⟨(6,8), r7_40, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_118 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,2),(2,1),(3,3),(4,0)]
    [⟨(2,-2), r7_40, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r6_119 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(2,0),(2,2),(3,3),(4,2),(4,3)]
    [] (by decide +kernel)

def r6_120 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(3,1),(3,3),(4,0),(4,1)]
    [] (by decide +kernel)

def r6_121 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,2),(3,1),(4,0),(4,1)]
    [⟨(8,4), r7_39, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_122 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,0),(2,2),(2,4),(3,1)]
    [] (by decide +kernel)

def r6_123 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(1,3),(2,1),(2,2)]
    [⟨(2,4), r7_42, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_23, ⟨0,-1,6,4,true,2⟩⟩] (by decide +kernel)

def r6_124 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(1,4),(2,1),(2,2)]
    [⟨(2,4), r7_43, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_125 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(1,2),(2,0),(2,1),(4,2)]
    [⟨(4,4), r7_45, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r6_126 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,0),(2,2),(3,0),(3,1),(4,0)]
    [⟨(0,4), r7_85, ⟨-1,0,8,4,false,2⟩⟩,
     ⟨(2,2), r7_47, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), r7_46, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), r7_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), r7_41, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(8,2), r7_2, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), r7_69, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_127 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,0),(1,1),(2,0),(2,1),(3,0)]
    [⟨(0,-2), r7_31, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(0,2), r7_25, ⟨-1,0,6,2,false,2⟩⟩,
     ⟨(0,4), r7_108, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(1,1), r7_60, ⟨-1,1,6,0,true,2⟩⟩,
     ⟨(2,-4), r7_18, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), r7_42, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,4), r7_35, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(3,-1), r7_100, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(3,1), r7_99, ⟨1,1,0,0,false,2⟩⟩,
     ⟨(3,3), r7_98, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(4,-4), r7_18, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), r7_42, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(4,4), r7_35, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r7_60, ⟨1,-1,0,6,false,2⟩⟩,
     ⟨(6,-2), r7_31, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), r7_25, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(6,4), r7_108, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r6_128 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,0),(2,2),(3,1)]
    [⟨(0,0), r7_26, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r7_30, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,-2), r7_84, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,2), r7_42, ⟨0,-1,4,6,true,2⟩⟩] (by decide +kernel)

def r6_129 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,0),(2,2),(4,1)]
    [] (by decide +kernel)

def r6_130 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,0),(3,2),(5,1)]
    [] (by decide +kernel)

def r6_131 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,1),(2,2),(3,1)]
    [⟨(2,4), r7_42, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,0), r7_42, ⟨0,-1,4,6,true,2⟩⟩] (by decide +kernel)

def r6_132 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,0),(2,1),(3,1),(3,2),(4,1)]
    [⟨(6,0), r7_43, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_133 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(4,8), r7_46, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r7_41, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(8,0), r7_80, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_134 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(2,0),(3,0),(3,1),(4,0)]
    [⟨(4,4), r7_47, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), r7_44, ⟨0,-1,2,8,false,2⟩⟩] (by decide +kernel)

def r6_135 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-2,2), r7_13, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,0), r7_50, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), r7_52, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r7_49, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(2,-2), r7_64, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,4), r7_51, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_26, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,1), r7_41, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), r7_48, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(4,-2), r7_108, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,8), r7_2, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,1), r7_3, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(6,0), r7_107, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), r7_71, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(8,4), r7_36, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r6_136 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)]
    [⟨(2,2), r7_51, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_137 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,2),(1,4),(2,1),(2,2)]
    [⟨(-2,4), r7_49, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,6), r7_54, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r7_43, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_53, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r7_78, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(6,4), r7_48, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_138 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(1,4),(2,1),(2,2)]
    [⟨(2,4), r7_54, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_139 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(1,5),(2,1),(2,2)]
    [] (by decide +kernel)

def r6_140 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]
    [⟨(0,0), r7_52, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(0,2), r7_55, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r7_54, ⟨-1,-1,6,4,true,2⟩⟩,
     ⟨(2,-2), r7_31, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(3,1), r7_44, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), r7_53, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(4,4), r7_51, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,0), r7_109, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), r7_79, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_141 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,1),(1,3),(3,0)]
    [] (by decide +kernel)

def r6_142 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,3),(2,2),(3,0)]
    [] (by decide +kernel)

def r6_143 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
    [⟨(2,2), r7_55, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_144 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,1),(2,2),(3,0),(3,1),(4,3)]
    [] (by decide +kernel)

def r6_145 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,0),(2,1),(2,2),(3,1),(4,0)]
    [⟨(0,4), r7_83, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,2), r7_56, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-4), r7_46, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), r7_48, ⟨0,-1,2,8,false,2⟩⟩,
     ⟨(6,0), r7_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,4), r7_72, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r6_146 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(2,0),(2,2),(2,3),(4,2)]
    [⟨(0,0), r7_75, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(2,6), r7_49, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r7_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r7_58, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_147 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-4,0), r7_39, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-4,4), r7_39, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), r7_96, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), r7_14, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r7_96, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), r7_67, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,2), r7_59, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), r7_67, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(1,1), r7_57, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,3), r7_57, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(2,-4), r7_61, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(2,-2), r7_65, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,0), r7_50, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r7_50, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,6), r7_65, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,8), r7_61, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(3,-1), r7_6, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,1), r7_46, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), r7_46, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,5), r7_6, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(4,-4), r7_69, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,8), r7_69, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r7_4, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(5,3), r7_4, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(6,-2), r7_97, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,0), r7_110, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), r7_66, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), r7_110, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,6), r7_97, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,0), r7_72, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), r7_72, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_148 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(1,2),(2,0),(2,1),(2,2)]
    [⟨(-4,0), r7_38, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,0), r7_86, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), r7_12, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,-4), r7_38, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,-2), r7_86, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), r7_50, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(0,2), r7_51, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,6), r7_109, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), r7_101, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r7_58, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(1,3), r7_47, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(1,5), r7_5, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(2,-2), r7_12, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,0), r7_51, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_76, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(2,8), r7_120, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r7_47, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,3), r7_56, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,5), r7_37, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(4,6), r7_35, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,8), r7_45, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(5,1), r7_5, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(5,3), r7_37, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,0), r7_109, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r7_76, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,4), r7_35, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,6), r7_68, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(8,0), r7_101, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), r7_120, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), r7_45, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r6_149 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,1),(2,0),(2,1),(2,2)]
    [⟨(0,0), r7_59, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), r7_52, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r7_51, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,6), r7_82, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(6,2), r7_33, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r6_150 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,4), r7_60, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r7_17, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r6_151 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,2),(2,3),(3,3),(4,2)]
    [⟨(4,8), r7_46, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r7_49, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r6_152 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(2,0),(2,1),(3,1),(4,0)]
    [⟨(2,-2), r7_53, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,4), r7_56, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), r7_53, ⟨0,-1,2,8,false,2⟩⟩] (by decide +kernel)

def r6_153 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(2,2),(3,2),(4,1)]
    [⟨(2,4), r7_53, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,0), r7_54, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r6_154 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,0),(3,1),(3,2),(4,2),(5,1)]
    [] (by decide +kernel)

def r6_155 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(2,2),(2,3),(4,1)]
    [⟨(0,6), r7_81, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(2,4), r7_48, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), r7_57, ⟨1,0,0,2,false,2⟩⟩] (by decide +kernel)

def r6_156 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(2,2),(3,0),(4,1)]
    [⟨(2,4), r7_54, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,-2), r7_58, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,4), r7_54, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r6_157 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,1),(2,2),(3,0),(5,1)]
    [] (by decide +kernel)

def r6_158 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,1),(1,2),(2,0),(2,1)]
    [⟨(-2,2), r7_30, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,2), r7_52, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(2,-2), r7_30, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), r7_52, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(4,4), r7_50, ⟨0,-1,0,4,false,2⟩⟩] (by decide +kernel)

def r6_159 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(2,1),(2,2),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_160 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,1),(1,2),(1,4),(3,2)]
    [⟨(-2,4), r7_57, ⟨1,0,2,8,true,2⟩⟩] (by decide +kernel)

def r6_161 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(2,1),(2,3),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_162 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(2,0),(3,1),(3,3),(4,0),(4,1)]
    [] (by decide +kernel)

def r6_163 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(2,1),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_164 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [] (by decide +kernel)

def r6_165 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(2,1),(2,2),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_166 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(3,0),(3,1),(4,0),(5,1),(5,3)]
    [] (by decide +kernel)

def r6_167 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(3,3),(4,0),(4,1),(5,0),(5,2)]
    [] (by decide +kernel)

def r6_168 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,2),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,0), r7_61, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_169 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(2,0),(2,1),(2,2),(4,2)]
    [⟨(6,2), r7_8, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_170 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,1),(2,2),(3,1),(3,3)]
    [⟨(2,2), r7_62, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_9, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r7_113, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), r7_48, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r6_171 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(2,0),(2,1),(3,1),(3,3)]
    [⟨(4,4), r7_62, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_172 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,2),(2,0),(2,2),(3,1),(3,3)]
    [⟨(2,2), r7_63, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r6_173 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,1),(2,1),(2,3),(3,2)]
    [⟨(2,4), r7_63, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_174 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,0),(2,1),(2,2),(3,0),(3,2)]
    [⟨(6,2), r7_11, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_175 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,3),(2,0),(2,2),(2,3),(4,4)]
    [] (by decide +kernel)

def r6_176 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,1),(2,2),(2,4),(3,3),(4,0)]
    [⟨(2,-2), r7_119, ⟨-1,0,8,2,true,2⟩⟩] (by decide +kernel)

def r6_177 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(2,0),(2,1),(3,0),(3,2)]
    [⟨(2,-4), r7_113, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,2), r7_64, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r7_65, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_95, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,-2), r7_62, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), r7_12, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r7_53, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_178 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(2,0),(2,1),(3,0),(3,2)]
    [⟨(2,0), r7_64, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_179 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,2),(2,0),(2,1),(3,0),(3,2)]
    [⟨(2,0), r7_65, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_32, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), r7_13, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r7_54, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_180 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,0),(3,0),(3,2)]
    [⟨(4,2), r7_64, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_181 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,2),(2,0),(3,0),(3,2)]
    [⟨(2,-4), r7_81, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(4,2), r7_65, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_182 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,1),(1,2),(2,1),(2,3)]
    [⟨(0,2), r7_66, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r7_64, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,4), r7_63, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_183 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(1,1),(2,1),(2,3)]
    [⟨(-4,2), r7_80, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(0,-2), r7_83, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), r7_93, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), r7_66, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r7_83, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(4,0), r7_93, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(8,2), r7_80, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r6_184 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,0),(4,0),(4,2),(5,1),(5,2)]
    [] (by decide +kernel)

def r6_185 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(3,2),(5,0)]
    [] (by decide +kernel)

def r6_186 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,2),(2,1),(3,3),(5,0)]
    [] (by decide +kernel)

def r6_187 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,3),(2,0),(2,2),(5,1)]
    [] (by decide +kernel)

def r6_188 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,4),(1,2),(1,3),(2,2),(3,3)]
    [] (by decide +kernel)

def r6_189 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,0),(1,1),(1,3),(2,1),(4,0)]
    [] (by decide +kernel)

def r6_190 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(3,0),(3,1),(4,0),(4,2)]
    [⟨(4,4), r7_67, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-2), r7_15, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), r7_38, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_191 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(3,0),(3,1),(3,3),(4,0),(4,2)]
    [] (by decide +kernel)

def r6_192 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,3),(3,0),(3,1),(4,0),(4,2)]
    [] (by decide +kernel)

def r6_193 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(3,1),(3,3),(4,0),(4,2),(4,3)]
    [] (by decide +kernel)

def r6_194 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(2,0),(2,4),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_195 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(0,4),(1,0),(1,2),(1,4),(3,4)]
    [] (by decide +kernel)

def r6_196 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(1,2),(2,0),(2,1),(3,3)]
    [⟨(4,4), r7_68, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r6_197 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(1,3),(2,1),(2,2),(3,1)]
    [⟨(0,4), r7_63, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(2,4), r7_68, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_62, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,6), r7_97, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r6_198 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,1),(2,0),(2,1),(2,4)]
    [⟨(4,4), r7_69, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_199 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,3),(1,4),(2,3),(3,4)]
    [⟨(2,4), r7_70, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_200 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(1,1),(2,1),(2,2)]
    [⟨(2,4), r7_71, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_89, ⟨0,-1,6,4,true,2⟩⟩] (by decide +kernel)

def r6_201 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,4),(1,2),(1,3),(2,2),(2,4)]
    [⟨(0,4), r7_72, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_202 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(2,1),(3,1)]
    [⟨(2,0), r7_18, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,4), r7_73, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_203 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,1)]
    [⟨(-6,4), r7_117, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,-2), r7_8, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-4,2), r7_41, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,4), r7_104, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,6), r7_17, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,0), r7_62, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,2), r7_73, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r7_77, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), r7_74, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(0,-2), r7_56, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,0), r7_19, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,4), r7_76, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r7_67, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,3), r7_72, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(2,6), r7_33, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r7_44, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,1), r7_39, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), r7_69, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), r7_75, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,-2), r7_115, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(4,0), r7_92, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r7_71, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_66, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r7_105, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,10), r7_118, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,0), r7_99, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), r7_62, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), r7_16, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), r7_70, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,6), r7_15, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r6_204 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,4),(1,3),(2,1),(2,2),(2,4)]
    [⟨(0,4), r7_74, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_205 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,4),(2,3),(3,2),(3,4)]
    [⟨(2,4), r7_75, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_206 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(0,3),(1,0),(1,1),(2,1)]
    [⟨(2,4), r7_76, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_207 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(1,3),(2,0),(2,1),(3,1)]
    [⟨(4,4), r7_77, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_208 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,1),(3,1),(3,3),(4,0),(4,2)]
    [⟨(2,-2), r7_29, ⟨0,-1,6,8,true,2⟩⟩,
     ⟨(4,4), r7_78, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_209 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,1),(1,2),(2,1),(2,2),(3,1)]
    [⟨(0,2), r7_31, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r7_64, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,0), r7_79, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_68, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r7_78, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), r7_70, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(4,-2), r7_22, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), r7_71, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), r7_90, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_210 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(3,1),(3,3),(4,0),(4,2)]
    [] (by decide +kernel)

def r6_211 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,3),(3,1),(3,3),(4,0),(4,2)]
    [] (by decide +kernel)

def r6_212 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,0),(2,2),(3,2)]
    [⟨(4,2), r7_79, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r6_213 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,0),(1,1),(2,1),(2,2),(3,1)]
    [⟨(2,4), r7_79, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_76, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r6_214 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(2,0),(2,1),(4,1),(4,3)]
    [] (by decide +kernel)

def r6_215 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,4), r7_80, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_216 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,2),(3,2),(3,3),(4,0),(4,2)]
    [⟨(4,0), r7_80, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r7_70, ⟨0,1,6,0,false,2⟩⟩] (by decide +kernel)

def r6_217 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,4),(2,2),(3,2),(3,4)]
    [⟨(2,4), r7_81, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r7_34, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r6_218 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(1,2),(2,1),(2,2)]
    [⟨(-4,2), r7_3, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,0), r7_88, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,2), r7_28, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), r7_20, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-2), r7_37, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,4), r7_82, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), r7_81, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,2), r7_71, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_30, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r7_54, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), r7_80, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(4,-2), r7_111, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,6), r7_65, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(6,0), r7_100, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,4), r7_63, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,8), r7_21, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,2), r7_78, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r6_219 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,1),(1,4),(3,2),(3,4)]
    [] (by decide +kernel)

def r6_220 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,4),(1,2),(2,2),(2,4),(3,1)]
    [⟨(-2,6), r7_34, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r6_221 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,1)]
    [⟨(0,0), r7_32, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r7_20, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,-2), r7_58, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,4), r7_84, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r7_73, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_28, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), r7_106, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_222 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,4),(2,1),(2,2),(2,4),(3,1)]
    [] (by decide +kernel)

def r6_223 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,2),(1,3),(2,0),(3,1)]
    [⟨(4,4), r7_84, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_224 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(0,4),(2,2),(2,4),(3,1)]
    [] (by decide +kernel)

def r6_225 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,2),(2,1),(2,2),(3,2)]
    [⟨(-2,0), r7_102, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(-2,4), r7_47, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,-2), r7_60, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(0,6), r7_63, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,2), r7_76, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,6), r7_84, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), r7_48, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), r7_83, ⟨-1,-1,2,10,false,2⟩⟩,
     ⟨(4,-2), r7_10, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), r7_82, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,6), r7_77, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(5,3), r7_85, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(6,0), r7_65, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,2), r7_26, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,2), r7_53, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r6_226 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(2,1),(2,2),(4,1)]
    [⟨(2,4), r7_78, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(4,6), r7_81, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(6,8), r7_27, ⟨0,-1,8,8,true,2⟩⟩] (by decide +kernel)

def r6_227 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(2,0),(2,1),(4,1)]
    [] (by decide +kernel)

def r6_228 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,0),(1,1),(1,2),(2,2),(3,1)]
    [⟨(4,0), r7_82, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,2), r7_79, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_229 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,2),(3,0),(3,1),(3,2)]
    [⟨(4,2), r7_87, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_230 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(2,3),(3,0)]
    [⟨(4,2), r7_88, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_231 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,0),(2,1),(3,0),(3,1)]
    [⟨(2,2), r7_90, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,-2), r7_0, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,4), r7_89, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_91, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r7_117, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,4), r7_86, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_232 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(0,0), r7_93, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,0), r7_89, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r7_92, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r7_118, ⟨1,-1,-4,6,false,2⟩⟩,
     ⟨(6,4), r7_87, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,0), r7_101, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), r7_36, ⟨1,0,0,4,true,2⟩⟩] (by decide +kernel)

def r6_233 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,1),(1,3),(3,1)]
    [] (by decide +kernel)

def r6_234 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,0),(2,2),(3,0),(3,1)]
    [⟨(4,2), r7_89, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_235 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,1),(2,0),(3,0),(3,1)]
    [⟨(4,2), r7_90, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_236 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(2,1),(3,0)]
    [⟨(-2,0), r7_37, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,4), r7_102, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,6), r7_60, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(2,2), r7_92, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), r7_1, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), r7_88, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_94, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_237 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,0),(1,1),(1,3),(3,1)]
    [] (by decide +kernel)

def r6_238 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(3,0),(3,2)]
    [⟨(-2,4), r7_85, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(2,2), r7_93, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,2), r7_94, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_239 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(1,2),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_240 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,0),(1,3),(2,2),(3,1)]
    [] (by decide +kernel)

def r6_241 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,2),(2,1),(3,0),(3,2)]
    [⟨(2,0), r7_94, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_242 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,1),(3,0),(3,1),(3,2)]
    [⟨(2,4), r7_96, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_86, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_95, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r7_105, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r6_243 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,1),(2,3),(3,0),(3,1),(3,2)]
    [⟨(2,0), r7_95, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r7_104, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r6_244 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,1),(2,2),(3,1),(3,2)]
    [] (by decide +kernel)

def r6_245 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(2,2),(2,3),(3,1),(3,2)]
    [] (by decide +kernel)

def r6_246 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,0),(2,2),(3,1),(3,3)]
    [⟨(2,2), r7_88, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r6_247 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,1),(3,0),(3,1),(3,3)]
    [] (by decide +kernel)

def r6_248 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,1),(2,2),(3,0),(3,1),(3,3)]
    [] (by decide +kernel)

def r6_249 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,1),(2,2),(3,0),(3,1)]
    [⟨(4,0), r7_89, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_250 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,1),(2,1),(3,0),(3,1)]
    [⟨(4,0), r7_90, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_251 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,1),(2,3),(3,0),(3,1)]
    [⟨(3,3), r7_119, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(4,0), r7_91, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r7_95, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_252 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,2),(2,1),(3,0),(3,1)]
    [⟨(6,4), r7_96, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_253 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(1,0),(2,1),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_254 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(2,1),(2,2),(3,0),(3,1)]
    [⟨(4,0), r7_92, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_255 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,0),(1,2),(2,1),(2,3),(3,1)]
    [] (by decide +kernel)

def r6_256 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,2),(1,5),(2,3),(3,2)]
    [] (by decide +kernel)

def r6_257 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,1),(1,2),(2,3),(3,0)]
    [⟨(-2,4), r7_21, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(4,2), r7_97, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_258 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,1),(2,2),(3,0),(3,2),(3,3)]
    [] (by decide +kernel)

def r6_259 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(2,1),(2,3),(3,0),(3,2),(3,3)]
    [⟨(2,4), r7_98, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_260 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,1),(2,2),(3,3)]
    [] (by decide +kernel)

def r6_261 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,2),(1,3),(2,2),(3,3)]
    [⟨(2,2), r7_99, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_262 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,0),(2,2),(3,3)]
    [] (by decide +kernel)

def r6_263 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,3),(2,4),(3,1),(3,3),(4,4)]
    [] (by decide +kernel)

def r6_264 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(2,1),(2,3),(3,0),(3,2)]
    [⟨(2,4), r7_100, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_265 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(1,2),(2,1),(3,0),(3,2)]
    [⟨(2,0), r7_97, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,6), r7_100, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_266 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,3),(2,1),(2,3),(3,0),(3,2)]
    [] (by decide +kernel)

def r6_267 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,2),(1,5),(2,2),(2,3)]
    [] (by decide +kernel)

def r6_268 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,2),(1,3),(1,5),(2,2)]
    [] (by decide +kernel)

def r6_269 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(1,1),(2,0),(2,1),(2,2)]
    [⟨(0,0), r7_67, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), r7_101, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r7_102, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r7_85, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r7_17, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_270 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(1,2),(2,0),(2,1),(3,3)]
    [⟨(-2,2), r7_103, ⟨1,0,2,0,false,2⟩⟩] (by decide +kernel)

def r6_271 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,4),(2,1),(2,2),(3,0),(3,1)]
    [⟨(8,6), r7_103, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_272 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(1,2),(2,0),(2,1),(2,3)]
    [] (by decide +kernel)

def r6_273 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,3),(2,0),(2,2),(3,2),(4,2)]
    [] (by decide +kernel)

def r6_274 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,5),(1,0),(2,1),(2,3),(3,1)]
    [] (by decide +kernel)

def r6_275 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(1,2),(1,3),(2,5),(3,0)]
    [] (by decide +kernel)

def r6_276 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(3,1),(3,3),(4,4),(5,3)]
    [] (by decide +kernel)

def r6_277 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(3,0),(3,2),(3,3),(4,3),(5,2)]
    [] (by decide +kernel)

def r6_278 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,4),(1,0),(1,1),(2,1),(2,3)]
    [⟨(2,4), r7_105, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_279 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,0),(1,1),(2,0),(2,2),(4,2)]
    [] (by decide +kernel)

def r6_280 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,0),(2,2),(3,2),(3,3),(4,2)]
    [⟨(6,2), r7_104, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r6_281 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(2,1),(3,1),(3,2),(4,1)]
    [⟨(6,0), r7_105, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r6_282 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(2,2),(2,3),(3,0),(3,3),(4,2)]
    [] (by decide +kernel)

def r6_283 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,2),(1,4),(2,0),(3,2)]
    [] (by decide +kernel)

def r6_284 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(2,0),(2,2),(3,2),(3,3)]
    [] (by decide +kernel)

def r6_285 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,3),(2,0),(2,2),(3,2),(3,3)]
    [] (by decide +kernel)

def r6_286 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(1,3),(2,0),(2,2),(3,2)]
    [⟨(4,8), r7_75, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r6_287 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,1),(1,3),(2,4),(4,0)]
    [] (by decide +kernel)

def r6_288 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,3),(2,2),(4,0)]
    [] (by decide +kernel)

def r6_289 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,1),(1,3),(3,3),(4,0)]
    [] (by decide +kernel)

def r6_290 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,1),(1,3),(3,2),(4,0)]
    [] (by decide +kernel)

def r6_291 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,3),(2,2),(3,3),(4,0)]
    [] (by decide +kernel)

def r6_292 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,0),(1,3),(2,2),(4,0)]
    [] (by decide +kernel)

def r6_293 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,3),(2,0),(2,2),(4,0)]
    [] (by decide +kernel)

def r6_294 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,1),(2,3),(4,2)]
    [⟨(6,-2), r7_40, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r6_295 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(2,0),(3,2),(3,3),(4,1),(4,2)]
    [] (by decide +kernel)

def r6_296 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(2,0),(2,2),(3,1),(4,4)]
    [] (by decide +kernel)

def r6_297 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(3,1),(3,2),(4,0),(4,1)]
    [] (by decide +kernel)

def r6_298 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,3),(1,0),(1,2),(3,0),(3,4)]
    [] (by decide +kernel)

def r6_299 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(2,0),(2,1),(2,2),(3,2)]
    [⟨(6,2), r7_0, ⟨0,-1,6,6,true,2⟩⟩] (by decide +kernel)

def r6_300 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(1,2),(2,0),(2,1),(3,2)]
    [] (by decide +kernel)

def r6_301 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(2,0),(2,1),(2,3),(3,2)]
    [] (by decide +kernel)

def r6_302 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,3)]
    [⟨(0,4), r7_88, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,2), r7_106, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_303 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(3,1),(3,3)]
    [⟨(4,4), r7_106, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_304 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,1),(0,3),(1,1),(2,0),(2,1)]
    [⟨(2,0), r7_87, ⟨0,-1,6,4,true,2⟩⟩] (by decide +kernel)

def r6_305 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,1),(1,2),(2,0),(2,1)]
    [⟨(0,4), r7_109, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(2,0), r7_92, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r7_107, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_110, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_306 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(1,2),(2,0),(2,1),(2,3)]
    [⟨(0,2), r7_110, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r7_108, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_307 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(1,1),(1,2),(2,0),(2,1)]
    [⟨(0,2), r7_109, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(4,4), r7_109, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_308 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,1),(2,1),(2,2),(2,4)]
    [⟨(2,6), r7_111, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_69, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_309 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,1),(1,3),(2,4)]
    [⟨(4,4), r7_111, ⟨-1,0,4,8,false,2⟩⟩] (by decide +kernel)

def r6_310 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(2,2),(2,3),(3,2),(3,4)]
    [⟨(2,4), r7_113, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r7_112, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_311 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(1,1),(1,2),(2,2)]
    [⟨(-2,4), r7_84, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(0,4), r7_114, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), r7_113, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,2), r7_71, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_312 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(0,3),(1,0),(1,1),(2,2)]
    [⟨(2,4), r7_114, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_313 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,2),(2,4),(3,1)]
    [⟨(-2,6), r7_112, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(6,6), r7_21, ⟨0,-1,8,6,true,2⟩⟩] (by decide +kernel)

def r6_314 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,2),(1,3),(2,2),(2,4)]
    [⟨(-2,6), r7_113, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,8), r7_72, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r7_115, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,0), r7_83, ⟨-1,0,4,8,false,2⟩⟩,
     ⟨(4,6), r7_101, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r6_315 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,1),(2,2),(2,4)]
    [] (by decide +kernel)

def r6_316 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(2,1),(2,2)]
    [⟨(0,4), r7_82, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(2,0), r7_23, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,4), r7_114, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(6,2), r7_73, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_317 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,2),(1,3),(2,0),(2,1)]
    [⟨(0,4), r7_79, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,0), r7_24, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r7_114, ⟨-1,0,4,6,false,2⟩⟩] (by decide +kernel)

def r6_318 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,3),(2,1),(2,2),(2,4)]
    [⟨(0,8), r7_74, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r7_111, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_319 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)]
    [⟨(-4,2), r7_9, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-2,0), r7_64, ⟨0,-1,6,2,true,2⟩⟩,
     ⟨(-2,2), r7_114, ⟨-1,0,2,6,false,2⟩⟩,
     ⟨(-2,4), r7_76, ⟨-1,0,2,6,false,2⟩⟩,
     ⟨(-1,3), r7_111, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(0,0), r7_25, ⟨0,-1,6,2,true,2⟩⟩,
     ⟨(1,1), r7_102, ⟨-1,-1,6,2,true,2⟩⟩,
     ⟨(1,3), r7_115, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(1,5), r7_102, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(2,6), r7_25, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), r7_111, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,2), r7_76, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r7_114, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r7_64, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), r7_9, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r6_320 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,1),(2,2),(3,1),(3,3),(4,0)]
    [⟨(2,-2), r7_112, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r7_113, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,4), r7_78, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_321 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(2,2),(3,2)]
    [⟨(0,4), r7_28, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(3,3), r7_116, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,2), r7_28, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r6_322 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(3,3),(4,0),(4,1),(5,0),(5,2)]
    [] (by decide +kernel)

def r6_323 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,4),(2,0),(2,2),(2,5),(3,3)]
    [] (by decide +kernel)

def r6_324 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,1),(1,2),(2,0),(3,2)]
    [] (by decide +kernel)

def r6_325 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,1),(1,3),(3,2)]
    [] (by decide +kernel)

def r6_326 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,2),(2,0),(2,3),(3,2)]
    [⟨(2,6), r7_95, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), r7_106, ⟨0,-1,0,6,false,2⟩⟩] (by decide +kernel)

def r6_327 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,1),(2,2),(3,0),(3,2),(3,3)]
    [] (by decide +kernel)

def r6_328 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,5),(1,0),(1,1),(2,1),(2,3)]
    [⟨(2,4), r7_118, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_329 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,1),(1,2),(2,3)]
    [⟨(0,2), r7_108, ⟨-1,0,4,0,true,2⟩⟩] (by decide +kernel)

def r6_330 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(3,0),(3,2),(4,2),(4,3),(5,2)]
    [⟨(8,2), r7_117, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r6_331 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,2),(3,0),(4,0),(4,2),(5,1)]
    [] (by decide +kernel)

def r6_332 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,5),(1,0),(2,1),(2,3),(3,3)]
    [] (by decide +kernel)

def r6_333 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,1),(2,5),(3,0),(4,1),(4,3)]
    [] (by decide +kernel)

def r6_334 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(3,0),(3,2),(3,3),(4,3),(5,2)]
    [] (by decide +kernel)

def r6_335 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,4),(2,3),(2,5),(3,0),(4,3)]
    [] (by decide +kernel)

def r6_336 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,3),(1,5),(2,0),(3,3),(4,3)]
    [] (by decide +kernel)

def r6_337 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,2),(1,3),(1,5),(2,0),(3,3)]
    [⟨(-2,2), r7_119, ⟨1,0,2,0,false,2⟩⟩] (by decide +kernel)

def r6_338 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,3),(1,5),(2,0),(3,2),(3,3)]
    [] (by decide +kernel)

def r6_339 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,4),(1,3),(1,5),(2,0),(3,3)]
    [] (by decide +kernel)

def r6_340 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(2,0),(2,2),(3,2),(3,3),(4,0)]
    [⟨(8,4), r7_80, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_341 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(2,2),(4,4)]
    [] (by decide +kernel)

def r6_342 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(3,1),(4,4)]
    [] (by decide +kernel)

def r6_343 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,0),(1,2),(1,3),(2,2),(3,4)]
    [⟨(8,2), r7_103, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r6_344 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,4),(1,0),(2,1),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_345 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,4),(2,1),(2,2),(3,0),(3,1)]
    [] (by decide +kernel)

def r6_346 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(1,2),(2,0),(2,2),(3,3)]
    [⟨(-2,2), r7_116, ⟨1,0,2,8,true,2⟩⟩,
     ⟨(2,6), r7_113, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(4,8), r7_81, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r6_347 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(0,4),(1,0),(1,1),(2,2)]
    [⟨(0,0), r7_2, ⟨0,-1,8,4,true,2⟩⟩] (by decide +kernel)

def r6_348 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(1,4),(2,0),(2,1),(2,2)]
    [⟨(0,0), r7_61, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(2,4), r7_120, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r7_104, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_349 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,1),(1,2),(1,4),(2,0),(2,1)]
    [⟨(4,4), r7_120, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r6_350 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(0,4),(1,0),(1,1),(2,3)]
    [] (by decide +kernel)

def r6_351 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(0,4),(1,0),(1,1),(1,3)]
    [] (by decide +kernel)

def r6_352 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(2,2),(4,2)]
    [⟨(0,4), r7_3, ⟨1,0,0,6,true,2⟩⟩] (by decide +kernel)

def r6_353 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(2,0),(2,2),(3,0),(4,2)]
    [] (by decide +kernel)

def r6_354 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(2,2),(3,0),(3,1),(4,2)]
    [] (by decide +kernel)

def r6_355 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,0),(1,1),(2,1),(3,0),(4,2)]
    [] (by decide +kernel)

def r6_356 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(2,2),(3,0),(4,2),(4,4)]
    [] (by decide +kernel)

def r6_357 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(1,1),(2,2),(3,0),(4,2)]
    [] (by decide +kernel)

def r6_358 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(1,1),(2,2),(2,4),(3,0),(4,2)]
    [] (by decide +kernel)

def r6_359 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,4),(3,1),(3,3),(4,0),(4,2)]
    [] (by decide +kernel)

def r6_360 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,4),(2,0),(3,3),(4,0),(4,2)]
    [] (by decide +kernel)

def r6_361 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,1),(1,2),(1,4),(2,1)]
    [] (by decide +kernel)

def r6_362 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(1,1),(1,4),(2,1),(2,2)]
    [⟨(4,0), r7_61, ⟨0,-1,8,4,true,2⟩⟩] (by decide +kernel)

def r6_363 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,2),(0,3),(1,1),(1,2),(1,4)]
    [] (by decide +kernel)

def r6_364 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(1,1),(1,3),(2,0),(3,1),(5,3)]
    [] (by decide +kernel)

def r6_365 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,0),(1,1),(2,1),(2,2),(3,0)]
    [⟨(2,4), r7_107, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,0), r7_107, ⟨0,-1,4,6,true,2⟩⟩] (by decide +kernel)

def r6_366 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,2),(0,5),(1,0),(1,1),(2,3)]
    [] (by decide +kernel)

def r6_367 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,1),(2,3),(4,1)]
    [] (by decide +kernel)

def r6_368 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(1,4),(2,0),(2,2),(3,3),(4,2)]
    [⟨(4,8), r7_6, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r6_369 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,3),(1,4),(2,1),(2,3),(3,4)]
    [] (by decide +kernel)

def r6_370 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,1),(0,3),(1,0),(2,1),(4,0),(4,3)]
    [] (by decide +kernel)

def r6_371 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,4),(2,0),(2,3),(2,4),(3,3),(3,5)]
    [] (by decide +kernel)

def r6_372 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,3),(0,4),(1,3),(1,5),(3,3)]
    [] (by decide +kernel)

def r6_373 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(0,3),(0,4),(1,3),(1,5),(2,2)]
    [] (by decide +kernel)

def r6_374 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(0,4),(1,4),(2,0),(2,3),(3,5)]
    [] (by decide +kernel)

def r6_375 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(1,1),(1,2),(2,3),(3,2),(4,0)]
    [] (by decide +kernel)

def r6_376 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,1),(2,3),(3,4)]
    [] (by decide +kernel)

def r6_377 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,5),(1,0),(1,2),(2,3),(3,2)]
    [] (by decide +kernel)

def r6_378 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(2,2),(2,3),(3,1),(3,3),(5,1)]
    [] (by decide +kernel)

def r6_379 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,5),(1,3),(2,0),(2,2),(3,2)]
    [] (by decide +kernel)

def r6_380 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,4),(1,1),(2,2),(2,3),(3,0)]
    [] (by decide +kernel)

def r6_381 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,1),(2,3),(4,3)]
    [] (by decide +kernel)

def r6_382 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,3),(0,5),(1,0),(1,2),(2,2),(2,3)]
    [] (by decide +kernel)

def r6_383 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,0),(1,2),(1,3),(2,1),(2,2),(3,4)]
    [] (by decide +kernel)

def r6_384 : Trail.Row Classified [10, 16, 23, 32, 43] :=
  Trail.accept 10 [(0,2),(0,3),(0,5),(1,0),(1,2),(2,3)]
    [] (by decide +kernel)

def r5_0 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,2),(1,0),(1,1),(2,2)]
    [⟨(-4,2), r6_361, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(-2,-2), r6_260, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,0), r6_365, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), r6_311, ⟨0,1,4,2,false,2⟩⟩,
     ⟨(-2,4), r6_100, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,6), r6_300, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), r6_352, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(-1,3), r6_233, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(0,-2), r6_329, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), r6_135, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), r6_312, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), r6_347, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r6_35, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,3), r6_170, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,5), r6_246, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-2), r6_178, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,4), r6_27, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,6), r6_128, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r6_129, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,1), r6_90, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), r6_172, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,0), r6_158, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,2), r6_28, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,6), r6_212, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,8), r6_279, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,1), r6_283, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(6,-2), r6_159, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,0), r6_249, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r6_85, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(8,2), r6_24, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r5_1 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,2),(1,0),(1,1),(2,1)]
    [⟨(-4,2), r6_132, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,-2), r6_299, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-2,0), r6_311, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,2), r6_131, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), r6_213, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-1,1), r6_302, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(-1,3), r6_241, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(0,-2), r6_97, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(0,0), r6_27, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r6_206, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r6_177, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(1,3), r6_182, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(2,-2), r6_317, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(2,4), r6_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r6_123, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(2,8), r6_124, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(3,1), r6_38, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), r6_179, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(3,5), r6_326, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(4,-2), r6_305, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,0), r6_140, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(4,4), r6_28, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,6), r6_200, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,0), r6_254, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,2), r6_87, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,6), r6_3, ⟨-1,0,6,6,false,2⟩⟩] (by decide +kernel)

def r5_2 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,2),(2,0),(2,2),(3,1),(3,2)]
    [⟨(-4,0), r6_185, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,-2), r6_289, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(0,-4), r6_288, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,-2), r6_142, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,0), r6_238, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,2), r6_60, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), r6_64, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(0,10), r6_277, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(2,0), r6_57, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r6_58, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r6_59, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), r6_334, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(3,1), r6_54, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(3,3), r6_56, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(3,7), r6_370, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(4,-4), r6_195, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(4,2), r6_50, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_55, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r6_151, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,3), r6_43, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(5,5), r6_49, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,-2), r6_259, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), r6_229, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r6_35, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), r6_372, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(7,1), r6_364, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(7,3), r6_288, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(8,-2), r6_381, ⟨-1,0,8,2,true,2⟩⟩,
     ⟨(8,0), r6_308, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,2), r6_347, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,4), r6_126, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,8), r6_175, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), r6_384, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r5_3 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,0),(1,2),(2,1),(2,2)]
    [⟨(-2,0), r6_236, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,2), r6_74, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), r6_58, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), r6_6, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,-2), r6_236, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,0), r6_143, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(0,4), r6_30, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,6), r6_218, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,3), r6_181, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,5), r6_303, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(2,-2), r6_74, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,2), r6_45, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,6), r6_128, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,8), r6_137, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r6_181, ⟨-1,-1,8,2,true,2⟩⟩,
     ⟨(3,3), r6_183, ⟨-1,-1,2,8,false,2⟩⟩,
     ⟨(3,5), r6_238, ⟨-1,-1,8,2,true,2⟩⟩,
     ⟨(4,-2), r6_58, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(4,0), r6_30, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,6), r6_225, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,1), r6_303, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(5,3), r6_238, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(6,-2), r6_6, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,0), r6_218, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r6_128, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,4), r6_225, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r6_137, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r5_4 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,2),(1,0),(1,2),(3,1)]
    [⟨(-4,2), r6_267, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-2), r6_294, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,0), r6_362, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,2), r6_129, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), r6_348, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-1,1), r6_342, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(-1,3), r6_289, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(0,-4), r6_39, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(0,-2), r6_325, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), r6_37, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r6_243, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,8), r6_65, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(1,3), r6_46, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,5), r6_32, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,2), r6_66, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,6), r6_52, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), r6_106, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), r6_73, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,1), r6_72, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,3), r6_70, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(3,5), r6_68, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-4), r6_117, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,-2), r6_240, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,2), r6_74, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_71, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r6_282, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(5,-1), r6_116, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(5,5), r6_75, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), r6_292, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,0), r6_239, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r6_60, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), r6_62, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,-2), r6_290, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,6), r6_33, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(8,8), r6_1, ⟨0,1,8,0,false,2⟩⟩] (by decide +kernel)

def r5_5 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(2,1),(2,2),(3,0),(3,1)]
    [⟨(-2,-4), r6_0, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(-2,6), r6_297, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), r6_44, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(0,-2), r6_5, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), r6_165, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), r6_345, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,5), r6_115, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(2,-2), r6_82, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r6_85, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r6_87, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r6_88, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r6_271, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), r6_79, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), r6_81, ⟨-1,-1,6,8,false,2⟩⟩,
     ⟨(3,3), r6_84, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), r6_86, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-6), r6_102, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,-2), r6_55, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r6_66, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_83, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r6_47, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,3), r6_63, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,-4), r6_41, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,4), r6_36, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,6), r6_327, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,8), r6_189, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(7,1), r6_291, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(7,3), r6_341, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(8,0), r6_349, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), r6_132, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,4), r6_361, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,6), r6_343, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), r6_268, ⟨0,-1,4,10,true,2⟩⟩] (by decide +kernel)

def r5_6 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,0),(2,1),(3,0),(3,1)]
    [⟨(-2,-4), r6_291, ⟨-1,0,6,4,true,2⟩⟩,
     ⟨(-2,0), r6_22, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,-4), r6_141, ⟨0,1,2,0,false,2⟩⟩,
     ⟨(0,-2), r6_241, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(0,0), r6_78, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(0,4), r6_253, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r6_163, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), r6_344, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,-4), r6_233, ⟨0,1,2,0,false,2⟩⟩,
     ⟨(2,-2), r6_89, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), r6_93, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r6_94, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r6_191, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), r6_80, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,3), r6_91, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), r6_92, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-6), r6_193, ⟨0,1,6,0,true,2⟩⟩,
     ⟨(4,-4), r6_325, ⟨0,1,2,0,false,2⟩⟩,
     ⟨(4,-2), r6_58, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,0), r6_67, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r6_85, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_90, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,-1), r6_34, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(5,1), r6_48, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(5,3), r6_64, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(6,-4), r6_259, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,4), r6_38, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), r6_51, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(7,1), r6_293, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), r6_309, ⟨0,1,2,0,false,2⟩⟩,
     ⟨(8,0), r6_351, ⟨0,-1,2,8,true,2⟩⟩,
     ⟨(8,2), r6_134, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(8,6), r6_84, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r5_7 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,0),(1,1),(2,0),(2,1)]
    [⟨(-2,-2), r6_231, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,0), r6_67, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(0,-2), r6_135, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(0,0), r6_113, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), r6_140, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(0,6), r6_232, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,-1), r6_221, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(1,1), r6_225, ⟨-1,-1,4,6,false,2⟩⟩,
     ⟨(1,3), r6_94, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(2,-4), r6_36, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(2,-2), r6_27, ⟨0,-1,2,4,true,2⟩⟩,
     ⟨(2,4), r6_45, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(2,6), r6_66, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(3,-1), r6_58, ⟨1,-1,2,6,true,2⟩⟩,
     ⟨(3,1), r6_203, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), r6_218, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(4,-2), r6_148, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r6_27, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,6), r6_50, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,1), r6_236, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(6,0), r6_319, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r6_127, ⟨-1,0,6,2,false,2⟩⟩,
     ⟨(6,4), r6_209, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

def r5_8 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,0),(0,1),(1,0),(2,0),(2,1)]
    [⟨(-2,-2), r6_250, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,0), r6_93, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,2), r6_77, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r6_235, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), r6_12, ⟨-1,1,6,2,false,2⟩⟩,
     ⟨(0,-4), r6_304, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(0,-2), r6_149, ⟨-1,0,4,2,true,2⟩⟩,
     ⟨(0,4), r6_136, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(0,6), r6_229, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,-1), r6_59, ⟨-1,1,6,2,false,2⟩⟩,
     ⟨(1,1), r6_207, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(1,3), r6_61, ⟨1,1,0,2,true,2⟩⟩,
     ⟨(2,-4), r6_174, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(2,-2), r6_28, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(2,2), r6_113, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(2,4), r6_30, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,6), r6_37, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(3,-1), r6_59, ⟨1,-1,2,6,true,2⟩⟩,
     ⟨(3,1), r6_207, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,3), r6_61, ⟨-1,-1,4,6,false,2⟩⟩,
     ⟨(4,-4), r6_304, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(4,-2), r6_149, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r6_136, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,6), r6_229, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(5,1), r6_12, ⟨1,-1,2,6,true,2⟩⟩,
     ⟨(6,-2), r6_250, ⟨-1,0,6,2,false,2⟩⟩,
     ⟨(6,0), r6_93, ⟨-1,0,6,2,false,2⟩⟩,
     ⟨(6,2), r6_77, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,4), r6_235, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r5_9 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,0),(1,1),(1,2),(2,1)]
    [⟨(-2,0), r6_203, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,4), r6_203, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(0,-2), r6_203, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,0), r6_45, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(0,4), r6_45, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,6), r6_203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r6_147, ⟨-1,1,6,2,false,2⟩⟩,
     ⟨(1,3), r6_147, ⟨-1,-1,2,6,false,2⟩⟩,
     ⟨(3,1), r6_147, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(3,3), r6_147, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,-2), r6_203, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,0), r6_45, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,4), r6_45, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,6), r6_203, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,0), r6_203, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), r6_203, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r5_10 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,0),(1,1),(2,0),(3,1)]
    [⟨(-2,-2), r6_315, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,0), r6_363, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(0,-4), r6_258, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(0,-2), r6_329, ⟨0,-1,2,6,true,2⟩⟩,
     ⟨(0,0), r6_67, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r6_88, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,8), r6_31, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,-1), r6_40, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,1), r6_150, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(1,3), r6_163, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(2,-4), r6_327, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(2,-2), r6_97, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,4), r6_123, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,6), r6_55, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(3,-1), r6_259, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,1), r6_261, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(3,3), r6_264, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,5), r6_266, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(4,-4), r6_248, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(4,-2), r6_100, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(4,2), r6_127, ⟨-1,0,6,2,false,2⟩⟩,
     ⟨(4,4), r6_128, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_52, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(5,-1), r6_42, ⟨1,-1,2,8,true,2⟩⟩,
     ⟨(6,-4), r6_164, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,-2), r6_306, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(6,0), r6_77, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r6_96, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,6), r6_4, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,8), r6_29, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,-2), r6_272, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), r6_351, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r5_11 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,2),(1,1),(2,0),(2,1),(2,2)]
    [⟨(-4,0), r6_107, ⟨1,0,4,4,true,2⟩⟩,
     ⟨(-2,0), r6_242, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,2), r6_38, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(0,-4), r6_190, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,0), r6_147, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), r6_149, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,8), r6_269, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r6_146, ⟨-1,-1,4,8,false,2⟩⟩,
     ⟨(2,-2), r6_177, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,0), r6_135, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r6_148, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r6_225, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,8), r6_348, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r6_126, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,3), r6_145, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,5), r6_111, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(4,8), r6_126, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(5,1), r6_19, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(5,3), r6_98, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,0), r6_305, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), r6_203, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,4), r6_97, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,6), r6_197, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(8,0), r6_314, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(8,4), r6_145, ⟨-1,0,8,4,false,2⟩⟩] (by decide +kernel)

def r5_12 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,0),(0,2),(1,1),(2,0),(2,1)]
    [⟨(-4,0), r6_19, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-4,4), r6_121, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), r6_76, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,2), r6_94, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r6_252, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), r6_98, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(0,2), r6_149, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(1,1), r6_155, ⟨-1,-1,4,6,false,2⟩⟩,
     ⟨(1,3), r6_160, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(2,-4), r6_362, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,-2), r6_218, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,0), r6_135, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(2,4), r6_158, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r6_179, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(2,8), r6_168, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(3,-1), r6_25, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,1), r6_133, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), r6_151, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,5), r6_368, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(4,-4), r6_308, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(4,4), r6_147, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r6_198, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(5,1), r6_20, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(6,-2), r6_265, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(6,0), r6_306, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), r6_182, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,6), r6_257, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,4), r6_201, ⟨0,-1,4,8,true,2⟩⟩] (by decide +kernel)

def r5_13 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,2),(1,1),(1,2),(2,0),(2,1)]
    [⟨(-4,0), r6_16, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,0), r6_53, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,2), r6_88, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(0,-4), r6_16, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,-2), r6_53, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(0,0), r6_158, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,2), r6_140, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(0,6), r6_307, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r6_156, ⟨-1,-1,4,6,false,2⟩⟩,
     ⟨(1,3), r6_134, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(1,5), r6_22, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(2,-2), r6_88, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,0), r6_140, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r6_213, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(2,8), r6_349, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r6_134, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,3), r6_152, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(3,5), r6_101, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(4,4), r6_148, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_100, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,8), r6_125, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(5,1), r6_22, ⟨-1,1,4,-4,true,2⟩⟩,
     ⟨(5,3), r6_101, ⟨1,1,4,-4,false,2⟩⟩,
     ⟨(6,0), r6_307, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r6_213, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,4), r6_100, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,6), r6_196, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r6_349, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(8,4), r6_125, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r5_14 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(2,0),(2,1),(3,0),(3,2)]
    [⟨(-2,-4), r6_263, ⟨0,1,4,2,true,2⟩⟩,
     ⟨(-2,-2), r6_369, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,8), r6_162, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,-2), r6_262, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,6), r6_161, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(1,-1), r6_114, ⟨1,1,0,2,true,2⟩⟩,
     ⟨(2,-4), r6_310, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), r6_324, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,0), r6_177, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,2), r6_178, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r6_179, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r6_251, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), r6_120, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,1), r6_175, ⟨-1,-1,6,10,false,2⟩⟩,
     ⟨(3,3), r6_176, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-6), r6_371, ⟨1,0,0,6,false,2⟩⟩,
     ⟨(4,-2), r6_170, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,4), r6_174, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_90, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(4,10), r6_14, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(5,-1), r6_119, ⟨1,-1,2,10,true,2⟩⟩,
     ⟨(5,1), r6_169, ⟨1,-1,-2,6,false,2⟩⟩,
     ⟨(6,-2), r6_248, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,2), r6_36, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), r6_296, ⟨-1,-1,10,6,true,2⟩⟩,
     ⟨(8,-2), r6_320, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,2), r6_137, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,6), r6_285, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,0), r6_384, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), r6_267, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(10,4), r6_382, ⟨0,1,4,0,false,2⟩⟩] (by decide +kernel)

def r5_15 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,3),(1,0),(1,1),(2,1)]
    [⟨(-6,4), r6_330, ⟨1,0,6,6,true,2⟩⟩,
     ⟨(-4,-2), r6_169, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(-4,2), r6_133, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,4), r6_280, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,6), r6_48, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-2,0), r6_170, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,2), r6_202, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r6_207, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,3), r6_204, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(0,-2), r6_145, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,0), r6_50, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,4), r6_206, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r6_190, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(1,3), r6_201, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(2,4), r6_203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r6_107, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), r6_198, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), r6_205, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(4,-2), r6_314, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), r6_232, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r6_200, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_183, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r6_278, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,10), r6_328, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,0), r6_261, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(6,4), r6_171, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), r6_46, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,2), r6_216, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,6), r6_43, ⟨-1,0,8,6,false,2⟩⟩] (by decide +kernel)

def r5_16 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,0),(1,1),(2,0),(3,2)]
    [⟨(-2,-2), r6_383, ⟨0,1,2,2,true,2⟩⟩,
     ⟨(-2,0), r6_315, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(-2,4), r6_110, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,8), r6_295, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(0,-2), r6_260, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(0,0), r6_231, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r6_53, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(0,6), r6_245, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(1,-1), r6_103, ⟨1,1,0,2,true,2⟩⟩,
     ⟨(1,1), r6_108, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(1,3), r6_191, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(2,-4), r6_343, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(2,-2), r6_299, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(2,4), r6_200, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,6), r6_82, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,8), r6_23, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(3,-1), r6_193, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,1), r6_199, ⟨-1,-1,4,10,false,2⟩⟩,
     ⟨(3,3), r6_208, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(3,5), r6_210, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(4,-2), r6_196, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(4,2), r6_209, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,4), r6_212, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,8), r6_17, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,10), r6_8, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(5,1), r6_211, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(6,-4), r6_144, ⟨0,1,4,0,true,2⟩⟩,
     ⟨(6,0), r6_180, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,2), r6_96, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(7,1), r6_359, ⟨-1,1,10,2,false,2⟩⟩,
     ⟨(8,-2), r6_270, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(8,0), r6_350, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,0), r6_366, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(10,2), r6_130, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r5_17 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,3),(1,0),(2,1),(2,2)]
    [⟨(-6,4), r6_11, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-4,-2), r6_296, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,2), r6_25, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-4,6), r6_34, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,0), r6_246, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,2), r6_95, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(-2,4), r6_61, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(-2,6), r6_7, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(0,-2), r6_111, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(0,0), r6_57, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(1,3), r6_217, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(1,5), r6_219, ⟨-1,1,8,6,false,2⟩⟩,
     ⟨(2,-2), r6_353, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,2), r6_200, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r6_218, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r6_138, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,10), r6_139, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,1), r6_109, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,3), r6_215, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,7), r6_360, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(4,-2), r6_318, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,0), r6_234, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,6), r6_181, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(4,10), r6_331, ⟨0,-1,10,4,true,2⟩⟩,
     ⟨(5,1), r6_104, ⟨-1,1,4,-2,true,2⟩⟩,
     ⟨(5,3), r6_194, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(6,-2), r6_380, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(6,0), r6_264, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,2), r6_301, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,4), r6_173, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,8), r6_70, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), r6_226, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,6), r6_56, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r5_18 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,1),(1,3),(2,0),(3,1)]
    [⟨(-4,4), r6_337, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-2), r6_176, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(-2,2), r6_160, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,6), r6_91, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-2,8), r6_2, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,5), r6_323, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(0,-4), r6_377, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(0,0), r6_90, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r6_59, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(0,8), r6_69, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,-1), r6_356, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(1,1), r6_214, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(1,3), r6_222, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-4), r6_256, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,-2), r6_146, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), r6_55, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(2,4), r6_223, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,-1), r6_298, ⟨1,-1,-2,4,false,2⟩⟩,
     ⟨(3,3), r6_220, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,5), r6_224, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,2), r6_202, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r6_221, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,-4), r6_379, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,-2), r6_286, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,0), r6_237, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,4), r6_95, ⟨0,-1,6,6,true,2⟩⟩,
     ⟨(6,6), r6_303, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), r6_26, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,10), r6_274, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(8,0), r6_42, ⟨-1,0,8,6,false,2⟩⟩,
     ⟨(8,8), r6_342, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,2), r6_105, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(10,6), r6_364, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r5_19 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,0),(1,1),(1,2),(2,2),(3,1)]
    [⟨(-4,2), r6_154, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,4), r6_373, ⟨0,1,4,4,false,2⟩⟩,
     ⟨(-2,2), r6_153, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,6), r6_313, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(-1,3), r6_357, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(0,2), r6_88, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(0,4), r6_177, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,8), r6_188, ⟨1,0,0,8,true,2⟩⟩,
     ⟨(1,3), r6_227, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(2,-6), r6_9, ⟨0,-1,6,6,false,2⟩⟩,
     ⟨(2,-2), r6_59, ⟨0,-1,2,6,false,2⟩⟩,
     ⟨(2,0), r6_228, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,6), r6_197, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,1), r6_226, ⟨-1,1,8,2,false,2⟩⟩,
     ⟨(3,3), r6_216, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(3,5), r6_195, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(4,-4), r6_18, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,-2), r6_71, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,0), r6_218, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(4,2), r6_209, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_300, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(4,8), r6_320, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(5,5), r6_105, ⟨-1,-1,10,4,true,2⟩⟩,
     ⟨(6,-2), r6_230, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,4), r6_235, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(6,6), r6_265, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(8,-4), r6_287, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,0), r6_99, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(8,4), r6_309, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,6), r6_376, ⟨0,-1,6,8,true,2⟩⟩] (by decide +kernel)

def r5_20 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,2),(1,0),(1,2),(3,0)]
    [⟨(-4,-2), r6_378, ⟨1,0,4,2,false,2⟩⟩,
     ⟨(-4,2), r6_382, ⟨0,1,0,4,true,2⟩⟩,
     ⟨(-2,-4), r6_119, ⟨0,-1,4,6,false,2⟩⟩,
     ⟨(-2,-2), r6_367, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,0), r6_98, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,2), r6_279, ⟨1,0,2,4,true,2⟩⟩,
     ⟨(-2,4), r6_269, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-1,1), r6_274, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(-1,3), r6_185, ⟨1,-1,4,6,true,2⟩⟩,
     ⟨(0,-2), r6_233, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(0,0), r6_229, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(0,6), r6_150, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(1,-1), r6_332, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(1,3), r6_328, ⟨-1,1,6,4,false,2⟩⟩,
     ⟨(1,5), r6_10, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(2,-6), r6_13, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(2,-4), r6_20, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(2,-2), r6_237, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), r6_232, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(2,6), r6_4, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,8), r6_227, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,3), r6_331, ⟨-1,-1,6,6,false,2⟩⟩,
     ⟨(4,-6), r6_187, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,-2), r6_12, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,2), r6_236, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r6_234, ⟨-1,0,6,4,false,2⟩⟩,
     ⟨(4,6), r6_230, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), r6_166, ⟨0,1,10,0,false,2⟩⟩,
     ⟨(5,5), r6_333, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), r6_293, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(6,2), r6_239, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,4), r6_238, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,8), r6_49, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,6), r6_32, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(10,4), r6_10, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(10,6), r6_184, ⟨-1,0,10,0,true,2⟩⟩] (by decide +kernel)

def r5_21 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,2),(1,0),(2,1),(3,0),(3,1)]
    [⟨(-4,-2), r6_186, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(-4,2), r6_15, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), r6_118, ⟨-1,0,6,2,true,2⟩⟩,
     ⟨(-2,0), r6_21, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-1,1), r6_276, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(0,2), r6_253, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,-1), r6_336, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,1), r6_338, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(2,-6), r6_374, ⟨-1,0,6,6,true,2⟩⟩,
     ⟨(2,-4), r6_367, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(2,-2), r6_244, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(2,2), r6_250, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,4), r6_252, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(2,8), r6_192, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(2,10), r6_322, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(3,3), r6_337, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(3,5), r6_339, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(4,-4), r6_294, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(4,-2), r6_6, ⟨0,-1,4,6,true,2⟩⟩,
     ⟨(4,0), r6_231, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r6_249, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_251, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,10), r6_167, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(5,-1), r6_11, ⟨-1,-1,8,6,true,2⟩⟩,
     ⟨(5,1), r6_330, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,3), r6_334, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(5,5), r6_335, ⟨-1,1,10,4,false,2⟩⟩,
     ⟨(6,-4), r6_381, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,4), r6_242, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,6), r6_247, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(7,1), r6_187, ⟨-1,1,6,-2,true,2⟩⟩,
     ⟨(8,-2), r6_376, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(8,0), r6_272, ⟨0,-1,4,8,true,2⟩⟩,
     ⟨(8,2), r6_281, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(8,8), r6_355, ⟨-1,0,8,0,true,2⟩⟩,
     ⟨(10,6), r6_275, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r5_22 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,3),(1,0),(1,1),(1,2)]
    [⟨(-6,4), r6_108, ⟨1,0,6,0,false,2⟩⟩,
     ⟨(-4,-2), r6_63, ⟨0,1,2,4,true,2⟩⟩,
     ⟨(-4,2), r6_35, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,4), r6_243, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-4,6), r6_150, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,0), r6_177, ⟨0,-1,6,2,true,2⟩⟩,
     ⟨(-2,2), r6_316, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,4), r6_225, ⟨0,1,6,2,false,2⟩⟩,
     ⟨(-1,3), r6_318, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(0,-2), r6_152, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(0,0), r6_67, ⟨0,-1,6,2,true,2⟩⟩,
     ⟨(0,4), r6_319, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r6_269, ⟨-1,-1,6,2,true,2⟩⟩,
     ⟨(1,3), r6_314, ⟨-1,1,6,6,false,2⟩⟩,
     ⟨(2,6), r6_93, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,8), r6_134, ⟨0,-1,8,2,true,2⟩⟩,
     ⟨(3,1), r6_121, ⟨1,1,6,-2,false,2⟩⟩,
     ⟨(3,3), r6_308, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(3,5), r6_286, ⟨1,1,-2,6,true,2⟩⟩,
     ⟨(4,0), r6_254, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,2), r6_203, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r6_311, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r6_182, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(4,8), r6_281, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(6,0), r6_261, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(6,4), r6_170, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), r6_47, ⟨0,-1,8,6,true,2⟩⟩,
     ⟨(8,2), r6_199, ⟨0,-1,0,8,false,2⟩⟩] (by decide +kernel)

def r5_23 : Trail.Row Classified [0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,0),(0,2),(1,1),(1,3),(2,1)]
    [⟨(-6,2), r6_103, ⟨-1,0,4,6,false,2⟩⟩,
     ⟨(-4,0), r6_40, ⟨1,0,4,6,true,2⟩⟩,
     ⟨(-4,4), r6_352, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-4,8), r6_341, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,0), r6_255, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-2,2), r6_221, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(-2,4), r6_321, ⟨1,0,2,6,true,2⟩⟩,
     ⟨(-2,6), r6_302, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,2), r6_316, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(0,6), r6_89, ⟨0,-1,0,4,false,2⟩⟩,
     ⟨(0,8), r6_101, ⟨0,1,8,0,false,2⟩⟩,
     ⟨(1,1), r6_273, ⟨-1,1,8,4,false,2⟩⟩,
     ⟨(1,3), r6_346, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(2,-4), r6_157, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,-2), r6_156, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,0), r6_85, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(2,4), r6_311, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(2,8), r6_354, ⟨0,-1,8,4,true,2⟩⟩,
     ⟨(3,-1), r6_358, ⟨-1,-1,8,4,true,2⟩⟩,
     ⟨(3,1), r6_284, ⟨1,1,4,0,false,2⟩⟩,
     ⟨(3,3), r6_340, ⟨1,1,0,4,true,2⟩⟩,
     ⟨(3,5), r6_122, ⟨1,-1,4,8,true,2⟩⟩,
     ⟨(4,0), r6_179, ⟨0,-1,6,4,true,2⟩⟩,
     ⟨(4,4), r6_218, ⟨1,0,0,6,true,2⟩⟩,
     ⟨(5,5), r6_112, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(6,-2), r6_81, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(6,2), r6_172, ⟨-1,0,6,6,false,2⟩⟩,
     ⟨(6,6), r6_264, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,8), r6_375, ⟨0,-1,0,6,false,2⟩⟩,
     ⟨(8,4), r6_208, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r4_0 : Trail.Row Classified [0, 0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,0),(0,1),(1,1),(2,0)]
    [⟨(-2,-2), r5_19, ⟨1,0,2,2,false,2⟩⟩,
     ⟨(-2,0), r5_10, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,2), r5_22, ⟨0,1,0,2,true,2⟩⟩,
     ⟨(-1,1), r5_20, ⟨1,-1,2,4,true,2⟩⟩,
     ⟨(0,-4), r5_2, ⟨0,-1,4,4,false,2⟩⟩,
     ⟨(0,4), r5_11, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(1,-1), r5_17, ⟨-1,1,4,2,false,2⟩⟩,
     ⟨(1,1), r5_15, ⟨-1,1,4,2,false,2⟩⟩,
     ⟨(1,3), r5_2, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(2,-4), r5_4, ⟨0,-1,2,4,true,2⟩⟩,
     ⟨(2,-2), r5_3, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(2,0), r5_7, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(2,4), r5_0, ⟨1,0,0,4,true,2⟩⟩,
     ⟨(2,6), r5_14, ⟨0,1,6,0,false,2⟩⟩,
     ⟨(3,3), r5_18, ⟨-1,1,6,2,false,2⟩⟩,
     ⟨(4,-4), r5_20, ⟨0,-1,2,4,true,2⟩⟩,
     ⟨(4,2), r5_8, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(4,4), r5_12, ⟨-1,0,4,0,true,2⟩⟩,
     ⟨(6,2), r5_6, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(6,4), r5_21, ⟨-1,0,6,0,true,2⟩⟩] (by decide +kernel)

def r4_1 : Trail.Row Classified [0, 0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,0),(1,0),(1,1),(2,0)]
    [⟨(-2,2), r5_22, ⟨0,-1,2,4,true,2⟩⟩,
     ⟨(0,-4), r5_15, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(0,-2), r5_1, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(0,2), r5_7, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(0,4), r5_11, ⟨0,-1,4,4,true,2⟩⟩,
     ⟨(1,-1), r5_12, ⟨-1,1,4,0,false,2⟩⟩,
     ⟨(1,1), r5_11, ⟨-1,1,4,0,true,2⟩⟩,
     ⟨(2,-2), r5_9, ⟨0,-1,2,4,false,2⟩⟩,
     ⟨(3,-1), r5_12, ⟨1,-1,0,4,true,2⟩⟩,
     ⟨(3,1), r5_11, ⟨1,-1,0,4,false,2⟩⟩,
     ⟨(4,-4), r5_15, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(4,-2), r5_1, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(4,2), r5_7, ⟨1,0,0,2,true,2⟩⟩,
     ⟨(4,4), r5_11, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(6,2), r5_22, ⟨0,1,2,0,false,2⟩⟩] (by decide +kernel)

def r4_2 : Trail.Row Classified [0, 0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,0),(0,1),(1,0),(1,1)]
    [⟨(-2,0), r5_7, ⟨1,0,2,2,true,2⟩⟩,
     ⟨(-2,2), r5_7, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), r5_3, ⟨-1,-1,2,4,false,2⟩⟩,
     ⟨(0,-2), r5_7, ⟨0,-1,2,2,false,2⟩⟩,
     ⟨(0,4), r5_7, ⟨0,-1,4,2,true,2⟩⟩,
     ⟨(1,-1), r5_3, ⟨-1,1,4,2,false,2⟩⟩,
     ⟨(1,1), r5_9, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(1,3), r5_3, ⟨1,-1,0,2,false,2⟩⟩,
     ⟨(2,-2), r5_7, ⟨0,1,2,0,true,2⟩⟩,
     ⟨(2,4), r5_7, ⟨0,1,4,0,false,2⟩⟩,
     ⟨(3,1), r5_3, ⟨1,1,2,0,false,2⟩⟩,
     ⟨(4,0), r5_7, ⟨-1,0,4,2,false,2⟩⟩,
     ⟨(4,2), r5_7, ⟨-1,0,4,0,true,2⟩⟩] (by decide +kernel)

def r4_3 : Trail.Row Classified [0, 0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(0,2),(1,0),(1,1)]
    [⟨(-4,2), r5_5, ⟨1,0,4,0,false,2⟩⟩,
     ⟨(-2,-2), r5_16, ⟨0,-1,4,2,true,2⟩⟩,
     ⟨(-2,0), r5_0, ⟨-1,0,2,4,false,2⟩⟩,
     ⟨(-2,2), r5_1, ⟨-1,0,2,4,false,2⟩⟩,
     ⟨(-2,4), r5_13, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(-1,1), r5_23, ⟨-1,1,4,4,false,2⟩⟩,
     ⟨(-1,3), r5_6, ⟨-1,-1,2,4,false,2⟩⟩,
     ⟨(0,-2), r5_10, ⟨0,-1,4,2,true,2⟩⟩,
     ⟨(0,0), r5_7, ⟨0,-1,4,2,true,2⟩⟩,
     ⟨(1,1), r5_22, ⟨-1,-1,4,2,true,2⟩⟩,
     ⟨(1,3), r5_22, ⟨1,1,-2,4,true,2⟩⟩,
     ⟨(2,4), r5_7, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(2,6), r5_10, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(3,1), r5_6, ⟨1,1,4,-2,false,2⟩⟩,
     ⟨(3,3), r5_23, ⟨1,-1,-2,2,false,2⟩⟩,
     ⟨(4,0), r5_13, ⟨-1,0,4,4,false,2⟩⟩,
     ⟨(4,2), r5_1, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,4), r5_0, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,6), r5_16, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(6,2), r5_5, ⟨-1,0,6,4,false,2⟩⟩] (by decide +kernel)

example : Trail.test (goal := Classified) (cuts := [0, 0, 10, 16, 23, 32, 43])
    0 [(0,1),(1,0),(1,1)] [⟨(0,-2), r4_0, ⟨0,1,2,0,false,2⟩⟩,⟨(0,0), r4_2, ⟨1,0,0,0,false,2⟩⟩,⟨(0,4), r4_3, ⟨1,0,0,0,false,2⟩⟩,⟨(1,1), r4_1, ⟨1,1,2,-2,false,2⟩⟩,⟨(1,3), r4_0, ⟨1,1,2,-2,false,2⟩⟩,⟨(2,4), r4_1, ⟨0,-1,0,2,false,2⟩⟩,⟨(3,1), r4_0, ⟨-1,1,2,-2,true,2⟩⟩,⟨(4,0), r4_3, ⟨0,1,0,0,true,2⟩⟩,⟨(4,2), r4_1, ⟨-1,0,4,2,false,2⟩⟩] = false := by decide +kernel

def r3_0 : Trail.Row Classified [0, 0, 0, 10, 16, 23, 32, 43] :=
  Trail.accept 0 [(0,1),(1,0),(1,1)]
    [⟨(-2,0), r4_0, ⟨-1,0,2,0,true,2⟩⟩,
     ⟨(0,-2), r4_0, ⟨0,1,2,0,false,2⟩⟩,
     ⟨(0,0), r4_2, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(0,4), r4_3, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(1,1), r4_1, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(1,3), r4_0, ⟨1,1,2,-2,false,2⟩⟩,
     ⟨(2,4), r4_1, ⟨0,-1,0,2,false,2⟩⟩,
     ⟨(3,1), r4_0, ⟨-1,1,2,-2,true,2⟩⟩,
     ⟨(4,0), r4_3, ⟨0,1,0,0,true,2⟩⟩,
     ⟨(4,2), r4_1, ⟨-1,0,4,2,false,2⟩⟩] (by decide +kernel)

theorem initial {P : Finset Point} (tri : IsRightIsosceles P) :
    Trail.Valid Classified [0, 0, 0, 10, 16, 23, 32, 43] P :=
  Trail.start r3_0 ⟨-1,1,2,0,false,2⟩ (by decide +kernel) tri

#print axioms initial
end Triangles16.Cert.Eleven
