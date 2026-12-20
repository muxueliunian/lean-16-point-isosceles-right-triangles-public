import Triangles16.Trail

-- 由 src/trail_proof.py 生成，行号从零开始。
namespace Triangles16.Cert.Trail.Extra
open Finset Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def r9_0 : Row (fun _ => False) [23] :=
  accept 23 [(0,1),(1,4),(2,0),(2,2),(3,0),(3,2),(3,5),(4,3),(5,1)]
    [] (by decide +kernel)

def r9_1 : Row (fun _ => False) [23] :=
  accept 23 [(0,1),(1,3),(1,4),(2,0),(2,2),(3,0),(3,5),(4,3),(5,1)]
    [] (by decide +kernel)

def r9_2 : Row (fun _ => False) [23] :=
  accept 23 [(0,1),(1,2),(1,3),(2,0),(2,5),(3,2),(4,1),(4,4),(5,1)]
    [] (by decide +kernel)

def r9_3 : Row (fun _ => False) [23] :=
  accept 23 [(0,2),(0,3),(1,0),(1,5),(2,2),(2,3),(3,1),(3,4),(4,1)]
    [] (by decide +kernel)

def r9_4 : Row (fun _ => False) [23] :=
  accept 23 [(0,2),(1,4),(2,1),(2,3),(3,1),(3,3),(4,0),(4,5),(5,2)]
    [] (by decide +kernel)

def r9_5 : Row (fun _ => False) [23] :=
  accept 23 [(0,3),(1,0),(2,2),(2,7),(3,4),(3,6),(4,1),(5,2),(6,5)]
    [] (by decide +kernel)

def r9_6 : Row (fun _ => False) [23] :=
  accept 23 [(0,5),(1,2),(2,4),(3,6),(4,3),(5,0),(5,3),(6,6),(7,4)]
    [] (by decide +kernel)

def r9_7 : Row (fun _ => False) [23] :=
  accept 23 [(0,5),(1,2),(2,4),(3,6),(4,3),(4,5),(5,0),(5,3),(7,4)]
    [] (by decide +kernel)

def r9_8 : Row (fun _ => False) [23] :=
  accept 23 [(0,3),(1,0),(1,4),(2,2),(2,7),(3,4),(4,1),(4,3),(6,5)]
    [] (by decide +kernel)

def r9_9 : Row (fun _ => False) [23] :=
  accept 23 [(0,2),(2,6),(3,3),(4,0),(4,2),(5,2),(5,5),(6,4),(7,1)]
    [] (by decide +kernel)

def r9_10 : Row (fun _ => False) [23] :=
  accept 23 [(0,1),(1,2),(2,0),(2,5),(3,2),(3,3),(4,1),(5,4),(6,2)]
    [] (by decide +kernel)

def r9_11 : Row (fun _ => False) [23] :=
  accept 23 [(0,2),(1,0),(1,5),(2,3),(3,1),(3,3),(4,0),(4,4),(5,2)]
    [] (by decide +kernel)

def r9_12 : Row (fun _ => False) [23] :=
  accept 23 [(0,2),(1,5),(2,1),(2,3),(3,1),(3,3),(4,0),(4,4),(5,2)]
    [] (by decide +kernel)

def r9_13 : Row (fun _ => False) [23] :=
  accept 23 [(0,4),(1,7),(2,0),(2,4),(2,5),(3,3),(4,6),(4,8),(6,2)]
    [] (by decide +kernel)

example : test (goal := (fun _ => False)) (cuts := [23])
    17 [(0,2),(0,3),(1,0),(1,5),(2,2),(3,1),(3,4),(4,1)] [⟨(3,7), r9_5, ⟨-1,1,14,8,false,2⟩⟩,⟨(4,6), r9_3, ⟨1,0,0,0,false,2⟩⟩,⟨(10,6), r9_1, ⟨0,1,0,0,true,2⟩⟩] = false := by decide +kernel

def r8_0 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,2),(0,3),(1,0),(1,5),(2,2),(3,1),(3,4),(4,1)]
    [⟨(-2,2), r9_2, ⟨1,0,2,0,false,2⟩⟩,
     ⟨(3,7), r9_5, ⟨-1,1,14,8,false,2⟩⟩,
     ⟨(4,6), r9_3, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(10,6), r9_1, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r8_1 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,1),(1,3),(2,0),(2,2),(3,0),(3,2),(4,4),(5,1)]
    [⟨(2,-2), r9_12, ⟨-1,0,10,2,true,2⟩⟩,
     ⟨(3,3), r9_9, ⟨-1,1,16,4,false,2⟩⟩,
     ⟨(4,10), r9_0, ⟨-1,0,10,0,true,2⟩⟩,
     ⟨(8,-2), r9_4, ⟨1,0,0,2,false,2⟩⟩,
     ⟨(8,6), r9_3, ⟨0,-1,0,10,false,2⟩⟩] (by decide +kernel)

def r8_2 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,2),(3,3),(4,4)]
    [⟨(-2,2), r9_12, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(10,2), r9_12, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r8_3 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,3),(4,1),(4,4)]
    [⟨(-2,2), r9_11, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(10,8), r9_2, ⟨1,0,0,10,true,2⟩⟩] (by decide +kernel)

def r8_4 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,1),(0,4),(1,2),(1,3),(2,0),(2,5),(3,2),(3,3)]
    [⟨(-2,2), r9_3, ⟨-1,0,6,0,true,2⟩⟩,
     ⟨(-2,8), r9_3, ⟨-1,0,6,10,false,2⟩⟩] (by decide +kernel)

def r8_5 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,2),(3,3),(4,1)]
    [⟨(-2,2), r9_4, ⟨0,-1,10,8,true,2⟩⟩,
     ⟨(10,8), r9_4, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r8_6 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,6),(2,0),(2,2),(3,5),(4,3),(4,4),(5,1),(6,4)]
    [⟨(8,16), r9_13, ⟨-1,0,12,16,false,2⟩⟩] (by decide +kernel)

def r8_7 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,0),(1,3),(2,4),(2,6),(3,1),(3,4),(4,2),(5,5)]
    [⟨(-4,8), r9_9, ⟨1,0,4,12,true,2⟩⟩] (by decide +kernel)

def r8_8 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,3),(1,0),(2,3),(3,6),(4,1),(4,4),(5,2),(6,5)]
    [⟨(-2,8), r9_5, ⟨0,-1,12,12,true,2⟩⟩] (by decide +kernel)

def r8_9 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,4),(1,6),(2,0),(2,3),(3,3),(4,6),(5,4),(6,2)]
    [⟨(14,10), r9_6, ⟨-1,0,14,0,true,2⟩⟩] (by decide +kernel)

def r8_10 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,4),(2,0),(2,3),(3,3),(3,5),(4,6),(5,4),(6,2)]
    [⟨(14,10), r9_7, ⟨-1,0,14,0,true,2⟩⟩] (by decide +kernel)

def r8_11 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,4),(2,0),(3,3),(3,5),(4,2),(4,6),(5,4),(6,2)]
    [⟨(14,10), r9_8, ⟨0,-1,12,14,true,2⟩⟩] (by decide +kernel)

def r8_12 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,2),(1,5),(2,3),(3,1),(3,3),(4,0),(4,4),(5,2)]
    [⟨(2,0), r9_11, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(4,2), r9_12, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(6,12), r9_10, ⟨0,-1,0,10,false,2⟩⟩,
     ⟨(7,5), r9_13, ⟨-1,1,16,8,false,2⟩⟩] (by decide +kernel)

def r8_13 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,3),(1,0),(2,2),(3,4),(4,1),(5,1),(6,4),(7,2)]
    [⟨(10,-4), r9_6, ⟨1,0,0,4,false,2⟩⟩] (by decide +kernel)

def r8_14 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,4),(0,6),(1,3),(2,0),(2,5),(3,3),(3,7),(4,4)]
    [⟨(-4,4), r9_8, ⟨-1,0,8,14,false,2⟩⟩] (by decide +kernel)

def r8_15 : Row (fun _ => False) [17, 23] :=
  accept 17 [(0,2),(2,3),(3,1),(3,3),(4,0),(5,2),(6,4),(7,1)]
    [⟨(4,12), r9_7, ⟨-1,0,14,12,false,2⟩⟩] (by decide +kernel)

def r7_0 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,2),(0,3),(1,0),(1,5),(3,1),(3,4),(4,1)]
    [⟨(4,4), r8_0, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_1 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,2),(0,3),(1,0),(1,5),(2,3),(3,4),(4,1)]
    [⟨(4,4), r8_1, ⟨0,1,10,0,false,2⟩⟩] (by decide +kernel)

example : test (goal := (fun _ => False)) (cuts := [17, 23])
    12 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,3),(4,4)] [⟨(3,7), r8_6, ⟨-1,-1,4,16,false,2⟩⟩,⟨(6,4), r8_2, ⟨1,0,0,0,false,2⟩⟩,⟨(8,2), r8_3, ⟨1,0,0,0,false,2⟩⟩] = false := by decide +kernel

def r7_2 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,3),(4,4)]
    [⟨(-2,2), r8_12, ⟨0,-1,0,8,false,2⟩⟩,
     ⟨(3,7), r8_6, ⟨-1,-1,4,16,false,2⟩⟩,
     ⟨(6,4), r8_2, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(8,2), r8_3, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_3 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,4),(1,2),(1,3),(2,0),(2,5),(3,2),(3,3)]
    [⟨(-2,2), r8_1, ⟨0,-1,10,6,true,2⟩⟩,
     ⟨(0,2), r8_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,7), r8_7, ⟨1,-1,-4,4,false,2⟩⟩,
     ⟨(8,2), r8_5, ⟨-1,0,8,10,false,2⟩⟩,
     ⟨(8,8), r8_2, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def r7_4 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,1),(0,4),(1,3),(2,0),(2,5),(3,2),(3,3)]
    [⟨(-2,8), r8_0, ⟨-1,0,6,10,false,2⟩⟩,
     ⟨(2,4), r8_4, ⟨1,0,0,0,false,2⟩⟩,
     ⟨(3,3), r8_8, ⟨1,-1,8,14,true,2⟩⟩,
     ⟨(8,8), r8_3, ⟨-1,0,8,0,true,2⟩⟩] (by decide +kernel)

def r7_5 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,2),(1,4),(2,1),(3,1),(4,4),(5,2),(6,0)]
    [⟨(4,-4), r8_9, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(14,6), r8_13, ⟨-1,0,14,0,true,2⟩⟩] (by decide +kernel)

def r7_6 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,2),(3,1),(3,3),(4,0),(4,4),(5,2),(6,0)]
    [⟨(4,-4), r8_11, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(14,6), r8_14, ⟨0,1,0,0,true,2⟩⟩] (by decide +kernel)

def r7_7 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,2),(2,1),(3,1),(3,3),(4,4),(5,2),(6,0)]
    [⟨(4,-4), r8_10, ⟨1,0,0,4,false,2⟩⟩,
     ⟨(14,6), r8_15, ⟨1,0,0,8,true,2⟩⟩] (by decide +kernel)

def r7_8 : Row (fun _ => False) [12, 17, 23] :=
  accept 12 [(0,2),(1,5),(3,1),(3,3),(4,0),(4,4),(5,2)]
    [⟨(4,6), r8_12, ⟨1,0,0,0,false,2⟩⟩] (by decide +kernel)

def extra : List (Row (fun _ => False) [12,17,23]) := [r7_0,r7_1,r7_2,r7_3,r7_4,r7_5,r7_6,r7_7,r7_8]

theorem size : extra.length = 9 := by decide +kernel

theorem blocked {L : List ZPoint} (m : L ∈ extra.map Row.pts)
    (P : Finset Point) (e : SimMap) (eq : P.map e.emb = plane L) :
    Valid (fun _ => False) [12,17,23] P := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
  exact r.proof P e eq

#print axioms size
#print axioms blocked
end Triangles16.Cert.Trail.Extra
