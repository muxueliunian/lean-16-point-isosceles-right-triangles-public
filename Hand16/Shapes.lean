import Hand16.Witness

/-! Explicit shapes of §§4 and 8. Coordinates are those displayed in the draft. -/
namespace Triangles16.Hand

def tri : Shape := {(0,0),(1,0),(0,1)}
def Q : Shape := {(1,0),(-1,0),(0,1),(0,-1)}
def corners : Shape := {(1,1),(1,-1),(-1,1),(-1,-1)}
def tee : Shape := {(0,0),(1,0),(-1,0),(0,1)}
def zig : Shape := {(1,0),(-1,0),(0,1),(2,1)}
def cross5 : Shape := insert (0,0) Q
def P5 : Shape := insert (2,1) Q
def Q6 : Shape := Q ∪ {(0,0),(1,1)}
def P6 : Shape := {(0,0),(2,0),(0,2),(1,1),(1,-1),(-1,1)}
def P7 : Shape := insert (1,-1) Q6
def L7 : Shape := insert (-1,-1) Q6
def B8 : Shape := insert (2,0) P7
def D8 : Shape := insert (-1,1) P7
def N9 : Shape := Q ∪ corners ∪ {(0,0)}
def M12 : Shape := P5 ∪ corners ∪ {(0,0),(2,0),(0,2)}
def N12 : Shape := P6 ∪ Q ∪ {(2,1),(1,2)}

end Triangles16.Hand
