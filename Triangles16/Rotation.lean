import Triangles16.Statement
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从题目的点积定义导出直角旋转与两种补点的中点关系。 -/
namespace Triangles16

noncomputable section

def quarter (a b : Point) : Point :=
  (a.1 - (b.2 - a.2), a.2 + (b.1 - a.1))

def Apex (a b c : Point) : Prop :=
  0 < squaredDist a b ∧
  squaredDist a b = squaredDist a c ∧
  (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) = 0

private theorem axes (x y u v : ℝ)
    (h : x^2 + y^2 = u^2 + v^2) (hd : x*u + y*v = 0) :
    (x = v ∧ y = -u) ∨ (x = -v ∧ y = u) := by
  have factor :
      ((x-v)^2+(y+u)^2) * ((x+v)^2+(y-u)^2) =
        (x^2+y^2-(u^2+v^2))^2 + 4*(x*u+y*v)^2 := by ring
  rw [h, hd, sub_self] at factor
  norm_num at factor
  rcases factor with l | r
  · left
    have hx : (x-v)^2 = 0 := by linarith [sq_nonneg (y+u), sq_nonneg (x-v)]
    have hy : (y+u)^2 = 0 := by linarith [sq_nonneg (y+u), sq_nonneg (x-v)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx), eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hy)⟩
  · right
    have hx : (x+v)^2 = 0 := by linarith [sq_nonneg (y-u), sq_nonneg (x+v)]
    have hy : (y-u)^2 = 0 := by linarith [sq_nonneg (y-u), sq_nonneg (x+v)]
    exact ⟨eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hx), sub_eq_zero.mp (sq_eq_zero_iff.mp hy)⟩

theorem apex_quarter {a b c : Point} (h : Apex a b c) :
    quarter a b = c ∨ quarter a c = b := by
  have len := h.2.1
  unfold squaredDist at len
  have e : (b.1-a.1)^2 + (b.2-a.2)^2 = (c.1-a.1)^2 + (c.2-a.2)^2 := by
    rw [sub_sq_comm b.1, sub_sq_comm b.2, sub_sq_comm c.1, sub_sq_comm c.2]
    exact len
  rcases axes _ _ _ _ e h.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    apply Prod.ext <;> simp only [quarter] <;> linarith
  · right
    apply Prod.ext <;> simp only [quarter] <;> linarith

private theorem quarter_center {a d b c : Point} (h : quarter a b = c)
    (g : quarter d b = c) : a = d := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have g1 := congrArg Prod.fst g
  have g2 := congrArg Prod.snd g
  simp only [quarter] at h1 h2 g1 g2
  apply Prod.ext <;> linarith

private theorem opposite {a d b c : Point} (h : quarter a b = c)
    (g : quarter d c = b) : a + d = b + c := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have g1 := congrArg Prod.fst g
  have g2 := congrArg Prod.snd g
  simp only [quarter] at h1 h2 g1 g2
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> linarith

theorem two_apices {a d b c : Point} (ne : a ≠ d) (h : Apex a b c) (g : Apex d b c) :
    a + d = b + c := by
  rcases apex_quarter h with h | h <;> rcases apex_quarter g with g | g
  · exact (ne (quarter_center h g)).elim
  · exact opposite h g
  · exact (opposite h g).trans (add_comm c b)
  · exact (ne (quarter_center h g)).elim

end
end Triangles16
