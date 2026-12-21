import Parity16
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Additional sentence checks. These stand outside the main theorem.
The proof of the required inequalities already suffices for the maximum. -/
namespace VerifyParityDetails
open Triangles16 Triangles16.Hand Triangles16.Hand.Grid Triangles16.Parity Finset
open scoped Classical

/-- Section 3. Every subgroup containing the differences and their turns
contains every point of the lattice. The converse inclusions are explicit. -/
theorem generated {E : Cloud} {w : Point} (hv : 6 ≤ E.card)
    (hw : w ≠ 0) (short : D E w ≤ 6) :
    (∀ x ∈ E, ∀ y ∈ E, InLattice w (x-y) ∧ InLattice w (turn (x-y))) ∧
    ∀ G : AddSubgroup Point,
      (∀ x ∈ E, ∀ y ∈ E, x-y ∈ G ∧ turn (x-y) ∈ G) →
      ∀ p, InLattice w p → p ∈ G := by
  constructor
  · intro x hx y hy
    have h := same_coset hv hw short hx hy
    refine ⟨h,?_⟩
    obtain ⟨m,n,a,b⟩ := h
    exact ⟨-n,m,by simp [turn,b]; ring,by simp [turn,a]; ring⟩
  intro G g p hp
  obtain ⟨x,hx,hy⟩ := unit_step hv hw short
  have t := g (x+w) hy x hx
  rw [add_sub_cancel_left] at t
  obtain ⟨m,n,a,b⟩ := hp
  have e : p = m • w + n • turn w := by
    apply Prod.ext <;> simp [turn,zsmul_eq_mul,a,b]
    ring
  rw [e]
  exact G.add_mem (G.zsmul_mem t.1 m) (G.zsmul_mem t.2 n)

/-- In a square lattice the only nonzero vectors no longer than the
generating step are its four quarter-turn images. -/
theorem shortest {w z : Point} (hw : w ≠ 0) (hz : z ≠ 0)
    (h : InLattice w z) (small : proj z z ≤ proj w w) : UnitDir w z := by
  obtain ⟨m,n,a,b⟩ := h
  have t : proj z z = ((m^2+n^2 : ℤ) : ℝ) * proj w w := by simp [proj,a,b]; ring
  have low : 1 ≤ m^2+n^2 := by
    by_cases p : m = 0
    · have ne : n ≠ 0 := by
        intro q
        exact hz (Prod.ext (by simp [a,p,q]) (by simp [b,p,q]))
      have x := sq_pos_of_ne_zero ne
      have y := sq_nonneg m
      omega
    have x := sq_pos_of_ne_zero p
    have y := sq_nonneg n
    omega
  have hi : ((m^2+n^2 : ℤ) : ℝ) ≤ 1 :=
    le_of_mul_le_mul_right (by rw [one_mul,← t]; exact small) (positive hw)
  have c : m^2+n^2 ≤ 1 := by exact_mod_cast hi
  have cases : (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨
      (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) := by
    have mlo : -1 ≤ m := by nlinarith [sq_nonneg n]
    have mhi : m ≤ 1 := by nlinarith [sq_nonneg n]
    have nlo : -1 ≤ n := by nlinarith [sq_nonneg m]
    have nhi : n ≤ 1 := by nlinarith [sq_nonneg m]
    have mm : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    have nn : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases mm with rfl|rfl|rfl <;> rcases nn with rfl|rfl|rfl <;> norm_num at *
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (Prod.ext (by simpa using a) (by simpa using b))
  · exact .inr (.inl (Prod.ext (by simpa using a) (by simpa using b)))
  · exact .inr (.inr (.inl (Prod.ext (by simpa [turn] using a) (by simpa [turn] using b))))
  exact .inr (.inr (.inr (Prod.ext (by simpa [turn] using a) (by simpa [turn] using b))))

/-- At odd size a single centre cannot realize every directed hit. -/
theorem odd_bound {S U V : Cloud} (h : Split S U V) (n : S.card % 2 = 1) :
    X U V 1 ≤ S.card - 1 := by
  have k := (le_min_iff.mp (eq3 h 1)).2
  have t := le_min_iff.mp k
  have size := h.size
  have le := h.le
  omega

/-- Section 8. Verify the description of N as a box with corners removed. -/
theorem box :
    N12 = (({(-1:ℤ),0,1,2} : Finset ℤ) ×ˢ ({(-1:ℤ),0,1,2} : Finset ℤ)) \
      {(-1,-1),(-1,2),(2,-1),(2,2)} := by decide +kernel

open Triangles16.Parity.Overlap

private theorem edge_only (h : Z) (d : Z → ℤ) (t : ℤ)
    (extent : ∀ p ∈ N12, -1 ≤ d p ∧ d p ≤ 2)
    (sizes : lengths d = [2,4,4,2])
    (move : ∀ p, d (moved h p) = d (moved (0,0) p) + t)
    (large : 3 ≤ t ∨ t ≤ -3) : overlap N12 h ≤ 2 := by
  let r : ℤ := if 3 ≤ t then -1 else 2
  have bound : (line d r).card = 2 := by
    dsimp only [r]
    split
    · exact congrArg (fun l : List ℕ => l.headD 0) sizes
    exact congrArg (fun l : List ℕ => l.getD 3 0) sizes
  rw [← bound]
  refine card_le_card_of_injOn (moved (0,0)) ?_ (moved_inj _).injOn
  intro x m
  obtain ⟨start,finish⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨rot_mem start,?_⟩
  have := extent _ (rot_mem start)
  have := extent _ finish
  have := move x
  dsimp only [r]
  split <;> omega

theorem farther (h : Z) (far : 3 ≤ h.1 ∨ h.1 ≤ -3 ∨ 3 ≤ h.2 ∨ h.2 ≤ -3) :
    overlap N12 h ≤ 2 := by
  have x := edge_only h Prod.fst h.1 (by decide +kernel) columns
    (by intro p; simp only [moved,add_zero])
  have y := edge_only h Prod.snd h.2 (by decide +kernel) rows
    (by intro p; simp only [moved,add_zero])
  rcases far with a|a|a|a
  · exact x (.inl a)
  · exact x (.inr a)
  · exact y (.inl a)
  · exact y (.inr a)

end VerifyParityDetails
#print axioms VerifyParityDetails.generated
#print axioms VerifyParityDetails.shortest
#print axioms VerifyParityDetails.odd_bound
#print axioms VerifyParityDetails.box
#print axioms VerifyParityDetails.farther
