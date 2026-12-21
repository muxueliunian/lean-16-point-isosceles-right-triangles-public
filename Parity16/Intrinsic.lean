import Hand16.Split
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-! Section 2. The primitive parity partition is determined by the
integer distance table after division by its common divisor. -/
namespace Triangles16.Parity.Intrinsic
open Finset Triangles16.Hand
open scoped Classical
noncomputable section

def digit (p : Z) : ℤ := (p.1 + p.2) % 2

def Primitive (P : Shape) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, digit x ≠ digit y

/-- Squared distance. The diagonal contributes only zeros to the gcd. -/
def d2 (p q : Z) : ℕ := ((p.1-q.1)^2 + (p.2-q.2)^2).toNat

def divisor (P : Shape) := (P ×ˢ P).gcd (fun t => d2 t.1 t.2)

def entry (P : Shape) (x y : Z) := d2 x y / divisor P

variable {P Q : Shape} {x y u v : Z} {e : SimMap}

theorem d2_cast (p q : Z) :
    (d2 p q : ℝ) = squaredDist (emb p) (emb q) := by
  have nn : 0 ≤ (p.1-q.1)^2 + (p.2-q.2)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold d2
  rw [← Int.cast_natCast, Int.toNat_of_nonneg nn]
  simp [squaredDist,emb_apply]

private theorem square_parity (n : ℤ) : n^2 % 2 = n % 2 := by
  rw [sq,Int.mul_emod]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h|h <;> simp [h]

theorem d2_parity (p q : Z) : d2 p q % 2 = 1 ↔ digit p ≠ digit q := by
  have a := square_parity (p.1-q.1)
  have b := square_parity (p.2-q.2)
  have nn : 0 ≤ (p.1-q.1)^2 + (p.2-q.2)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold d2 digit
  omega

theorem divisor_dvd (hx : x ∈ P) (hy : y ∈ P) : divisor P ∣ d2 x y :=
  gcd_dvd (f := fun t : Z × Z => d2 t.1 t.2) (mk_mem_product hx hy)

theorem entry_mul (hx : x ∈ P) (hy : y ∈ P) :
    entry P x y * divisor P = d2 x y :=
  Nat.div_mul_cancel (divisor_dvd hx hy)

theorem divisor_odd (h : Primitive P) : divisor P % 2 = 1 := by
  obtain ⟨x,hx,y,hy,ne⟩ := h
  have odd := (d2_parity x y).mpr ne
  rw [← entry_mul hx hy,Nat.mul_mod] at odd
  by_contra bad
  rw [show divisor P % 2 = 0 by omega,mul_zero] at odd
  contradiction

theorem entry_parity (h : Primitive P) (hx : x ∈ P) (hy : y ∈ P) :
    entry P x y % 2 = d2 x y % 2 := by
  calc
    _ = entry P x y * divisor P % 2 := by rw [Nat.mul_mod,divisor_odd h,mul_one,Nat.mod_mod]
    _ = _ := by rw [entry_mul hx hy]

private theorem scaled (a : ℕ) (P : Shape) :
    (P ×ˢ P).gcd (fun t => a * d2 t.1 t.2) = a * divisor P := by
  simpa [divisor] using (Finset.gcd_mul_left (s := P ×ˢ P)
    (f := fun t => d2 t.1 t.2) (a := a))

private theorem pair_image (h : (plane P).map e.emb = plane Q) (hx : x ∈ P) :
    ∃ u ∈ Q, e.emb (emb x) = emb u := by
  have a := mem_map_of_mem e.emb (emb_mem.mpr hx)
  rw [h] at a
  obtain ⟨u,hu,g⟩ := mem_map.mp a
  exact ⟨u,hu,g.symm⟩

private theorem pair_preimage (h : (plane P).map e.emb = plane Q) (hu : u ∈ Q) :
    ∃ x ∈ P, e.emb (emb x) = emb u := by
  have a := emb_mem.mpr hu
  rw [← h] at a
  obtain ⟨p,hp,g⟩ := mem_map.mp a
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  exact ⟨x,hx,g⟩

private theorem distance (ex : e.emb (emb x) = emb u) (ey : e.emb (emb y) = emb v) :
    (d2 u v : ℝ) = e.scale * d2 x y := by
  rw [d2_cast,d2_cast,← ex,← ey,e.dist]

/-- Cross-multiply first, so the scale of a similarity need not be
converted from a real number to a rational number. -/
theorem divisor_relation (h : (plane P).map e.emb = plane Q)
    (ex : e.emb (emb x) = emb u) (ey : e.emb (emb y) = emb v) :
    d2 u v * divisor P = d2 x y * divisor Q := by
  have rel (a b c d : Z) (ea : e.emb (emb a) = emb c) (eb : e.emb (emb b) = emb d) :
      d2 u v * d2 a b = d2 x y * d2 c d := by
    have r : (d2 u v : ℝ) * d2 a b = (d2 x y : ℝ) * d2 c d := by
      rw [distance ex ey,distance ea eb]
      ring
    exact_mod_cast r
  apply Nat.dvd_antisymm
  · rw [← scaled (d2 x y)]
    apply Finset.dvd_gcd
    rintro ⟨c,d⟩ m
    obtain ⟨hc,hd⟩ := mem_product.mp m
    obtain ⟨a,ha,ea⟩ := pair_preimage h hc
    obtain ⟨b,hb,eb⟩ := pair_preimage h hd
    change _ ∣ d2 x y * d2 c d
    rw [← rel a b c d ea eb]
    exact Nat.mul_dvd_mul_left _ (divisor_dvd ha hb)
  · rw [← scaled (d2 u v)]
    apply Finset.dvd_gcd
    rintro ⟨a,b⟩ m
    obtain ⟨ha,hb⟩ := mem_product.mp m
    obtain ⟨c,hc,ea⟩ := pair_image h ha
    obtain ⟨d,hd,eb⟩ := pair_image h hb
    change _ ∣ d2 u v * d2 a b
    rw [rel a b c d ea eb]
    exact Nat.mul_dvd_mul_left _ (divisor_dvd hc hd)

/-- Similar primitive sets have identical normalized distance tables
when indexed by corresponding points. -/
theorem normalized (p : Primitive P) (q : Primitive Q) (h : (plane P).map e.emb = plane Q)
    (hx : x ∈ P) (hy : y ∈ P)
    (ex : e.emb (emb x) = emb u) (ey : e.emb (emb y) = emb v) :
    entry P x y = entry Q u v := by
  have hu : u ∈ Q := emb_mem.mp (by rw [← h,← ex]; exact mem_map_of_mem _ (emb_mem.mpr hx))
  have hv : v ∈ Q := emb_mem.mp (by rw [← h,← ey]; exact mem_map_of_mem _ (emb_mem.mpr hy))
  have pg : 0 < divisor P := by have := divisor_odd p; omega
  have qg : 0 < divisor Q := by have := divisor_odd q; omega
  apply Nat.mul_right_cancel (Nat.mul_pos pg qg)
  rw [← Nat.mul_assoc,entry_mul hx hy,← divisor_relation h ex ey,
    Nat.mul_comm (divisor P) (divisor Q),← Nat.mul_assoc,entry_mul hu hv]

theorem corresponding_colours (p : Primitive P) (q : Primitive Q)
    (h : (plane P).map e.emb = plane Q) (hx : x ∈ P) (hy : y ∈ P)
    (ex : e.emb (emb x) = emb u) (ey : e.emb (emb y) = emb v) :
    digit x ≠ digit y ↔ digit u ≠ digit v := by
  have hu : u ∈ Q := emb_mem.mp (by rw [← h,← ex]; exact mem_map_of_mem _ (emb_mem.mpr hx))
  have hv : v ∈ Q := emb_mem.mp (by rw [← h,← ey]; exact mem_map_of_mem _ (emb_mem.mpr hy))
  rw [← d2_parity,← d2_parity,← entry_parity p hx hy,← entry_parity q hu hv,
    normalized p q h hx hy ex ey]

/-- A single global exchange of colours suffices for the whole set. -/
theorem partition (p : Primitive P) (q : Primitive Q) (h : (plane P).map e.emb = plane Q) :
    ∃ t : ℤ, (t = 0 ∨ t = 1) ∧
      ∀ x ∈ P, ∀ u : Z, e.emb (emb x) = emb u → digit u = (digit x + t) % 2 := by
  have hp := p
  obtain ⟨a,ha,_⟩ := hp
  obtain ⟨b,_,ea⟩ := pair_image h ha
  refine ⟨(digit b - digit a) % 2,by omega,?_⟩
  intro x hx u ex
  have same := corresponding_colours p q h ha hx ea ex
  unfold digit at *
  omega

#print axioms divisor_odd
#print axioms entry_parity
#print axioms normalized
#print axioms corresponding_colours
#print axioms partition
end
end Triangles16.Parity.Intrinsic
