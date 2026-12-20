import Triangles16.Increments

/-!
用 11 个二进制位存一个非负重数。低十位容纳列表长度，第十一位用于
同时检查各位置是否达标。所有计算均使用自然数，位置间没有进位。
-/
namespace Triangles16.Cert.Digits

def B : ℕ := 2048

def pack (l : List ℕ) : ℕ := (l.map (fun i => B ^ i)).sum

def digit (h i : ℕ) : ℕ := h / B ^ i % B

private theorem pos (i : ℕ) : 0 < B ^ i := pow_pos (by decide) _

/-- 分割高位、当前位和低位。低位每一项乘以基数后都不超过当前位的权。 -/
private theorem cut (l : List ℕ) (i : ℕ) :
    ∃ a b : ℕ, pack l = B ^ i * (B * a + l.count i) + b ∧
      b * B ≤ B ^ i * l.length := by
  induction l with
  | nil => exact ⟨0,0,by simp [pack]⟩
  | cons j l ih =>
    obtain ⟨a,b,e,h⟩ := ih
    rw [show pack (j :: l) = B ^ j + pack l by simp [pack], e, List.length_cons,
      mul_add _ l.length 1,mul_one]
    rcases lt_trichotomy j i with lt | eq | gt
    · rw [List.count_cons_of_ne lt.ne]
      refine ⟨a,b + B ^ j,by ring,?_⟩
      rw [add_mul, ← pow_succ]
      exact Nat.add_le_add h (Nat.pow_le_pow_right (by decide) lt)
    · subst j
      rw [List.count_cons_self]
      exact ⟨a,b,by ring,by omega⟩
    · rw [List.count_cons_of_ne gt.ne']
      obtain ⟨q,hq⟩ := Nat.pow_dvd_pow B (show i + 1 ≤ j from gt)
      rw [hq,pow_succ]
      exact ⟨a+q,b,by ring,by omega⟩

private theorem extract {h i a c b : ℕ} (e : h = B ^ i * (B * a + c) + b)
    (hc : c < B) (hb : b < B ^ i) : digit h i = c := by
  rw [digit,e,Nat.mul_add_div (pos i),Nat.div_eq_of_lt hb,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hc]

private theorem low {b n i : ℕ} (h : b * B ≤ B ^ i * n) (small : n < 1024) :
    2 * b < B ^ i := by
  have u := h.trans_lt (Nat.mul_lt_mul_of_pos_left small (pos i))
  change b * 2048 < B ^ i * 1024 at u
  omega

theorem read_pack (l : List ℕ) (small : l.length < 1024) (i : ℕ) :
    digit (pack l) i = l.count i := by
  obtain ⟨a,b,e,h⟩ := cut l i
  have lim : l.count i ≤ l.length := List.count_le_length
  have := low h small
  exact extract e (by unfold B; omega) (by omega)

/-- 等于 n 个 1 组成的 B 进制数。检查器只需一次幂和一次除法。 -/
private def ones (n : ℕ) : ℕ := (B ^ n - 1) / 2047

private theorem ones_eq (n : ℕ) : 2047 * ones n + 1 = B ^ n := by
  have h : ∃ q : ℕ, 2047 * q + 1 = B ^ n := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      refine ⟨B * q + 1,?_⟩
      rw [pow_succ,← hq]
      unfold B
      omega
  obtain ⟨q,hq⟩ := h
  unfold ones
  rw [← hq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

private theorem cut_ones {i n : ℕ} (idx : i < n) :
    ∃ a, ones n = B ^ i * (B * a + 1) + ones i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from idx)
  refine ⟨ones j,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2047 by decide)
  apply Nat.add_right_cancel (m := 1)
  rw [ones_eq,pow_add,pow_succ]
  calc
    B ^ i * B * B ^ j = B ^ i * B * (2047 * ones j + 1) := by rw [ones_eq]
    _ = 2047 * (B ^ i * (B * ones j + 1)) + B ^ i := by unfold B; ring
    _ = _ := by rw [mul_add 2047 _ (ones i),add_assoc,ones_eq]

/-- 加上逐位偏置后仍然不跨位。 -/
private theorem biased {l : List ℕ} {n i t : ℕ} (idx : i < n) (small : l.length < 1024)
    (ht : t < 1024) : digit (pack l + t * ones n) i = l.count i + t := by
  obtain ⟨a,b,e,h⟩ := cut l i
  obtain ⟨c,hc⟩ := cut_ones idx
  have lim : l.count i ≤ l.length := List.count_le_length
  have hb := low h small
  refine extract (a := a + t * c) (b := b + t * ones i) ?_ (by unfold B; omega) ?_
  · rw [e,hc]
    ring
  · have x := Nat.mul_le_mul_right (ones i) (show t ≤ 1023 by omega)
    have y := ones_eq i
    omega

private theorem bit {h i : ℕ} (lo : 1024 ≤ digit h i) (hi : digit h i < B) :
    h.testBit (10 + 11*i) = true := by
  have e : (digit h i).testBit 10 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    change digit h i / 1024 % 2 = 1
    change digit h i < 2048 at hi
    omega
  have base : B = 2^11 := rfl
  rw [digit,base,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow] at e
  exact (Bool.and_eq_true_iff.mp e).2

private def mask : List ℕ → ℕ
  | [] => 0
  | i :: l => (1024 * B ^ i) ||| mask l

private theorem mem_mask {l : List ℕ} {i : ℕ}
    (h : (mask l).testBit (10 + 11*i) = true) : i ∈ l := by
  induction l with
  | nil => simp [mask] at h
  | cons j l ih =>
    have p : 1024 * B ^ j = 2 ^ (10 + 11*j) := by rw [pow_add,pow_mul]; rfl
    rw [mask,Nat.testBit_or,p,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with e | m
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih m)

/-- 每个计数加 1024-d 后取其最高位。只允许清单中的坐标亮起。 -/
def check (h d : ℕ) (allow : List ℕ) : Bool :=
  let k := ones 2401
  let hits := (h + (1024 - d) * k) &&& (1024 * k)
  let m := mask allow
  (hits ||| m) == m

theorem covered {l allow : List ℕ} {i d : ℕ} (small : l.length < 1024)
    (idx : i < 2401) (hd : 1 ≤ d) (hi : d ≤ l.count i)
    (ok : check (pack l) d allow = true) : i ∈ allow := by
  have lim : l.count i ≤ l.length := List.count_le_length
  have first : (pack l + (1024-d) * ones 2401).testBit (10 + 11*i) = true := by
    have e := biased (l := l) (t := 1024-d) idx small (by omega)
    exact bit (by rw [e]; omega) (by rw [e]; unfold B; omega)
  have second : (1024 * ones 2401).testBit (10 + 11*i) = true := by
    obtain ⟨a,h⟩ := cut_ones idx
    have e : digit (1024 * ones 2401) i = 1024 := by
      refine extract (a := 1024 * a) (b := 1024 * ones i) ?_ (by decide) ?_
      · rw [h]
        ring
      · have := ones_eq i
        omega
    exact bit (by rw [e]) (by rw [e]; decide)
  apply mem_mask
  have eq := congrArg (fun x : ℕ => x.testBit (10 + 11*i)) (eq_of_beq ok)
  simp only [Nat.testBit_or,Nat.testBit_and,first,second,Bool.true_and,Bool.true_or] at eq
  exact eq.symm

-- 最高位置在检查范围内。缺失任一个要求的位置都必须拒绝。
example : check (pack [0,0,7,2400,2400]) 2 [2400,0] = true := by decide +kernel
example : check (pack [0,0,7,2400,2400]) 2 [0] = false := by decide +kernel
example : check (pack [0,0,7,2400,2400]) 2 [2400] = false := by decide +kernel

#print axioms read_pack
#print axioms covered
end Triangles16.Cert.Digits
