import Mathlib

/-!
# Fixed point arithmetic with natural numbers, and the box checker

A natural number `n` stands for `n / 2 ^ 20`. `Up n r` says that it is an upper bound of the real number `r`,
`Lo n r` that it is a lower bound. All functions use `Nat.add` and so on directly, because the kernel
evaluates these fastest.
-/

namespace Shepp.Eval

/-- The scale. -/
def SC : ℕ := 1048576

/-- The real number of a fixed point number. -/
noncomputable def re (n : ℕ) : ℝ := (n : ℝ) / 1048576

def Up (n : ℕ) (r : ℝ) : Prop := r ≤ re n
def Lo (n : ℕ) (r : ℝ) : Prop := re n ≤ r

def mulU (a b : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul a b) 1048576) 1
def mulL (a b : ℕ) : ℕ := Nat.div (Nat.mul a b) 1048576
def divU (a b : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul a 1048576) b) 1
def divL (a b : ℕ) : ℕ := Nat.div (Nat.mul a 1048576) b
def mn (a b : ℕ) : ℕ := bif Nat.ble a b then a else b
def mxx (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

theorem ndiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem re_nonneg (n : ℕ) : 0 ≤ re n := by unfold re; positivity

theorem re_add (a b : ℕ) : re (Nat.add a b) = re a + re b := by
  simp only [re, Nat.add_eq, Nat.cast_add]; ring

theorem re_le {a b : ℕ} (h : a ≤ b) : re a ≤ re b := by
  unfold re; gcongr

theorem re_mono_iff {a b : ℕ} : re a ≤ re b ↔ a ≤ b := by
  unfold re
  rw [div_le_div_iff_of_pos_right (by norm_num), Nat.cast_le]

theorem re_SC : re SC = 1 := by norm_num [re, SC]

theorem re_mul_const (k n : ℕ) : re (Nat.mul k n) = k * re n := by
  simp only [re, Nat.mul_eq, Nat.cast_mul]; ring

theorem re_sub_le (a b : ℕ) : re a - re b ≤ re (Nat.sub a b) := by
  have h : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]; omega
  simp only [re, Nat.sub_eq]
  rw [← sub_div]
  gcongr

theorem re_sub_eq (a b : ℕ) : re (Nat.sub a b) = max (re a - re b) 0 := by
  rcases le_total b a with h | h
  · rw [max_eq_left (sub_nonneg.2 (re_le h))]
    simp only [re, Nat.sub_eq, Nat.cast_sub h]; ring
  · rw [max_eq_right (sub_nonpos.2 (re_le h))]
    simp [re, Nat.sub_eq_zero_of_le h]

theorem re_mulU (a b : ℕ) : re a * re b ≤ re (mulU a b) := by
  have h : a * b < (a * b / 1048576 + 1) * 1048576 := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by norm_num)
  have h' : (a : ℝ) * b ≤ ((a * b / 1048576 + 1 : ℕ) : ℝ) * 1048576 := by exact_mod_cast h.le
  simp only [re, mulU, Nat.add_eq, ndiv_eq, Nat.mul_eq]
  rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

theorem re_mulL (a b : ℕ) : re (mulL a b) ≤ re a * re b := by
  have h : a * b / 1048576 * 1048576 ≤ a * b := Nat.div_mul_le_self _ _
  have h' : ((a * b / 1048576 : ℕ) : ℝ) * 1048576 ≤ (a : ℝ) * b := by exact_mod_cast h
  simp only [re, mulL, ndiv_eq, Nat.mul_eq]
  rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

theorem re_divU (a : ℕ) {b : ℕ} (hb : 0 < b) : re a / re b ≤ re (divU a b) := by
  have h : a * 1048576 < (a * 1048576 / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  have h' : (a : ℝ) * 1048576 ≤ ((a * 1048576 / b + 1 : ℕ) : ℝ) * b := by exact_mod_cast h.le
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [re, divU, Nat.add_eq, ndiv_eq, Nat.mul_eq]
  rw [div_div_div_cancel_right₀ (by norm_num), div_le_div_iff₀ hb' (by norm_num)]
  exact h'

theorem re_divL (a : ℕ) {b : ℕ} (hb : 0 < b) : re (divL a b) ≤ re a / re b := by
  have h : a * 1048576 / b * b ≤ a * 1048576 := Nat.div_mul_le_self _ _
  have h' : ((a * 1048576 / b : ℕ) : ℝ) * b ≤ (a : ℝ) * 1048576 := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [re, divL, ndiv_eq, Nat.mul_eq]
  rw [div_div_div_cancel_right₀ (by norm_num), div_le_div_iff₀ (by norm_num) hb']
  exact h'

theorem re_pos {n : ℕ} (h : 0 < n) : 0 < re n := by unfold re; positivity

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.ble_eq_true_of_le h, Bool.cond_true]
  · rcases h.eq_or_lt with h | h
    · subst h; simp
    · rw [min_eq_right h.le]
      have : Nat.ble a b = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      rw [this, Bool.cond_false]

theorem mxx_eq (a b : ℕ) : mxx a b = max a b := by
  unfold mxx
  rcases le_total a b with h | h
  · rw [max_eq_right h, Nat.ble_eq_true_of_le h, Bool.cond_true]
  · rcases h.eq_or_lt with h | h
    · subst h; simp
    · rw [max_eq_left h.le]
      have : Nat.ble a b = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      rw [this, Bool.cond_false]

theorem re_mn (a b : ℕ) : re (mn a b) = min (re a) (re b) := by
  rw [mn_eq]
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (re_le h)]
  · rw [min_eq_right h, min_eq_right (re_le h)]

theorem re_mxx (a b : ℕ) : re (mxx a b) = max (re a) (re b) := by
  rw [mxx_eq]
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (re_le h)]
  · rw [max_eq_left h, max_eq_left (re_le h)]

/-! ### Boxes -/

/-- A box `[p0, p1] × [q0, q1] × [x0, x1]`, and the checks along a tree of bisections. The tree is a natural
number read in base 4 from the lowest digit: `0` a leaf, `1`, `2`, `3` a bisection of the first, second,
third edge, followed by the trees of the lower and the upper half. The result is the rest of the number, or
`0` if a check fails. -/
def run (leaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, _, _ => 0
  | n + 1, p0, p1, q0, q1, x0, x1, k =>
    match Nat.mod k 4 with
    | 0 => bif leaf p0 p1 q0 q1 x0 x1 then Nat.div k 4 else 0
    | 1 => run leaf n (Nat.div (Nat.add p0 p1) 2) p1 q0 q1 x0 x1
        (run leaf n p0 (Nat.div (Nat.add p0 p1) 2) q0 q1 x0 x1 (Nat.div k 4))
    | 2 => run leaf n p0 p1 (Nat.div (Nat.add q0 q1) 2) q1 x0 x1
        (run leaf n p0 p1 q0 (Nat.div (Nat.add q0 q1) 2) x0 x1 (Nat.div k 4))
    | _ => run leaf n p0 p1 q0 q1 (Nat.div (Nat.add x0 x1) 2) x1
        (run leaf n p0 p1 q0 q1 x0 (Nat.div (Nat.add x0 x1) 2) (Nat.div k 4))

theorem run_zero (leaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : ∀ n p0 p1 q0 q1 x0 x1,
    run leaf n p0 p1 q0 q1 x0 x1 0 = 0
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, p0, p1, q0, q1, x0, x1 => by
    have h : Nat.mod 0 4 = 0 := rfl
    simp only [run]
    cases leaf p0 p1 q0 q1 x0 x1 <;> rfl

/-- If the run ends with a nonzero number, every point of the box lies in a box that passed the check. -/
theorem run_sound {leaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {F : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ p0 p1 q0 q1 x0 x1, leaf p0 p1 q0 q1 x0 x1 = true → ∀ p q x, re p0 ≤ p → p ≤ re p1 → re q0 ≤ q →
      q ≤ re q1 → re x0 ≤ x → x ≤ re x1 → F p q x) :
    ∀ n p0 p1 q0 q1 x0 x1 k, run leaf n p0 p1 q0 q1 x0 x1 k ≠ 0 → ∀ p q x, re p0 ≤ p → p ≤ re p1 → re q0 ≤ q →
      q ≤ re q1 → re x0 ≤ x → x ≤ re x1 → F p q x := by
  intro n
  induction n with
  | zero => intro p0 p1 q0 q1 x0 x1 k h; exact absurd rfl h
  | succ n ih =>
    intro p0 p1 q0 q1 x0 x1 k h p q x hp0 hp1 hq0 hq1 hx0 hx1
    have hne : ∀ {a b c d e f k'}, run leaf n a b c d e f k' ≠ 0 → k' ≠ 0 := by
      rintro a b c d e f k' h' rfl
      exact h' (run_zero leaf n _ _ _ _ _ _)
    rw [run] at h
    split at h
    · cases hl : leaf p0 p1 q0 q1 x0 x1 with
      | false => rw [hl] at h; exact absurd rfl h
      | true => exact hleaf _ _ _ _ _ _ hl p q x hp0 hp1 hq0 hq1 hx0 hx1
    · rcases le_total p (re (Nat.div (Nat.add p0 p1) 2)) with h1 | h1
      · exact ih _ _ _ _ _ _ _ (hne h) p q x hp0 h1 hq0 hq1 hx0 hx1
      · exact ih _ _ _ _ _ _ _ h p q x h1 hp1 hq0 hq1 hx0 hx1
    · rcases le_total q (re (Nat.div (Nat.add q0 q1) 2)) with h1 | h1
      · exact ih _ _ _ _ _ _ _ (hne h) p q x hp0 hp1 hq0 h1 hx0 hx1
      · exact ih _ _ _ _ _ _ _ h p q x hp0 hp1 h1 hq1 hx0 hx1
    · rcases le_total x (re (Nat.div (Nat.add x0 x1) 2)) with h1 | h1
      · exact ih _ _ _ _ _ _ _ (hne h) p q x hp0 hp1 hq0 hq1 hx0 h1
      · exact ih _ _ _ _ _ _ _ h p q x hp0 hp1 hq0 hq1 h1 hx1

end Shepp.Eval
