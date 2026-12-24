import Shepp.Exponents.Eval

/-!
# The check of one box: magnitudes of comparable size

`b 1 = 1`, `a = b 0`, `s` the norm of the other magnitudes, `x = |Σ_D|`. The bounds of the distribution
functions and of the density are given through a decreasing function `h` with computable upper and lower
bounds `hi`, `lo` at fixed point numbers.
-/

namespace Shepp.Eval

/-- Upper bound of `|c - t|` for `c0 ≤ c ≤ c1`. -/
def absU (c0 c1 t : ℕ) : ℕ := mxx (Nat.sub c1 t) (Nat.sub t c0)
/-- Lower bound of `|c - t|` for `c0 ≤ c ≤ c1`. -/
def absL (c0 c1 t : ℕ) : ℕ := Nat.add (Nat.sub c0 t) (Nat.sub t c1)

/-- Upper bound of `min 1 (t / c) - (h |c - t| - h (c + t)) / (2 c) + e`. -/
def gU (hi lo : ℕ → ℕ) (e c0 c1 t : ℕ) : ℕ :=
  Nat.add (Nat.sub (mn 1048576 (divU t c0))
    (divL (Nat.sub (lo (absU c0 c1 t)) (hi (Nat.add c0 t))) (Nat.mul 2 c1))) e

/-- Upper bound of the density at `t`. -/
def fU (hi lo : ℕ → ℕ) (e a0 a1 t : ℕ) : ℕ :=
  Nat.add (divU (Nat.sub (Nat.add (Nat.add (Nat.mul 2 (mn 2097152 (Nat.sub (Nat.add a1 1048576) t)))
      (hi (absL (Nat.add a0 1048576) (Nat.add a1 1048576) t))) (hi (Nat.add (Nat.add a0 1048576) t)))
    (Nat.add (lo (absU (Nat.sub a0 1048576) (Nat.sub a1 1048576) t))
      (lo (Nat.add (Nat.sub a1 1048576) t)))) (Nat.mul 8 a0)) e

/-- Upper bound of `2 y f(y)` for `y0 ≤ y ≤ y1`. -/
def partU (hi lo : ℕ → ℕ) (e a0 a1 y0 y1 : ℕ) : ℕ :=
  bif Nat.ble y1 0 then 0 else Nat.mul 2 (mulU y1 (fU hi lo e a0 a1 y0))

/-- `base + A + p x - c x² ≤ B` on `[x0, x1]`, with the tangent of `c x²` at the midpoint; `D` is a lower
bound of `c (x0 + x1)`. -/
def branch (base p A B D x0 x1 : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add base A) (mulU (Nat.sub p D) x1)) (Nat.add B (mulL (Nat.sub D p) x0))

/-- The three branches of the function `R`. -/
def branches (hi lo : ℕ → ℕ) (e1 a0 a1 x0 x1 M gb A B D : ℕ) : Bool :=
  (bif Nat.ble x0 (Nat.sub a1 1048576) then
    branch (Nat.add (Nat.div (Nat.add (gU hi lo e1 1048576 1048576 (Nat.add 1048576 x1)) gb) 2) 1) 0 A B D x0 x1
    else true) &&
  ((bif Nat.ble (Nat.sub a0 1048576) x1 && Nat.ble x0 (Nat.add a1 1048576) then
    branch (Nat.add (Nat.div (Nat.add gb (gU hi lo e1 a0 a1 (mxx (Nat.sub a1 x0) (Nat.sub x1 a0)))) 2) 1) M A B D
      x0 x1 else true) &&
  (bif Nat.ble (Nat.add a0 1048576) x1 then branch 0 (Nat.mul 2 M) A B D x0 x1 else true))

/-- The check of a box. `C` is a bound of `1 + cos (w x)` on the box; `1 - K / s` and `0.45 s - H1` are lower
bounds of `q`. -/
def leaf (hi lo : ℕ → ℕ) (e1 e2 H1 K c d C s0 s1 a0 a1 x0 x1 : ℕ) : Bool :=
  branches hi lo e1 a0 a1 x0 x1 (fU hi lo e2 a0 a1 0)
    (gU hi lo e1 1048576 1048576 (mxx (Nat.sub 1048576 x0) (Nat.sub x1 1048576)))
    (Nat.add (Nat.add (Nat.add
      (mulU 943719 (Nat.add (partU hi lo e2 a0 a1 (Nat.sub x0 (Nat.sub a1 1048576)) (Nat.sub x1 (Nat.sub a0 1048576)))
        (partU hi lo e2 a0 a1 (Nat.sub x0 (Nat.add a1 1048576)) (Nat.sub x1 (Nat.add a0 1048576)))))
      (mulU d C)) (mulU c (mulU s1 s1)))
      (mulU c (Nat.add (Nat.div (mulU (Nat.add x0 x1) (Nat.add x0 x1)) 4) 1)))
    (Nat.add (Nat.add 1048576
      (mulL 943718 (mxx (Nat.sub 1048576 (divU K s0)) (Nat.sub (mulL 471859 s0) H1)))) d)
    (mulL c (Nat.add x0 x1))

/-! ### Soundness -/

theorem re_const (n : ℕ) : re n = (n : ℝ) / 1048576 := rfl

theorem re_two_mul (n : ℕ) : re (Nat.mul 2 n) = 2 * re n := by simpa using re_mul_const 2 n

theorem abs_le_absU {c0 c1 t : ℕ} {c : ℝ} (h0 : re c0 ≤ c) (h1 : c ≤ re c1) : |c - re t| ≤ re (absU c0 c1 t) := by
  rw [absU, re_mxx, re_sub_eq, re_sub_eq, abs_le]
  constructor
  · have := le_max_left (re t - re c0) 0
    have := le_max_right (max (re c1 - re t) 0) (max (re t - re c0) 0)
    linarith
  · have := le_max_left (re c1 - re t) 0
    have := le_max_left (max (re c1 - re t) 0) (max (re t - re c0) 0)
    linarith

theorem absL_le_abs {c0 c1 t : ℕ} {c : ℝ} (h0 : re c0 ≤ c) (h1 : c ≤ re c1) : re (absL c0 c1 t) ≤ |c - re t| := by
  rw [absL, re_add, re_sub_eq, re_sub_eq]
  have h2 := le_abs_self (c - re t)
  have h3 := neg_abs_le (c - re t)
  have h4 := abs_nonneg (c - re t)
  rcases max_cases (re c0 - re t) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases max_cases (re t - re c1) 0 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h5, h7] <;> linarith

section

variable {h : ℝ → ℝ} {hi lo : ℕ → ℕ} (hanti : Antitone h) (hHi : ∀ n, h (re n) ≤ re (hi n))
  (hLo : ∀ n, re (lo n) ≤ h (re n))

include hanti hHi hLo

theorem gU_sound {e c0 c1 t : ℕ} {c : ℝ} (hc0 : 0 < c0) (h0 : re c0 ≤ c) (h1 : c ≤ re c1) :
    min 1 (re t / c) - (h |c - re t| - h (c + re t)) / (2 * c) + re e ≤ re (gU hi lo e c0 c1 t) := by
  have hc : 0 < c := (re_pos hc0).trans_le h0
  have hc1 : 0 < c1 := Nat.pos_of_ne_zero fun h' => by
    subst h'; have : re 0 = 0 := by simp [re]
    linarith
  rw [gU, re_add]
  have a1 : min 1 (re t / c) ≤ re (mn 1048576 (divU t c0)) := by
    rw [re_mn]
    refine min_le_min (by rw [show re 1048576 = 1 from re_SC]) ?_
    exact (div_le_div_of_nonneg_left (re_nonneg _) (re_pos hc0) h0).trans (re_divU t hc0)
  have a2 : re (lo (absU c0 c1 t)) ≤ h |c - re t| := (hLo _).trans (hanti (abs_le_absU h0 h1))
  have a3 : h (c + re t) ≤ re (hi (Nat.add c0 t)) := by
    refine (hanti ?_).trans (hHi _)
    rw [re_add]; linarith
  have a4 : 0 ≤ h |c - re t| - h (c + re t) := by
    refine sub_nonneg.2 (hanti (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [re_nonneg t]
  have a5 : re (Nat.sub (lo (absU c0 c1 t)) (hi (Nat.add c0 t))) ≤ h |c - re t| - h (c + re t) := by
    rw [re_sub_eq]
    exact max_le (by linarith) a4
  have hc2 : 0 < Nat.mul 2 c1 := Nat.mul_pos (by norm_num) hc1
  have a6 : re (divL (Nat.sub (lo (absU c0 c1 t)) (hi (Nat.add c0 t))) (Nat.mul 2 c1))
      ≤ (h |c - re t| - h (c + re t)) / (2 * c) := by
    refine (re_divL _ hc2).trans ?_
    rw [re_two_mul]
    exact div_le_div₀ a4 a5 (by linarith) (by linarith)
  have a7 := re_sub_le (mn 1048576 (divU t c0))
    (divL (Nat.sub (lo (absU c0 c1 t)) (hi (Nat.add c0 t))) (Nat.mul 2 c1))
  linarith

theorem fU_sound {e a0 a1 t : ℕ} {a : ℝ} (ha0 : 1048576 ≤ a0) (h0 : re a0 ≤ a) (h1 : a ≤ re a1) :
    (2 * min 2 (max (a + 1 - re t) 0) + h |a + 1 - re t| + h (a + 1 + re t) - h |a - 1 - re t|
      - h (a - 1 + re t)) / (8 * a) + re e ≤ re (fU hi lo e a0 a1 t) := by
  have hS : re 1048576 = 1 := re_SC
  have h1a : 1 ≤ re a0 := hS ▸ re_le ha0
  have ha01 : a0 ≤ a1 := re_mono_iff.1 (h0.trans h1)
  have hpos : 0 < a0 := by omega
  have e0 : re (Nat.sub a0 1048576) = re a0 - 1 := by
    rw [re_sub_eq, hS, max_eq_left (by linarith)]
  have e1 : re (Nat.sub a1 1048576) = re a1 - 1 := by
    rw [re_sub_eq, hS, max_eq_left (by linarith)]
  have e2 : ∀ n, re (Nat.add n 1048576) = re n + 1 := fun n => by rw [re_add, hS]
  rw [fU, re_add]
  have ha : 0 < a := by linarith
  have b1 : min 2 (max (a + 1 - re t) 0) ≤ re (mn 2097152 (Nat.sub (Nat.add a1 1048576) t)) := by
    rw [re_mn, re_sub_eq, e2 a1]
    refine min_le_min (by norm_num [re]) (max_le_max (by linarith) le_rfl)
  have b2 : h |a + 1 - re t| ≤ re (hi (absL (Nat.add a0 1048576) (Nat.add a1 1048576) t)) :=
    (hanti (absL_le_abs (by rw [e2]; linarith) (by rw [e2]; linarith))).trans (hHi _)
  have b3 : h (a + 1 + re t) ≤ re (hi (Nat.add (Nat.add a0 1048576) t)) := by
    refine (hanti ?_).trans (hHi _)
    rw [re_add, e2]; linarith
  have b4 : re (lo (absU (Nat.sub a0 1048576) (Nat.sub a1 1048576) t)) ≤ h |a - 1 - re t| :=
    (hLo _).trans (hanti (abs_le_absU (by rw [e0]; linarith) (by rw [e1]; linarith)))
  have b5 : re (lo (Nat.add (Nat.sub a1 1048576) t)) ≤ h (a - 1 + re t) := by
    refine (hLo _).trans (hanti ?_)
    rw [re_add, e1]; linarith
  have b6 := re_sub_le (Nat.add (Nat.add (Nat.mul 2 (mn 2097152 (Nat.sub (Nat.add a1 1048576) t)))
      (hi (absL (Nat.add a0 1048576) (Nat.add a1 1048576) t))) (hi (Nat.add (Nat.add a0 1048576) t)))
    (Nat.add (lo (absU (Nat.sub a0 1048576) (Nat.sub a1 1048576) t)) (lo (Nat.add (Nat.sub a1 1048576) t)))
  rw [re_add, re_add, re_add, re_two_mul] at b6
  have h8 : 0 < Nat.mul 8 a0 := Nat.mul_pos (by norm_num) hpos
  have b7 := re_divU (Nat.sub (Nat.add (Nat.add (Nat.mul 2 (mn 2097152 (Nat.sub (Nat.add a1 1048576) t)))
      (hi (absL (Nat.add a0 1048576) (Nat.add a1 1048576) t))) (hi (Nat.add (Nat.add a0 1048576) t)))
    (Nat.add (lo (absU (Nat.sub a0 1048576) (Nat.sub a1 1048576) t)) (lo (Nat.add (Nat.sub a1 1048576) t)))) h8
  have h9 : re (Nat.mul 8 a0) = 8 * re a0 := by simpa using re_mul_const 8 a0
  rw [h9] at b7
  set Z := Nat.sub (Nat.add (Nat.add (Nat.mul 2 (mn 2097152 (Nat.sub (Nat.add a1 1048576) t)))
      (hi (absL (Nat.add a0 1048576) (Nat.add a1 1048576) t))) (hi (Nat.add (Nat.add a0 1048576) t)))
    (Nat.add (lo (absU (Nat.sub a0 1048576) (Nat.sub a1 1048576) t)) (lo (Nat.add (Nat.sub a1 1048576) t)))
  have b8 : (2 * min 2 (max (a + 1 - re t) 0) + h |a + 1 - re t| + h (a + 1 + re t) - h |a - 1 - re t|
      - h (a - 1 + re t)) / (8 * a) ≤ re Z / (8 * re a0) := by
    refine (div_le_div_of_nonneg_right (c := 8 * a) (b := re Z) (by linarith) (by linarith)).trans ?_
    exact div_le_div_of_nonneg_left (re_nonneg _) (by linarith) (by linarith)
  linarith

end

/-- The tangent bound. -/
theorem branch_sound {base p A B D x0 x1 : ℕ} (hb : branch base p A B D x0 x1 = true) {r P c x X2 : ℝ}
    (hc : 0 ≤ c) (hr : r ≤ re base) (hP : P ≤ re p) (hD : re D ≤ c * (re x0 + re x1)) (hx0 : re x0 ≤ x)
    (hx1 : x ≤ re x1) (hX : ((re x0 + re x1) / 2) ^ 2 ≤ X2) :
    r + (re A - c * X2) + (P * x - c * x ^ 2) ≤ re B := by
  rw [branch, Nat.ble_eq] at hb
  have h1 := re_le hb
  rw [re_add, re_add, re_add] at h1
  have h2 := re_mulU (Nat.sub p D) x1
  have h3 := re_mulL (Nat.sub D p) x0
  rw [re_sub_eq] at h2 h3
  have h4 := re_nonneg x0
  have h5 := re_nonneg p
  have hx : 0 ≤ x := h4.trans hx0
  -- c x² ≥ c (x0 + x1) x - c m²
  have h6 : c * (re x0 + re x1) * x - c * ((re x0 + re x1) / 2) ^ 2 ≤ c * x ^ 2 := by
    nlinarith [mul_nonneg hc (sq_nonneg (x - (re x0 + re x1) / 2))]
  have h7 : c * ((re x0 + re x1) / 2) ^ 2 ≤ c * X2 := mul_le_mul_of_nonneg_left hX hc
  have h8 : re D * x ≤ c * (re x0 + re x1) * x := mul_le_mul_of_nonneg_right hD hx
  have h9 : P * x ≤ re p * x := mul_le_mul_of_nonneg_right hP hx
  have h10 : (re p - re D) * x ≤ max (re p - re D) 0 * re x1 - max (re D - re p) 0 * re x0 := by
    rcases le_total (re D) (re p) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      nlinarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      nlinarith
  nlinarith

/-- **Soundness of the check.** `G1`, `Ga` are increasing functions and `f` is decreasing, with the given
bounds; `q` is bounded below by `1 - K / s` and `0.45 s - H1`. -/
theorem leaf_sound {h : ℝ → ℝ} {hi lo : ℕ → ℕ} (hanti : Antitone h) (hHi : ∀ n, h (re n) ≤ re (hi n))
    (hLo : ∀ n, re (lo n) ≤ h (re n)) {e1 e2 H1 K c d C s0 s1 a0 a1 x0 x1 : ℕ} (hs0 : 0 < s0)
    (ha0 : 1048576 ≤ a0) (hck : leaf hi lo e1 e2 H1 K c d C s0 s1 a0 a1 x0 x1 = true) {s a x ω q : ℝ}
    (hs : re s0 ≤ s) (hs' : s ≤ re s1) (ha : re a0 ≤ a) (ha' : a ≤ re a1) (hx : re x0 ≤ x) (hx' : x ≤ re x1)
    {G1 Ga f : ℝ → ℝ} (m1 : Monotone G1) (ma : Monotone Ga) (mf : AntitoneOn f (Set.Ici 0))
    (f0 : ∀ t, 0 ≤ f t)
    (g1 : ∀ t, 0 ≤ t → G1 t ≤ min 1 (t / 1) - (h |1 - t| - h (1 + t)) / (2 * 1) + re e1)
    (ga : ∀ t, 0 ≤ t → Ga t ≤ min 1 (t / a) - (h |a - t| - h (a + t)) / (2 * a) + re e1)
    (gf : ∀ t, 0 ≤ t → f t ≤ (2 * min 2 (max (a + 1 - t) 0) + h |a + 1 - t| + h (a + 1 + t) - h |a - 1 - t|
      - h (a - 1 + t)) / (8 * a) + re e2)
    (hq1 : 1 - re K / s ≤ q) (hq2 : 0.45 * s - re H1 ≤ q) (hq0 : 0 ≤ q) (hC : 1 + Real.cos (ω * x) ≤ re C) :
    (if x ≤ a - 1 then (G1 (1 + x) + G1 |1 - x|) / 2
      else if x ≤ a + 1 then (G1 |1 - x| + Ga |a - x|) / 2 + f 0 * x else 2 * f 0 * x) - 1
      + 9 / 10 * (2 * (max (x - (a - 1)) 0 * f (x - (a - 1)) + max (x - (a + 1)) 0 * f (x - (a + 1))) - q)
      + re d * Real.cos (ω * x) - re c * (x ^ 2 - s ^ 2) ≤ 0 := by
  have hS : re 1048576 = 1 := re_SC
  have h1a : 1 ≤ re a0 := hS ▸ re_le ha0
  have hx00 := re_nonneg x0
  have hxn : 0 ≤ x := hx00.trans hx
  have ha01 : re a0 ≤ re a1 := ha.trans ha'
  have hss : 0 < re s0 := re_pos hs0
  have e0 : re (Nat.sub a0 1048576) = re a0 - 1 := by rw [re_sub_eq, hS, max_eq_left (by linarith)]
  have e1' : re (Nat.sub a1 1048576) = re a1 - 1 := by rw [re_sub_eq, hS, max_eq_left (by linarith)]
  have e2' : ∀ n, re (Nat.add n 1048576) = re n + 1 := fun n => by rw [re_add, hS]
  have hf : ∀ (t : ℕ) (y : ℝ), re t ≤ y → f y ≤ re (fU hi lo e2 a0 a1 t) := fun t y hty =>
    ((mf (re_nonneg t) ((re_nonneg t).trans hty) hty).trans (gf _ (re_nonneg t))).trans
      (fU_sound hanti hHi hLo ha0 ha ha')
  have hM : f 0 ≤ re (fU hi lo e2 a0 a1 0) := hf 0 0 (by simp [re])
  have hG1 : ∀ (t : ℕ) (y : ℝ), y ≤ re t → G1 y ≤ re (gU hi lo e1 1048576 1048576 t) := fun t y hty =>
    ((m1 hty).trans (g1 _ (re_nonneg t))).trans
      (gU_sound hanti hHi hLo (c := 1) (by norm_num) (le_of_eq hS) (le_of_eq hS.symm))
  have hGa : ∀ (t : ℕ) (y : ℝ), y ≤ re t → Ga y ≤ re (gU hi lo e1 a0 a1 t) := fun t y hty =>
    ((ma hty).trans (ga _ (re_nonneg t))).trans (gU_sound hanti hHi hLo (by omega) ha ha')
  -- the two parts of `j`
  have hpart : ∀ (y0 y1 : ℕ) (y : ℝ), re y0 ≤ max y 0 → max y 0 ≤ re y1 →
      2 * (max y 0 * f y) ≤ re (partU hi lo e2 a0 a1 y0 y1) := by
    intro y0 y1 y hy0 hy1
    rw [partU]
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_right hy, zero_mul, mul_zero]; exact re_nonneg _
    · rw [max_eq_left hy.le] at hy0 hy1 ⊢
      have hy1' : 0 < y1 := Nat.pos_of_ne_zero fun h' => by
        subst h'; have : re 0 = 0 := by simp [re]
        linarith
      have : Nat.ble y1 0 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      rw [this, Bool.cond_false, re_two_mul]
      have h3 := mul_le_mul hy1 (hf y0 y hy0) (f0 y) (re_nonneg y1)
      linarith [re_mulU y1 (fU hi lo e2 a0 a1 y0)]
  have p1 := hpart (Nat.sub x0 (Nat.sub a1 1048576)) (Nat.sub x1 (Nat.sub a0 1048576)) (x - (a - 1))
    (by rw [re_sub_eq, e1']; exact max_le_max (by linarith) le_rfl)
    (by rw [re_sub_eq, e0]; exact max_le_max (by linarith) le_rfl)
  have p2 := hpart (Nat.sub x0 (Nat.add a1 1048576)) (Nat.sub x1 (Nat.add a0 1048576)) (x - (a + 1))
    (by rw [re_sub_eq, e2']; exact max_le_max (by linarith) le_rfl)
    (by rw [re_sub_eq, e2']; exact max_le_max (by linarith) le_rfl)
  rw [leaf, branches, Bool.and_eq_true, Bool.and_eq_true] at hck
  obtain ⟨c1, c2, c3⟩ := hck
  set P1 := partU hi lo e2 a0 a1 (Nat.sub x0 (Nat.sub a1 1048576)) (Nat.sub x1 (Nat.sub a0 1048576)) with hP1
  set P2 := partU hi lo e2 a0 a1 (Nat.sub x0 (Nat.add a1 1048576)) (Nat.sub x1 (Nat.add a0 1048576)) with hP2
  set M := fU hi lo e2 a0 a1 0 with hMd
  set gb := gU hi lo e1 1048576 1048576 (mxx (Nat.sub 1048576 x0) (Nat.sub x1 1048576)) with hgb
  set X2 := Nat.add (Nat.div (mulU (Nat.add x0 x1) (Nat.add x0 x1)) 4) 1 with hX2
  set A := Nat.add (Nat.add (Nat.add (mulU 943719 (Nat.add P1 P2)) (mulU d C)) (mulU c (mulU s1 s1)))
    (mulU c X2) with hA
  set Q := mxx (Nat.sub 1048576 (divU K s0)) (Nat.sub (mulL 471859 s0) H1) with hQ
  set B := Nat.add (Nat.add 1048576 (mulL 943718 Q)) d with hB
  have hcn := re_nonneg c
  have hdn := re_nonneg d
  -- `X2`
  have hX : ((re x0 + re x1) / 2) ^ 2 ≤ re X2 := by
    have h1 := re_mulU (Nat.add x0 x1) (Nat.add x0 x1)
    simp only [re_add] at h1
    have h2 : re (mulU (Nat.add x0 x1) (Nat.add x0 x1)) / 4 ≤ re X2 := by
      rw [hX2]
      generalize mulU (Nat.add x0 x1) (Nat.add x0 x1) = n
      have h3 : n ≤ 4 * (n / 4 + 1) := by omega
      have h4 : (n : ℝ) ≤ 4 * ((n / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast h3
      simp only [re, Nat.add_eq, ndiv_eq]
      linarith
    have h3 : ((re x0 + re x1) / 2) ^ 2 = (re x0 + re x1) * (re x0 + re x1) / 4 := by ring
    linarith
  -- lower bound for `A` in terms of the true quantities
  have hA' : 9 / 10 * (2 * (max (x - (a - 1)) 0 * f (x - (a - 1)) + max (x - (a + 1)) 0 * f (x - (a + 1))))
      + re d * (1 + Real.cos (ω * x)) + re c * s ^ 2 + re c * re X2 ≤ re A := by
    have hA2 : re A = re (mulU 943719 (Nat.add P1 P2)) + re (mulU d C) + re (mulU c (mulU s1 s1))
        + re (mulU c X2) := by simp only [hA, re_add]
    rw [hA2]
    have a1' := re_mulU 943719 (Nat.add P1 P2)
    simp only [re_add] at a1'
    have a2' : (9 : ℝ) / 10 ≤ re 943719 := by norm_num [re]
    have a3' := mul_le_mul_of_nonneg_right a2' (add_nonneg (re_nonneg P1) (re_nonneg P2))
    have a4' := (mul_le_mul_of_nonneg_left hC hdn).trans (re_mulU d C)
    have hsn : 0 ≤ s := hss.le.trans hs
    have a5' : s ^ 2 ≤ re (mulU s1 s1) := by
      have h1 := re_mulU s1 s1
      have h2 := mul_le_mul hs' hs' hsn (re_nonneg s1)
      have h3 : s ^ 2 = s * s := by ring
      linarith
    have a6' := (mul_le_mul_of_nonneg_left a5' hcn).trans (re_mulU c (mulU s1 s1))
    have a7' := re_mulU c X2
    linarith
  -- upper bound for `B`
  have hB' : re B ≤ 1 + 9 / 10 * q + re d := by
    have hB2 : re B = 1 + re (mulL 943718 Q) + re d := by simp only [hB, re_add, hS]
    rw [hB2]
    have b1 := re_mulL 943718 Q
    have b2 : re 943718 ≤ (9 : ℝ) / 10 := by norm_num [re]
    have b3 : re Q ≤ q := by
      rw [hQ, re_mxx, re_sub_eq, re_sub_eq, hS]
      refine max_le (max_le ?_ hq0) (max_le ?_ hq0)
      · have h1 := re_divU K hs0
        have h2 : re K / s ≤ re K / re s0 := div_le_div_of_nonneg_left (re_nonneg _) hss hs
        linarith
      · have h1 := re_mulL 471859 s0
        have h2 : re 471859 ≤ (0.45 : ℝ) := by norm_num [re]
        have h3 := mul_le_mul h2 hs (re_nonneg s0) (by norm_num)
        linarith
    have b4 := mul_le_mul b2 b3 (re_nonneg Q) (by norm_num)
    linarith
  have hD : re (mulL c (Nat.add x0 x1)) ≤ re c * (re x0 + re x1) := by
    have := re_mulL c (Nat.add x0 x1)
    simpa only [re_add] using this
  have hgb' : G1 |1 - x| ≤ re gb := by
    refine hG1 _ _ ?_
    rw [re_mxx, re_sub_eq, re_sub_eq, hS, abs_le]
    constructor
    · have := le_max_left (re x1 - 1) 0
      have := le_max_right (max (1 - re x0) 0) (max (re x1 - 1) 0)
      linarith
    · have := le_max_left (1 - re x0) 0
      have := le_max_left (max (1 - re x0) 0) (max (re x1 - 1) 0)
      linarith
  have hhalf : ∀ m n : ℕ, (re m + re n) / 2 ≤ re (Nat.add (Nat.div (Nat.add m n) 2) 1) := by
    intro m n
    have h3 : m + n ≤ 2 * ((m + n) / 2 + 1) := by omega
    have h4 : ((m : ℝ) + n) ≤ 2 * (((m + n) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h3
    simp only [re, Nat.add_eq, ndiv_eq]
    linarith
  -- conclusion from a branch
  have fin : ∀ (base p : ℕ) (r P : ℝ), branch base p A B (mulL c (Nat.add x0 x1)) x0 x1 = true → r ≤ re base →
      P ≤ re p → r + P * x - 1 + 9 / 10 * (2 * (max (x - (a - 1)) 0 * f (x - (a - 1))
        + max (x - (a + 1)) 0 * f (x - (a + 1))) - q) + re d * Real.cos (ω * x) - re c * (x ^ 2 - s ^ 2) ≤ 0 := by
    intro base p r P hbr hr hP
    have h1 := branch_sound hbr hcn hr hP hD hx hx' hX
    have h2 : re c * (x ^ 2 - s ^ 2) = re c * x ^ 2 - re c * s ^ 2 := by ring
    linarith
  split_ifs with i1 i2
  · have h1 : Nat.ble x0 (Nat.sub a1 1048576) = true := by
      rw [Nat.ble_eq, ← re_mono_iff, e1']; linarith
    rw [h1, Bool.cond_true] at c1
    have h2 : G1 (1 + x) ≤ re (gU hi lo e1 1048576 1048576 (Nat.add 1048576 x1)) :=
      hG1 _ _ (by rw [re_add, hS]; linarith)
    have := fin _ 0 ((G1 (1 + x) + G1 |1 - x|) / 2) 0 c1 (by
      have := hhalf (gU hi lo e1 1048576 1048576 (Nat.add 1048576 x1)) gb
      linarith) (re_nonneg _)
    simpa using this
  · have h1 : (Nat.ble (Nat.sub a0 1048576) x1 && Nat.ble x0 (Nat.add a1 1048576)) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, ← re_mono_iff, ← re_mono_iff, e0, e2']
      push Not at i1
      constructor <;> linarith
    rw [h1, Bool.cond_true] at c2
    have h2 : Ga |a - x| ≤ re (gU hi lo e1 a0 a1 (mxx (Nat.sub a1 x0) (Nat.sub x1 a0))) := by
      refine hGa _ _ ?_
      rw [re_mxx, re_sub_eq, re_sub_eq, abs_le]
      constructor
      · have := le_max_left (re x1 - re a0) 0
        have := le_max_right (max (re a1 - re x0) 0) (max (re x1 - re a0) 0)
        linarith
      · have := le_max_left (re a1 - re x0) 0
        have := le_max_left (max (re a1 - re x0) 0) (max (re x1 - re a0) 0)
        linarith
    refine fin _ M _ (f 0) c2 ?_ hM
    have := hhalf gb (gU hi lo e1 a0 a1 (mxx (Nat.sub a1 x0) (Nat.sub x1 a0)))
    linarith
  · have h1 : Nat.ble (Nat.add a0 1048576) x1 = true := by
      rw [Nat.ble_eq, ← re_mono_iff, e2']
      push Not at i2
      linarith
    rw [h1, Bool.cond_true] at c3
    have := fin 0 (Nat.mul 2 M) 0 (2 * f 0) c3 (re_nonneg _) (by rw [re_two_mul]; linarith)
    simpa using this

end Shepp.Eval
