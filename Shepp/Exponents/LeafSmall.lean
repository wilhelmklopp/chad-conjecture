import Shepp.Exponents.Leaf

/-!
# The check of one box: many small magnitudes

Normalised so that the relevant norm is `1`: `a = b 0`, `b = b 1`, `s ^ 2 = 1 - r`, where `r` is `b ^ 2` or
`a ^ 2 + b ^ 2`. The density `f` is decreasing with computable bounds `F`.
-/

namespace Shepp.Eval

/-- Upper bound of `2 y f(y)` for `y0 ≤ y ≤ y1`. -/
def partS (F : ℕ → ℕ) (M y0 y1 : ℕ) : ℕ :=
  bif Nat.ble y1 0 then 0 else Nat.mul 2 (mulU y1 (mn M (F y0)))

/-- The check of a box. `rU`, `rL` are bounds of `r`, `C` is a bound of `1 + cos (w x)`. -/
def leafS (F : ℕ → ℕ) (rU rL c d C b0 b1 a0 a1 x0 x1 : ℕ) : Bool :=
  leafS' (F 0)
where
  leafS' (M : ℕ) : Bool := leafS'' M
    (Nat.add (Nat.add (Nat.add
      (mulU 943719 (Nat.add (partS F M (Nat.sub x0 (Nat.sub a1 b0)) (Nat.sub x1 (Nat.sub a0 b1)))
        (partS F M (Nat.sub x0 (Nat.add a1 b1)) (Nat.sub x1 (Nat.add a0 b0)))))
      (mulU d C)) (mulU c (Nat.sub 1048576 rL)))
      (mulU c (Nat.add (Nat.div (mulU (Nat.add x0 x1) (Nat.add x0 x1)) 4) 1)))
    (Nat.add (Nat.add 1048576
      (mulL 943718 (Nat.sub 1048576 (mulU 734004 (mulU b1 (Nat.add 1048576 rU)))))) d)
    (mulL c (Nat.add x0 x1))
  leafS'' (M A B D : ℕ) : Bool :=
    (bif Nat.ble x0 (Nat.sub a1 b0) then
      branch (mulU M (Nat.add (Nat.sub a1 b0) (Nat.add a1 b1))) 0 A B D x0 x1 else true) &&
    ((bif Nat.ble (Nat.sub a0 b1) x1 && Nat.ble x0 (Nat.add a1 b1) then
      branch (mulU M (Nat.add a1 b1)) M A B D x0 x1 else true) &&
    (bif Nat.ble (Nat.add a0 b0) x1 then branch 0 (Nat.mul 2 M) A B D x0 x1 else true))

/-- **Soundness of the check.** -/
theorem leafS_sound {F : ℕ → ℕ} {rU rL c d C b0 b1 a0 a1 x0 x1 : ℕ}
    (hck : leafS F rU rL c d C b0 b1 a0 a1 x0 x1 = true) {b a x ω q r s2 : ℝ}
    (hb : re b0 ≤ b) (hb' : b ≤ re b1) (ha : re a0 ≤ a) (ha' : a ≤ re a1) (hba : b ≤ a) (hx : re x0 ≤ x)
    (hx' : x ≤ re x1) {f : ℝ → ℝ} (mf : AntitoneOn f (Set.Ici 0)) (f0 : ∀ t, 0 ≤ f t)
    (hF : ∀ t, f (re t) ≤ re (F t)) (hr : re rL ≤ r) (hr' : r ≤ re rU) (_hr1 : r ≤ 1) (hs2 : s2 = 1 - r)
    (hq : 1 - 0.7 * (b * (1 + r)) ≤ q) (hq0 : 0 ≤ q) (hC : 1 + Real.cos (ω * x) ≤ re C) :
    f 0 * (max x (a - b) + max x (a + b)) - 1
      + 9 / 10 * (2 * (max (x - (a - b)) 0 * f (x - (a - b)) + max (x - (a + b)) 0 * f (x - (a + b))) - q)
      + re d * Real.cos (ω * x) - re c * (x ^ 2 - s2) ≤ 0 := by
  have hS : re 1048576 = 1 := re_SC
  have h00 : re 0 = 0 := by simp [re]
  have hx00 := re_nonneg x0
  have hxn : 0 ≤ x := hx00.trans hx
  have hbn : 0 ≤ b := (re_nonneg b0).trans hb
  have hrn : 0 ≤ r := (re_nonneg rL).trans hr
  -- `f` on boxes
  have hM : f 0 ≤ re (F 0) := h00 ▸ hF 0
  have hf : ∀ (t : ℕ) (y : ℝ), re t ≤ y → f y ≤ re (mn (F 0) (F t)) := fun t y hty => by
    have hy : 0 ≤ y := (re_nonneg t).trans hty
    rw [re_mn]
    exact le_min ((mf (Set.mem_Ici.2 le_rfl) hy hy).trans hM) ((mf (re_nonneg t) hy hty).trans (hF t))
  have hpart : ∀ (y0 y1 : ℕ) (y : ℝ), re y0 ≤ max y 0 → max y 0 ≤ re y1 →
      2 * (max y 0 * f y) ≤ re (partS F (F 0) y0 y1) := by
    intro y0 y1 y hy0 hy1
    rw [partS]
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_right hy, zero_mul, mul_zero]; exact re_nonneg _
    · rw [max_eq_left hy.le] at hy0 hy1 ⊢
      have hy1' : 0 < y1 := Nat.pos_of_ne_zero fun h' => by subst h'; linarith
      have : Nat.ble y1 0 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      rw [this, Bool.cond_false, re_two_mul]
      have h3 := mul_le_mul hy1 (hf y0 y hy0) (f0 y) (re_nonneg y1)
      linarith [re_mulU y1 (mn (F 0) (F y0))]
  have u1 : a - b ≤ re (Nat.sub a1 b0) := by have := re_sub_le a1 b0; linarith
  have u0 : re (Nat.sub a0 b1) ≤ a - b := by rw [re_sub_eq]; exact max_le (by linarith) (by linarith)
  have v1 : re (Nat.add a1 b1) = re a1 + re b1 := re_add _ _
  have v0 : re (Nat.add a0 b0) = re a0 + re b0 := re_add _ _
  have p1 := hpart (Nat.sub x0 (Nat.sub a1 b0)) (Nat.sub x1 (Nat.sub a0 b1)) (x - (a - b))
    (by rw [re_sub_eq]; exact max_le_max (by linarith) le_rfl)
    (by rw [re_sub_eq]; exact max_le_max (by linarith) le_rfl)
  have p2 := hpart (Nat.sub x0 (Nat.add a1 b1)) (Nat.sub x1 (Nat.add a0 b0)) (x - (a + b))
    (by rw [re_sub_eq, v1]; exact max_le_max (by linarith) le_rfl)
    (by rw [re_sub_eq, v0]; exact max_le_max (by linarith) le_rfl)
  rw [leafS, leafS.leafS', leafS.leafS'', Bool.and_eq_true, Bool.and_eq_true] at hck
  obtain ⟨c1, c2, c3⟩ := hck
  set P1 := partS F (F 0) (Nat.sub x0 (Nat.sub a1 b0)) (Nat.sub x1 (Nat.sub a0 b1)) with hP1
  set P2 := partS F (F 0) (Nat.sub x0 (Nat.add a1 b1)) (Nat.sub x1 (Nat.add a0 b0)) with hP2
  set X2 := Nat.add (Nat.div (mulU (Nat.add x0 x1) (Nat.add x0 x1)) 4) 1 with hX2
  set A := Nat.add (Nat.add (Nat.add (mulU 943719 (Nat.add P1 P2)) (mulU d C))
    (mulU c (Nat.sub 1048576 rL))) (mulU c X2) with hA
  set Q := Nat.sub 1048576 (mulU 734004 (mulU b1 (Nat.add 1048576 rU))) with hQ
  set B := Nat.add (Nat.add 1048576 (mulL 943718 Q)) d with hB
  have hcn := re_nonneg c
  have hdn := re_nonneg d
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
  have hA' : 9 / 10 * (2 * (max (x - (a - b)) 0 * f (x - (a - b)) + max (x - (a + b)) 0 * f (x - (a + b))))
      + re d * (1 + Real.cos (ω * x)) + re c * s2 + re c * re X2 ≤ re A := by
    have hA2 : re A = re (mulU 943719 (Nat.add P1 P2)) + re (mulU d C) + re (mulU c (Nat.sub 1048576 rL))
        + re (mulU c X2) := by simp only [hA, re_add]
    rw [hA2]
    have a1' := re_mulU 943719 (Nat.add P1 P2)
    simp only [re_add] at a1'
    have a2' : (9 : ℝ) / 10 ≤ re 943719 := by norm_num [re]
    have a3' := mul_le_mul_of_nonneg_right a2' (add_nonneg (re_nonneg P1) (re_nonneg P2))
    have a4' := (mul_le_mul_of_nonneg_left hC hdn).trans (re_mulU d C)
    have a5' : s2 ≤ re (Nat.sub 1048576 rL) := by
      have := re_sub_le 1048576 rL
      rw [hS] at this
      linarith
    have a6' := (mul_le_mul_of_nonneg_left a5' hcn).trans (re_mulU c (Nat.sub 1048576 rL))
    have a7' := re_mulU c X2
    linarith
  have hB' : re B ≤ 1 + 9 / 10 * q + re d := by
    have hB2 : re B = 1 + re (mulL 943718 Q) + re d := by simp only [hB, re_add, hS]
    rw [hB2]
    have b1' := re_mulL 943718 Q
    have b2 : re 943718 ≤ (9 : ℝ) / 10 := by norm_num [re]
    have b3 : re Q ≤ q := by
      rw [hQ, re_sub_eq, hS]
      refine max_le ?_ hq0
      have h1 := re_mulU 734004 (mulU b1 (Nat.add 1048576 rU))
      have h2 := re_mulU b1 (Nat.add 1048576 rU)
      simp only [re_add, hS] at h2
      have h3 : (0.7 : ℝ) ≤ re 734004 := by norm_num [re]
      have h4 : b * (1 + r) ≤ re b1 * (1 + re rU) :=
        mul_le_mul hb' (by linarith) (by linarith) (re_nonneg _)
      have h5 := mul_le_mul h3 (h4.trans h2) (mul_nonneg hbn (by linarith)) (re_nonneg _)
      linarith
    have b4 := mul_le_mul b2 b3 (re_nonneg Q) (by norm_num)
    linarith
  have hD : re (mulL c (Nat.add x0 x1)) ≤ re c * (re x0 + re x1) := by
    have := re_mulL c (Nat.add x0 x1)
    simpa only [re_add] using this
  have fin : ∀ (base p : ℕ) (r P : ℝ), branch base p A B (mulL c (Nat.add x0 x1)) x0 x1 = true → r ≤ re base →
      P ≤ re p → r + P * x - 1 + 9 / 10 * (2 * (max (x - (a - b)) 0 * f (x - (a - b))
        + max (x - (a + b)) 0 * f (x - (a + b))) - q) + re d * Real.cos (ω * x) - re c * (x ^ 2 - s2) ≤ 0 := by
    intro base p r P hbr hr hP
    have h1 := branch_sound hbr hcn hr hP hD hx hx' hX
    have h2 : re c * (x ^ 2 - s2) = re c * x ^ 2 - re c * s2 := by ring
    linarith
  have hf00 := f0 0
  rcases le_total x (a - b) with i1 | i1
  · have h1 : Nat.ble x0 (Nat.sub a1 b0) = true := by rw [Nat.ble_eq, ← re_mono_iff]; linarith
    rw [h1, Bool.cond_true] at c1
    rw [max_eq_right i1, max_eq_right (by linarith)]
    have h2 := re_mulU (F 0) (Nat.add (Nat.sub a1 b0) (Nat.add a1 b1))
    simp only [re_add] at h2
    have h3 := mul_le_mul hM (show a - b + (a + b) ≤ re (Nat.sub a1 b0) + (re a1 + re b1) by linarith)
      (by linarith) (re_nonneg _)
    have := fin _ 0 (f 0 * (a - b + (a + b))) 0 c1 (by linarith) (re_nonneg _)
    simpa using this
  rcases le_total x (a + b) with i2 | i2
  · have h1 : (Nat.ble (Nat.sub a0 b1) x1 && Nat.ble x0 (Nat.add a1 b1)) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, ← re_mono_iff, ← re_mono_iff, v1]
      constructor <;> linarith
    rw [h1, Bool.cond_true] at c2
    rw [max_eq_left i1, max_eq_right i2]
    have h2 := re_mulU (F 0) (Nat.add a1 b1)
    rw [v1] at h2
    have h3 := mul_le_mul hM (show a + b ≤ re a1 + re b1 by linarith) (by linarith) (re_nonneg _)
    have := fin _ (F 0) (f 0 * (a + b)) (f 0) c2 (by linarith) hM
    have e : f 0 * (x + (a + b)) = f 0 * (a + b) + f 0 * x := by ring
    rw [e]; exact this
  · have h1 : Nat.ble (Nat.add a0 b0) x1 = true := by
      rw [Nat.ble_eq, ← re_mono_iff, v0]; linarith
    rw [h1, Bool.cond_true] at c3
    rw [max_eq_left i1, max_eq_left i2]
    have := fin 0 (Nat.mul 2 (F 0)) 0 (2 * f 0) c3 (re_nonneg _) (by rw [re_two_mul]; linarith)
    have e : f 0 * (x + x) = 0 + 2 * f 0 * x := by ring
    rw [e]; exact this

end Shepp.Eval
