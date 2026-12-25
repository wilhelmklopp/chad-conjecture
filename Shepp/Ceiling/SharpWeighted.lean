import Shepp.Ceiling.SharpSplit
import Shepp.Ceiling.SharpStein

/-!
# The swap argument with a weight

The exchangeable pair is applied to `g (Y) * ψ` with the weight `ψ = 1 - q + 2 q²`, where `1 + q` is the
main part of the conditional variance `Q` of a swap. Since `(1 + q) ψ ≥ 1` for `q ≥ -1/2`, the variance `Q`
disappears, and the losses are of second order in the largest entry.
-/

open MeasureTheory Finset

namespace Shepp.Swap

variable {m : ℕ}

local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp)

/-- The difference of the entries at the places `s`, `s + 1`. -/
noncomputable def df (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (s : Fin m) : ℝ :=
  x (τ s) - x (τ (nx s))

/-- The bilinear form of the swap chain, with `Y` in the first place. -/
noncomputable def Gam (x : Fin m → ℝ) (F : Equiv.Perm (Fin m) → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ :=
  3 / (2 * (m : ℝ)) * ∑ s, cf s * (df x τ s * (F (τ * Equiv.swap s (nx s)) - F τ))

lemma df_swap (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (s : Fin m) :
    df x (τ * Equiv.swap s (nx s)) s = -df x τ s := by
  unfold df
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

lemma swap_twice (τ : Equiv.Perm (Fin m)) (s : Fin m) :
    τ * Equiv.swap s (nx s) * Equiv.swap s (nx s) = τ := by
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Changing the variable `τ ↦ τ * swap`. -/
lemma sum_swap (x : Fin m → ℝ) (s : Fin m) (H : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℝ) :
    ∑ τ, df x τ s * H τ (τ * Equiv.swap s (nx s))
      = -∑ τ, df x τ s * H (τ * Equiv.swap s (nx s)) τ := by
  rw [← sum_mul_right (fun τ => df x τ s * H τ (τ * Equiv.swap s (nx s))) (Equiv.swap s (nx s)),
    ← sum_neg_distrib]
  refine sum_congr rfl fun τ _ => ?_
  rw [df_swap, swap_twice]; ring

lemma sum_Gam (x : Fin m → ℝ) (F : Equiv.Perm (Fin m) → ℝ) :
    ∑ τ, Gam x F τ = 3 / (2 * (m : ℝ)) * ∑ s, cf s *
      ∑ τ, df x τ s * (F (τ * Equiv.swap s (nx s)) - F τ) := by
  unfold Gam
  rw [← mul_sum, sum_comm]
  simp only [mul_sum]

/-- Integration by parts. -/
lemma ibp (hm : 1 ≤ m) (x : Fin m → ℝ) (F : Equiv.Perm (Fin m) → ℝ) :
    ∑ τ, Gam x F τ = 3 * (1 + 1 / (m : ℝ)) * ∑ τ, Yv x τ * F τ := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sum_Gam]
  have h1 : ∀ s : Fin m, ∑ τ, df x τ s * (F (τ * Equiv.swap s (nx s)) - F τ)
      = -2 * ∑ τ, df x τ s * F τ := by
    intro s
    have h := sum_swap x s fun _ ρ => F ρ
    simp only [mul_sub, sum_sub_distrib]
    rw [h]; ring
  have h2 : ∑ s : Fin m, cf s * (-2 * ∑ τ, df x τ s * F τ)
      = -2 * ∑ τ, F τ * ∑ s : Fin m, cf s * df x τ s := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun τ _ => sum_congr rfl fun s _ => by ring
  rw [sum_congr rfl fun s _ => by rw [h1 s], h2]
  have h3 : ∀ τ, ∑ s : Fin m, cf s * df x τ s = -((m : ℝ) + 1) * Yv x τ := fun τ => by
    rw [← neg_Yv]; exact sum_cf_diff fun t => x (τ t)
  simp only [h3]
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun τ _ => by fsr

/-- The product rule. -/
lemma sum_Gam_mul (x : Fin m → ℝ) (F H : Equiv.Perm (Fin m) → ℝ) :
    ∑ τ, Gam x (fun τ => F τ * H τ) τ = ∑ τ, H τ * Gam x F τ + ∑ τ, F τ * Gam x H τ := by
  have e : ∀ F H : Equiv.Perm (Fin m) → ℝ, ∑ τ, H τ * Gam x F τ
      = 3 / (2 * (m : ℝ)) * ∑ s, cf s *
          ∑ τ, df x τ s * ((F (τ * Equiv.swap s (nx s)) - F τ) * H τ) := by
    intro F H
    unfold Gam
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun τ _ => by ring
  rw [sum_Gam, e F H, e H F, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_add]
  congr 1
  have h := sum_swap x s fun τ ρ => F ρ * (H ρ - H τ)
  have h1 : ∑ τ, df x τ s * (F (τ * Equiv.swap s (nx s)) * H (τ * Equiv.swap s (nx s)) - F τ * H τ)
      = ∑ τ, df x τ s * ((F (τ * Equiv.swap s (nx s)) - F τ) * H τ)
        + ∑ τ, df x τ s * (F (τ * Equiv.swap s (nx s)) * (H (τ * Equiv.swap s (nx s)) - H τ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun τ _ => by ring
  rw [h1, h]
  congr 1
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun τ _ => by ring

lemma Yv_step (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (s : Fin m) :
    Yv x (τ * Equiv.swap s (nx s)) - Yv x τ = 2 / ((m : ℝ) + 1) * df x τ s := Yv_nx x τ s

/-- The conditional variance, with mean `1`. -/
noncomputable def Qn (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ :=
  3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ

lemma Qc_eq (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : Qc x τ = ∑ s, cf s * df x τ s ^ 2 := rfl

lemma Qn_nonneg (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : 0 ≤ Qn x τ := by
  unfold Qn
  rw [Qc_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun s _ => mul_nonneg (cf_nonneg s) (sq_nonneg _))

lemma Qn_eq (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : Qn x τ = 1 + qv x τ + nv x τ := by
  unfold Qn nv; ring

lemma abs_df_le {x : Fin m → ℝ} {A : ℝ} (hA : ∀ j, |x j| ≤ A) (τ : Equiv.Perm (Fin m)) (s : Fin m) :
    |df x τ s| ≤ 2 * A := by
  obtain ⟨a1, a2⟩ := abs_le.mp (hA (τ s))
  obtain ⟨b1, b2⟩ := abs_le.mp (hA (τ (nx s)))
  exact abs_le.mpr ⟨by unfold df; linarith, by unfold df; linarith⟩

/-- The form for a clamped `Y`. -/
lemma Gam_clamp {x : Fin m → ℝ} {A ℓ : ℝ} (hA0 : 0 ≤ A) (hA : ∀ j, |x j| ≤ A)
    (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1) (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0)
    (τ : Equiv.Perm (Fin m)) :
    I (Yv x τ) * Qn x τ ≤ Gam x (fun τ => clamp (ℓ + 4 * A / ((m : ℝ) + 1)) (Yv x τ)) τ := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp [Qn, Gam]
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  set L := ℓ + 4 * A / ((m : ℝ) + 1) with hL
  have hδ : 0 ≤ 4 * A / ((m : ℝ) + 1) := by positivity
  have key : ∀ s : Fin m, I (Yv x τ) * (2 / ((m : ℝ) + 1)) * df x τ s ^ 2
      ≤ df x τ s * (clamp L (Yv x (τ * Equiv.swap s (nx s))) - clamp L (Yv x τ)) := by
    intro s
    have h1 := Yv_step x τ s
    have h2 := abs_df_le hA τ s
    by_cases hy : |Yv x τ| < ℓ
    · have hy' := abs_lt.mp hy
      have h3 : |2 / ((m : ℝ) + 1) * df x τ s| ≤ 4 * A / ((m : ℝ) + 1) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((m : ℝ) + 1))]
        calc 2 / ((m : ℝ) + 1) * |df x τ s| ≤ 2 / ((m : ℝ) + 1) * (2 * A) := by gcongr
          _ = _ := by ring
      have h3' := abs_le.mp h3
      rw [hI1 _ hy, clamp_eq (by linarith) (by linarith), clamp_eq (by linarith) (by linarith), h1]
      exact le_of_eq (by ring)
    · rw [hI0 _ hy]
      rcases le_total 0 (df x τ s) with h | h
      · have : 0 ≤ 2 / ((m : ℝ) + 1) * df x τ s := by positivity
        have := clamp_mono L (show Yv x τ ≤ Yv x (τ * Equiv.swap s (nx s)) by linarith)
        have := mul_nonneg h (sub_nonneg.2 this)
        linarith
      · have : 2 / ((m : ℝ) + 1) * df x τ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        have := clamp_mono L (show Yv x (τ * Equiv.swap s (nx s)) ≤ Yv x τ by linarith)
        have := mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 this)
        linarith
  have e : I (Yv x τ) * Qn x τ
      = 3 / (2 * (m : ℝ)) * ∑ s, cf s * (I (Yv x τ) * (2 / ((m : ℝ) + 1)) * df x τ s ^ 2) := by
    unfold Qn
    rw [Qc_eq, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun s _ => by fsr
  rw [e]
  unfold Gam
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (key s)
    (cf_nonneg s)) (by positivity)

/-- The form for a smooth function of `Y`. -/
lemma Gam_smooth {x : Fin m → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ j, |x j| ≤ A)
    (τ : Equiv.Perm (Fin m)) :
    |Gam x (fun τ => Stein.G (Yv x τ)) τ - Stein.G' (Yv x τ) * Qn x τ|
      ≤ 4 * A / ((m : ℝ) + 1) * Qn x τ := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp [Qn, Gam]
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : Stein.G' (Yv x τ) * Qn x τ = 3 / (2 * (m : ℝ))
      * ∑ s, cf s * (df x τ s * (Stein.G' (Yv x τ) * (2 / ((m : ℝ) + 1) * df x τ s))) := by
    unfold Qn
    rw [Qc_eq, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun s _ => by fsr
  have e2 : 4 * A / ((m : ℝ) + 1) * Qn x τ = 3 / (2 * (m : ℝ))
      * ∑ s, cf s * (2 * A * (2 / ((m : ℝ) + 1) * df x τ s) ^ 2) := by
    unfold Qn
    rw [Qc_eq, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun s _ => by fsr
  rw [e1, e2]
  unfold Gam
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * (m : ℝ)))]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_))
    (by positivity)
  have h1 := Yv_step x τ s
  have h2 := Stein.G_taylor (Yv x τ) (Yv x (τ * Equiv.swap s (nx s)))
  rw [h1] at h2
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (cf_nonneg s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_df_le hA τ s) h2 (abs_nonneg _) (by positivity))
    (cf_nonneg s)

/-! ### The form for `qv` -/

lemma sum_mul_swap' (f g : Fin m → ℝ) (a b : Fin m) :
    ∑ t, f t * g (Equiv.swap a b t) - ∑ t, f t * g t = (f a - f b) * (g b - g a) :=
  sum_mul_swap f g a b

lemma av_step (hm : 1 ≤ m) (s : Fin m) (hs : (s : ℕ) + 1 < m) :
    av s - av (nx s) = -(6 / ((m : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) - 2 - 2 * ((s : ℕ) : ℝ))) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  rw [nx_of_lt hs]
  unfold av
  push_cast
  fsr

lemma qv_step (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (s : Fin m) :
    cf s * (qv x (τ * Equiv.swap s (nx s)) - qv x τ)
      = cf s * (6 / ((m : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) - 2 - 2 * ((s : ℕ) : ℝ))
          * (df x τ s * (x (τ s) + x (τ (nx s))))) := by
  by_cases hs : (s : ℕ) + 1 < m
  swap
  · rw [cf_of_not_lt hs]; simp
  congr 1
  have h := sum_mul_swap (fun t => av t) (fun t => x (τ t) ^ 2) s (nx s)
  have e : qv x (τ * Equiv.swap s (nx s)) - qv x τ
      = (av s - av (nx s)) * (x (τ (nx s)) ^ 2 - x (τ s) ^ 2) := by
    rw [← h]; unfold qv
    simp only [Equiv.Perm.mul_apply]
    ring
  rw [e, av_step (by omega) s hs]
  unfold df; ring

/-- The coefficients in the form for `qv`. -/
noncomputable def kk (s : Fin m) : ℝ := cf s * ((m : ℝ) - 2 - 2 * ((s : ℕ) : ℝ))

lemma Gam_qv (hm : 1 ≤ m) (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    Gam x (qv x) τ = 9 / ((m : ℝ) ^ 2 * ((m : ℝ) + 1))
      * ∑ s, kk s * ((x (τ s) - x (τ (nx s))) ^ 2 * (x (τ s) + x (τ (nx s)))) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  unfold Gam
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have e : cf s * (df x τ s * (qv x (τ * Equiv.swap s (nx s)) - qv x τ))
      = df x τ s * (cf s * (qv x (τ * Equiv.swap s (nx s)) - qv x τ)) := by ring
  rw [e, qv_step]
  unfold kk df
  fsr

lemma sum_kk (hm : 1 ≤ m) : ∑ s : Fin m, kk s = 0 := by
  have h : ∀ (M : ℝ) (k : ℕ), ∑ s ∈ range k, ((s : ℝ) + 1) * (M - 1 - s) * (M - 2 - 2 * s)
      = k * (k + 1) * (M - k) * (M - k - 1) / 2 := by
    intro M k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold kk cf
  rw [Fin.sum_univ_eq_sum_range
    (fun s : ℕ => ((s : ℝ) + 1) * ((m : ℝ) - 1 - s) * ((m : ℝ) - 2 - 2 * s)) m, h]
  ring

lemma sum_kk_sq (hm : 2 ≤ m) : ∑ s : Fin m, kk s ^ 2 ≤ (m : ℝ) ^ 7 / 210 := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h : ∀ (M : ℝ) (k : ℕ), ∑ s ∈ range k, (((s : ℝ) + 1) * (M - 1 - s) * (M - 2 - 2 * s)) ^ 2
      = k * (k + 1) * (70 * M ^ 4 * k + 35 * M ^ 4 - 315 * M ^ 3 * k ^ 2 - 315 * M ^ 3 * k
        + 546 * M ^ 2 * k ^ 3 + 819 * M ^ 2 * k ^ 2 + 91 * M ^ 2 * k - 91 * M ^ 2 - 420 * M * k ^ 4
        - 840 * M * k ^ 3 - 210 * M * k ^ 2 + 210 * M * k + 120 * k ^ 5 + 300 * k ^ 4 + 120 * k ^ 3
        - 120 * k ^ 2 - 20 * k + 20) / 210 := by
    intro M k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold kk cf
  rw [Fin.sum_univ_eq_sum_range
    (fun s : ℕ => (((s : ℝ) + 1) * ((m : ℝ) - 1 - s) * ((m : ℝ) - 2 - 2 * s)) ^ 2) m, h]
  have : 0 ≤ (m : ℝ) * (21 * (m : ℝ) ^ 2 - 20) := mul_nonneg (by linarith) (by nlinarith)
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  linarith

section

variable {x : Fin m → ℝ} {A : ℝ}

/-- Cauchy–Schwarz for means over permutations. -/
lemma cauchy (f g : Equiv.Perm (Fin m) → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ τ, f τ ^ 2 ≤ m.factorial * a ^ 2) (hg : ∑ τ, g τ ^ 2 ≤ m.factorial * b ^ 2) :
    ∑ τ, |f τ * g τ| ≤ m.factorial * (a * b) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun τ => |f τ|) fun τ => |g τ|
  simp only [sq_abs, ← abs_mul] at h
  have h0 : 0 ≤ ∑ τ, g τ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity) two_ne_zero).1 ?_
  refine h.trans ((mul_le_mul hf hg h0 (by positivity)).trans (le_of_eq (by ring)))

lemma Gam_qv_second (hx2 : ∑ j, x j ^ 2 = 1) (hx0 : ∑ j, x j = 0) (hA0 : 0 ≤ A)
    (hA : ∀ j, |x j| ≤ A) (hm : 4 ≤ m) :
    ∑ τ, Gam x (qv x) τ ^ 2 ≤ m.factorial * (2152 / 1000 * A ^ 2) ^ 2 := by
  have hM : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have q1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  simp only [Gam_qv (by omega : 1 ≤ m), mul_pow]
  rw [← mul_sum]
  have hb : ∀ a b : Fin m, a ≠ b → ∑ τ : Equiv.Perm (Fin m),
      ((x (τ a) - x (τ b)) ^ 2 * (x (τ a) + x (τ b))) ^ 2
        ≤ A ^ 4 * (2 * m.factorial / ((m : ℝ) - 1)) := by
    intro a b hab
    have h1 := sum_u_pair hx0 hx2 hab
    have h2 : ∑ τ : Equiv.Perm (Fin m), u x τ a b = 2 * m.factorial / ((m : ℝ) - 1) := by
      rw [eq_div_iff q1.ne']; linarith
    rw [← h2, mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have h3 : (x (τ a) ^ 2 - x (τ b) ^ 2) ^ 2 ≤ A ^ 4 := by
      have ha : x (τ a) ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.mp (hA _)).1 (abs_le.mp (hA _)).2
      have hb : x (τ b) ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.mp (hA _)).1 (abs_le.mp (hA _)).2
      have e : A ^ 4 = (A ^ 2) ^ 2 := by ring
      rw [e]
      exact sq_le_sq' (by nlinarith [sq_nonneg (x (τ a))]) (by nlinarith [sq_nonneg (x (τ b))])
    have e : ((x (τ a) - x (τ b)) ^ 2 * (x (τ a) + x (τ b))) ^ 2
        = (x (τ a) ^ 2 - x (τ b) ^ 2) ^ 2 * u x τ a b := by unfold u; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (u_nonneg _ _ _ _)
  have h := pairstat_le hm x (fun y z => (y - z) ^ 2 * (y + z)) kk
    (fun s hs => by unfold kk; rw [cf_of_not_lt hs, zero_mul]) (sum_kk (by omega)) hb
  have h2 : 6 * (A ^ 4 * (2 * m.factorial / ((m : ℝ) - 1))) * ∑ s : Fin m, kk s ^ 2
      ≤ 6 * (A ^ 4 * (2 * m.factorial / ((m : ℝ) - 1))) * ((m : ℝ) ^ 7 / 210) :=
    mul_le_mul_of_nonneg_left (sum_kk_sq (by omega)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (h.trans h2) (sq_nonneg _)).trans ?_
  have e : (9 / ((m : ℝ) ^ 2 * ((m : ℝ) + 1))) ^ 2
        * (6 * (A ^ 4 * (2 * m.factorial / ((m : ℝ) - 1))) * ((m : ℝ) ^ 7 / 210))
      = m.factorial * A ^ 4 * (162 / 35 * ((m : ℝ) ^ 3 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) - 1)))) := by
    have n1 : (m : ℝ) ≠ 0 := by linarith
    have n2 := q1.ne'
    fsr
  rw [e]
  have h3 : (m : ℝ) ^ 3 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h4 : 0 ≤ (m.factorial : ℝ) * A ^ 4 := by positivity
  nlinarith

/-- The weight minus one. -/
noncomputable def chi (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ := -qv x τ + 2 * qv x τ ^ 2

lemma Gam_chi (hA0 : 0 ≤ A) (hA : ∀ j, |x j| ≤ A) (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    |Gam x (chi x) τ| ≤ |(4 * qv x τ - 1) * Gam x (qv x) τ| + 288 * A ^ 3 / ((m : ℝ) + 1) * Qn x τ := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : Gam x (chi x) τ = (4 * qv x τ - 1) * Gam x (qv x) τ + 3 / (2 * (m : ℝ))
      * ∑ s, cf s * (df x τ s * (2 * (qv x (τ * Equiv.swap s (nx s)) - qv x τ) ^ 2)) := by
    unfold Gam chi
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have e2 : 288 * A ^ 3 / ((m : ℝ) + 1) * Qn x τ = 3 / (2 * (m : ℝ))
      * ∑ s, cf s * (2 * A * (2 * (12 * A / ((m : ℝ) + 1) * |df x τ s|) ^ 2)) := by
    unfold Qn
    rw [Qc_eq, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have : df x τ s ^ 2 = |df x τ s| ^ 2 := (sq_abs _).symm
    rw [this]
    fsr
    try norm_num
  have h : |3 / (2 * (m : ℝ))
      * ∑ s, cf s * (df x τ s * (2 * (qv x (τ * Equiv.swap s (nx s)) - qv x τ) ^ 2))|
      ≤ 288 * A ^ 3 / ((m : ℝ) + 1) * Qn x τ := by
    rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * (m : ℝ)))]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_))
      (by positivity)
    by_cases hs : (s : ℕ) + 1 < m
    swap
    · rw [cf_of_not_lt hs]; simp
    have hcf : cf s ≠ 0 := by
      unfold cf
      have : ((s : ℕ) : ℝ) + 1 + 1 ≤ m := by exact_mod_cast hs
      exact mul_ne_zero (by positivity) (by linarith)
    have h1 := mul_left_cancel₀ hcf (qv_step x τ s)
    have h2 : |qv x (τ * Equiv.swap s (nx s)) - qv x τ| ≤ 12 * A / ((m : ℝ) + 1) * |df x τ s| := by
      rw [h1, abs_mul]
      have h3 : |6 / ((m : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) - 2 - 2 * ((s : ℕ) : ℝ))|
          ≤ 6 / ((m : ℝ) + 1) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 / ((m : ℝ) * ((m : ℝ) + 1)))]
        have h4 : |(m : ℝ) - 2 - 2 * ((s : ℕ) : ℝ)| ≤ m := by
          have h5 : ((s : ℕ) : ℝ) + 1 + 1 ≤ m := by exact_mod_cast hs
          have h6 : (0 : ℝ) ≤ ((s : ℕ) : ℝ) := Nat.cast_nonneg _
          exact abs_le.2 ⟨by linarith, by linarith⟩
        calc _ ≤ 6 / ((m : ℝ) * ((m : ℝ) + 1)) * m := by gcongr
          _ = _ := by fsr
      have h7 : |x (τ s) + x (τ (nx s))| ≤ 2 * A := by
        refine (abs_add_le _ _).trans ?_
        linarith [hA (τ s), hA (τ (nx s))]
      have h8 : |df x τ s * (x (τ s) + x (τ (nx s)))| ≤ |df x τ s| * (2 * A) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
      calc _ ≤ 6 / ((m : ℝ) + 1) * (|df x τ s| * (2 * A)) :=
            mul_le_mul h3 h8 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg (cf_nonneg s), abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_pow]
    gcongr
    · exact cf_nonneg s
    · exact abs_df_le hA τ s
  rw [e1]
  exact (abs_add_le _ _).trans (by linarith)

lemma sum_Qn (hx2 : ∑ j, x j ^ 2 = 1) (hx0 : ∑ j, x j = 0) (hm : 2 ≤ m) :
    ∑ τ, Qn x τ = m.factorial := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Qn
  rw [← mul_sum, sum_Qc hx0 hx2 hm]
  have : (m : ℝ) ≠ 0 := by linarith
  fsr

/-- The mean of the absolute value of the form for the weight. -/
lemma sum_Gam_chi (hx2 : ∑ j, x j ^ 2 = 1) (hx0 : ∑ j, x j = 0) (hA0 : 0 ≤ A)
    (hA : ∀ j, |x j| ≤ A) (hm : 4 ≤ m) {s : ℝ} (hs0 : 0 ≤ s) (hs : 1 + 16 / 5 * A ^ 2 ≤ s ^ 2) :
    ∑ τ, |Gam x (chi x) τ| ≤ m.factorial
      * (2152 / 1000 * A ^ 2 * s + 288 * A ^ 3 / ((m : ℝ) + 1)) := by
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  refine (sum_le_sum fun τ _ => Gam_chi hA0 hA (by omega) τ).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_Qn hx2 hx0 (by omega)]
  have h1 : ∑ τ, (4 * qv x τ - 1) ^ 2 ≤ m.factorial * s ^ 2 := by
    have e : ∀ τ, (4 * qv x τ - 1) ^ 2 = 16 * qv x τ ^ 2 - 8 * qv x τ + 1 := fun τ => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [qv_mean hx2 (by omega), sum_perm_one]
    have := qv_second hx2 hA (by omega)
    nlinarith
  have h2 := cauchy (fun τ => 4 * qv x τ - 1) (Gam x (qv x)) hs0 (by positivity) h1
    (Gam_qv_second hx2 hx0 hA0 hA hm)
  linarith

/-- The loss from the weight. -/
noncomputable def lossT (m : ℕ) (A s : ℝ) : ℝ :=
  4607 / 10000 * (6 / 5 * (1 + 2 / (m : ℝ)) * A ^ 2 + 23 / 5 * (A / √(m : ℝ)) + 3 / 2 * (A / (m : ℝ)))
    + 36 * A / ((m : ℝ) + 1) + 2 * (2152 / 1000 * A ^ 2 * s + 288 * A ^ 3 / ((m : ℝ) + 1))

set_option maxHeartbeats 1600000 in
lemma sum_abs_chi (hx2 : ∑ j, x j ^ 2 = 1) (hx0 : ∑ j, x j = 0) (hA0 : 0 ≤ A)
    (hA : ∀ j, |x j| ≤ A) (hA1 : A ^ 2 ≤ 1 / 2) (hm : 64 ≤ m) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : 1 + 16 / 5 * A ^ 2 ≤ s ^ 2) :
    3 * (1 + 1 / (m : ℝ)) * ∑ τ, |Yv x τ| * chi x τ + ∑ τ, |Gam x (chi x) τ|
      ≤ m.factorial * lossT m A s := by
  have hM : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hc0 := Stein.c0_pos
  have hc1 := Stein.c0_le
  set c := Stein.c0 with hc
  have hg := sum_Gam_chi hx2 hx0 hA0 hA (by omega) hs0 hs
  set g := 2152 / 1000 * A ^ 2 * s + 288 * A ^ 3 / ((m : ℝ) + 1) with hgdef
  have hq2 := qv_second hx2 hA (by omega)
  have hqm := qv_mean hx2 hm1 (x := x)
  have hV : ∑ j, x j ^ 4 ≤ 1 / 2 := by
    refine le_trans ?_ hA1
    calc ∑ j, x j ^ 4 ≤ ∑ j, A ^ 2 * x j ^ 2 := sum_le_sum fun j _ => by
          have : x j ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.mp (hA j)).1 (abs_le.mp (hA j)).2
          nlinarith [mul_nonneg (sub_nonneg.mpr this) (sq_nonneg (x j))]
      _ = A ^ 2 := by rw [← mul_sum, hx2, mul_one]
  have hn2 := nv_second hx0 hx2 hm hV
  have hqb := qv_bounds (x := x) hx2 hm1
  have hinv : 1 / (m : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hM
  have hinv0 : 0 < 1 / (m : ℝ) := by positivity
  have hq1 : ∀ τ, |qv x τ| ≤ 1 := fun τ => abs_le.2 ⟨by linarith [(hqb τ).1], by linarith [(hqb τ).2]⟩
  have hchi : ∀ τ, |chi x τ| ≤ 3 * |qv x τ| := by
    intro τ
    have h1 := hq1 τ
    unfold chi
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (qv x τ)]
  -- integration by parts with the solution of Stein's equation
  have h1 := ibp hm1 x fun τ => Stein.G (Yv x τ) * chi x τ
  rw [sum_Gam_mul x (fun τ => Stein.G (Yv x τ)) (chi x)] at h1
  have h2 : ∀ τ, 3 * (1 + 1 / (m : ℝ)) * (|Yv x τ| * chi x τ)
      = 3 * (1 + 1 / (m : ℝ)) * c * chi x τ
        + 3 * (3 * (1 + 1 / (m : ℝ)) * (Yv x τ * (Stein.G (Yv x τ) * chi x τ)))
        - 3 * (1 + 1 / (m : ℝ)) * (Stein.G' (Yv x τ) * chi x τ) := by
    intro τ
    have := Stein.G_ode (Yv x τ)
    linear_combination (-(3 * (1 + 1 / (m : ℝ)) * chi x τ)) * this
  have h3 : 3 * (1 + 1 / (m : ℝ)) * ∑ τ, |Yv x τ| * chi x τ
      = 3 * (1 + 1 / (m : ℝ)) * c * ∑ τ, chi x τ
        + 3 * (∑ τ, chi x τ * Gam x (fun τ => Stein.G (Yv x τ)) τ
          + ∑ τ, Stein.G (Yv x τ) * Gam x (chi x) τ)
        - 3 * (1 + 1 / (m : ℝ)) * ∑ τ, Stein.G' (Yv x τ) * chi x τ := by
    rw [h1, mul_sum, sum_congr rfl fun τ _ => h2 τ, sum_sub_distrib, sum_add_distrib]
    simp only [← mul_sum]
  -- the pointwise estimate
  have h4 : ∀ τ, chi x τ * Gam x (fun τ => Stein.G (Yv x τ)) τ
      - (1 + 1 / (m : ℝ)) * (Stein.G' (Yv x τ) * chi x τ)
      ≤ c * (2 / m * qv x τ ^ 2) + 3 * c * |qv x τ * nv x τ| + c * (1 / m) * |qv x τ|
        + 12 * A / ((m : ℝ) + 1) * Qn x τ := by
    intro τ
    obtain ⟨g0, g1⟩ := Stein.G'_bounds (Yv x τ)
    have k1 := Gam_smooth hA0 hA τ
    have hQ := Qn_nonneg x τ
    have hQ2 := Qn_eq x τ
    set q := qv x τ with hq
    set n := nv x τ
    set D := Stein.G' (Yv x τ)
    set Q := Qn x τ
    set R := Gam x (fun τ => Stein.G (Yv x τ)) τ
    set δ := 4 * A / ((m : ℝ) + 1) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hX := hchi τ
    have hXe : chi x τ = -q + 2 * q ^ 2 := rfl
    set X := chi x τ
    have k2 : X * (R - D * Q) ≤ 3 * δ * Q := by
      calc X * (R - D * Q) ≤ |X * (R - D * Q)| := le_abs_self _
        _ = |X| * |R - D * Q| := abs_mul _ _
        _ ≤ 3 * (δ * Q) := mul_le_mul (hX.trans (by linarith [hq1 τ])) k1 (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have k3 : D * (X * q) ≤ c * (2 / m * q ^ 2) := by
      have e : X * q ≤ 2 / m * q ^ 2 := by
        have h6 := (hqb τ).2
        have h7 : X * q = q ^ 2 * (2 * q - 1) := by rw [hXe]; ring
        have h8 : q ^ 2 * (2 * q - 1) ≤ q ^ 2 * (2 * (1 / m)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        rw [h7]
        refine h8.trans (le_of_eq (by ring))
      have e0 : 0 ≤ 2 / (m : ℝ) * q ^ 2 := by positivity
      calc D * (X * q) ≤ D * (2 / m * q ^ 2) := mul_le_mul_of_nonneg_left e g0
        _ ≤ _ := mul_le_mul_of_nonneg_right g1 e0
    have k4 : D * (X * n) ≤ 3 * c * |q * n| := by
      calc D * (X * n) ≤ |D * (X * n)| := le_abs_self _
        _ = D * (|X| * |n|) := by rw [abs_mul, abs_mul, abs_of_nonneg g0]
        _ ≤ c * (3 * |q| * |n|) := by gcongr
        _ = _ := by rw [abs_mul]; ring
    have k5 : -(1 / (m : ℝ)) * (D * X) ≤ c * (1 / m) * |q| := by
      have e : -X ≤ |q| := by
        rw [hXe]; nlinarith [le_abs_self q, sq_nonneg q]
      have e2 : -(D * X) ≤ c * |q| := by
        calc -(D * X) = D * -X := by ring
          _ ≤ D * |q| := mul_le_mul_of_nonneg_left e g0
          _ ≤ _ := mul_le_mul_of_nonneg_right g1 (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left e2 hinv0.le
      linarith
    have e3 : X * R - (1 + 1 / (m : ℝ)) * (D * X)
        = X * (R - D * Q) + D * (X * q) + D * (X * n) + -(1 / (m : ℝ)) * (D * X) := by
      rw [hQ2]; ring
    have e4 : 12 * A / ((m : ℝ) + 1) * Q = 3 * δ * Q := by rw [hδ]; ring
    rw [e3, e4]
    linarith
  have h5 := sum_le_sum fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin m)))) => h4 τ
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h5
  rw [sum_Qn hx2 hx0 (by omega)] at h5
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsm2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (by linarith)
  -- the mixed moment
  have h6 : ∑ τ, |qv x τ * nv x τ| ≤ m.factorial * (51 / 100 * (A / √(m : ℝ))) := by
    have h7 := cauchy (qv x) (nv x) (a := 448 / 1000 * A) (b := 1119 / 1000 / √(m : ℝ))
      (by positivity) (by positivity)
      (hq2.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg A]) hF.le))
      (hn2.trans (mul_le_mul_of_nonneg_left (by
        rw [div_pow, hsm2]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)) hF.le))
    refine h7.trans (mul_le_mul_of_nonneg_left ?_ hF.le)
    have e : 448 / 1000 * A * (1119 / 1000 / √(m : ℝ)) = 501312 / 1000000 * (A / √(m : ℝ)) := by
      fsr
      try norm_num
    rw [e]
    have : 0 ≤ A / √(m : ℝ) := by positivity
    linarith
  have h8 : ∑ τ, |qv x τ| ≤ m.factorial * (A / 2) := by
    have h7 := cauchy (qv x) (fun _ => 1) (a := A / 2) (b := 1) (by positivity) zero_le_one
      (hq2.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg A]) hF.le))
      (by simp only [one_pow, sum_perm_one, mul_one]; exact le_refl _)
    simpa using h7
  have h9 : ∑ τ, chi x τ ≤ m.factorial * (2 / 5 * A ^ 2) := by
    unfold chi
    rw [sum_add_distrib, sum_neg_distrib, hqm, ← mul_sum]
    linarith
  have h10 : ∑ τ, Stein.G (Yv x τ) * Gam x (chi x) τ ≤ 1 / 3 * ∑ τ, |Gam x (chi x) τ| := by
    rw [mul_sum]
    refine sum_le_sum fun τ _ => ?_
    calc _ ≤ |Stein.G (Yv x τ) * Gam x (chi x) τ| := le_abs_self _
      _ = |Stein.G (Yv x τ)| * |Gam x (chi x) τ| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Stein.abs_G_le _) (abs_nonneg _)
  rw [h3]
  have hw : 0 ≤ 1 + 1 / (m : ℝ) := by positivity
  have r1 : (1 + 1 / (m : ℝ)) * c * ∑ τ, chi x τ
      ≤ (1 + 1 / (m : ℝ)) * c * (m.factorial * (2 / 5 * A ^ 2)) := by gcongr
  have r2 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ 2 / (m : ℝ))
  have r3 := mul_le_mul_of_nonneg_left r2 hc0.le
  have r4 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 3 * c)
  have r5 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ c * (1 / (m : ℝ)))
  have fin : 3 * (1 + 1 / (m : ℝ)) * c * (m.factorial * (2 / 5 * A ^ 2))
      + 3 * (c * (2 / m * (m.factorial * (A ^ 2 / 5))) + 3 * c * (m.factorial * (51 / 100 * (A / √(m : ℝ))))
        + c * (1 / m) * (m.factorial * (A / 2)) + 12 * A / ((m : ℝ) + 1) * m.factorial)
      + 2 * (m.factorial * g) ≤ m.factorial * lossT m A s := by
    have e : 3 * (1 + 1 / (m : ℝ)) * c * (m.factorial * (2 / 5 * A ^ 2))
      + 3 * (c * (2 / m * (m.factorial * (A ^ 2 / 5))) + 3 * c * (m.factorial * (51 / 100 * (A / √(m : ℝ))))
        + c * (1 / m) * (m.factorial * (A / 2)) + 12 * A / ((m : ℝ) + 1) * m.factorial)
      + 2 * (m.factorial * g)
      = m.factorial * (c * (6 / 5 * (1 + 2 / (m : ℝ)) * A ^ 2 + 459 / 100 * (A / √(m : ℝ))
          + 3 / 2 * (A / (m : ℝ))) + 36 * A / ((m : ℝ) + 1) + 2 * g) := by ring
    rw [e]
    unfold lossT
    rw [← hgdef]
    have z1 : 459 / 100 * (A / √(m : ℝ)) ≤ 23 / 5 * (A / √(m : ℝ)) := by
      have : 0 ≤ A / √(m : ℝ) := by positivity
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hF.le
    have z2 : 0 ≤ 6 / 5 * (1 + 2 / (m : ℝ)) * A ^ 2 + 23 / 5 * (A / √(m : ℝ))
        + 3 / 2 * (A / (m : ℝ)) := by positivity
    have z3 : c * (6 / 5 * (1 + 2 / (m : ℝ)) * A ^ 2 + 459 / 100 * (A / √(m : ℝ))
        + 3 / 2 * (A / (m : ℝ))) ≤ 4607 / 10000 * (6 / 5 * (1 + 2 / (m : ℝ)) * A ^ 2
        + 23 / 5 * (A / √(m : ℝ)) + 3 / 2 * (A / (m : ℝ))) :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0.le).trans (mul_le_mul_of_nonneg_right hc1 z2)
    linarith
  linarith

/-- The swap bound with a weight. The losses are of second order in `A`. -/
theorem weighted_main (hx2 : ∑ j, x j ^ 2 = 1) (hx0 : ∑ j, x j = 0) (hA0 : 0 < A)
    (hA : ∀ j, |x j| ≤ A) (hA1 : A ^ 2 ≤ 1 / 2) (hm : 64 ≤ m) {s ℓ η : ℝ} (hs0 : 0 ≤ s)
    (hs : 1 + 16 / 5 * A ^ 2 ≤ s ^ 2) (hℓ : 0 ≤ ℓ) (hη : 0 < η) (hη1 : η ≤ 1)
    (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1) (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) :
    (1 - η) * avgPerm (fun σ => I (lin x (wt σ)))
      ≤ (3 * (1 + 1 / m) * avgPerm (fun σ => |lin x (wt σ)|) + lossT m A s)
          * (ℓ + 4 * A / (m + 1))
        + (5 / (4 * m * η) + Real.exp (-(2 / (9 * A ^ 2)))) := by
  have hM : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hV : ∑ j, x j ^ 4 ≤ 1 / 2 := by
    refine le_trans ?_ hA1
    calc ∑ j, x j ^ 4 ≤ ∑ j, A ^ 2 * x j ^ 2 := sum_le_sum fun j _ => by
          have : x j ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.mp (hA j)).1 (abs_le.mp (hA j)).2
          nlinarith [mul_nonneg (sub_nonneg.mpr this) (sq_nonneg (x j))]
      _ = A ^ 2 := by rw [← mul_sum, hx2, mul_one]
  have hn2 := nv_second hx0 hx2 hm hV
  have hqb := qv_bounds (x := x) hx2 hm1
  have hinv : 1 / (m : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hM
  have htail := qv_tail (x := x) hx2 hA0 hA hm1 (t := 1 / 2) (by norm_num)
  set L := ℓ + 4 * A / ((m : ℝ) + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  -- pointwise
  have h1 : ∀ τ, (1 - η) * I (Yv x τ) - nv x τ ^ 2 / η - (if qv x τ < -(1 / 2) then (1 : ℝ) else 0)
      ≤ (1 + chi x τ) * (I (Yv x τ) * Qn x τ) := by
    intro τ
    have hQ := Qn_nonneg x τ
    have hQ2 := Qn_eq x τ
    have hq := hqb τ
    set q := qv x τ
    set n := nv x τ
    have hX : chi x τ = -q + 2 * q ^ 2 := rfl
    have hψ : 0 ≤ 1 + chi x τ := by rw [hX]; nlinarith [sq_nonneg (q - 1 / 4)]
    have hn0 : 0 ≤ n ^ 2 / η := by positivity
    by_cases hy : |Yv x τ| < ℓ
    swap
    · rw [hI0 _ hy]
      split_ifs <;> linarith
    rw [hI1 _ hy]
    split_ifs with hb
    · have : 0 ≤ (1 + chi x τ) * (1 * Qn x τ) := by positivity
      linarith
    · rw [not_lt] at hb
      have hψ2 : 1 + chi x τ ≤ 2 := by
        rw [hX]
        have : (q + 1 / 2) * (q - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        nlinarith
      have h2 : 1 ≤ (1 + q) * (1 + chi x τ) := by
        rw [hX]
        nlinarith [mul_nonneg (sq_nonneg q) (by linarith : 0 ≤ 1 + 2 * q)]
      have h3 : -(η + n ^ 2 / η) ≤ (1 + chi x τ) * n := by
        have h4 : 2 * |n| ≤ η + n ^ 2 / η := by
          have e : η + n ^ 2 / η - 2 * |n| = (η - |n|) ^ 2 / η := by
            have : n ^ 2 = |n| ^ 2 := (sq_abs n).symm
            rw [this]; fsr
          have : 0 ≤ (η - |n|) ^ 2 / η := by positivity
          linarith
        have h5 : -(2 * |n|) ≤ (1 + chi x τ) * n := by
          calc -(2 * |n|) ≤ -((1 + chi x τ) * |n|) := by
                have := mul_le_mul_of_nonneg_right hψ2 (abs_nonneg n); linarith
            _ = -|(1 + chi x τ) * n| := by rw [abs_mul, abs_of_nonneg hψ]
            _ ≤ _ := neg_abs_le _
        linarith
      rw [hQ2]
      linarith
  have h2 : ∀ τ, 0 ≤ 1 + chi x τ := fun τ => by
    unfold chi; nlinarith [sq_nonneg (qv x τ - 1 / 4)]
  have h3 : ∑ τ, (1 + chi x τ) * (I (Yv x τ) * Qn x τ)
      ≤ ∑ τ, (1 + chi x τ) * Gam x (fun τ => clamp L (Yv x τ)) τ :=
    sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (Gam_clamp hA0.le hA I hI1 hI0 τ) (h2 τ)
  have h4 := sum_Gam_mul x (fun τ => clamp L (Yv x τ)) fun τ => 1 + chi x τ
  rw [ibp hm1] at h4
  have e5 : ∀ τ, Gam x (fun τ => 1 + chi x τ) τ = Gam x (chi x) τ := fun τ => by
    unfold Gam; simp only [add_sub_add_left_eq_sub]
  simp only [e5] at h4
  have hcl : ∀ y, |clamp L y| ≤ L := fun y => abs_le.2 (clamp_bounds hL0 y)
  have h6 : ∑ τ, Yv x τ * (clamp L (Yv x τ) * (1 + chi x τ)) ≤ L * ∑ τ, |Yv x τ| * (1 + chi x τ) := by
    rw [mul_sum]
    refine sum_le_sum fun τ _ => ?_
    calc Yv x τ * (clamp L (Yv x τ) * (1 + chi x τ))
        = (Yv x τ * clamp L (Yv x τ)) * (1 + chi x τ) := by ring
      _ ≤ (|Yv x τ| * L) * (1 + chi x τ) := by
          refine mul_le_mul_of_nonneg_right ?_ (h2 τ)
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hcl _) (abs_nonneg _)
      _ = _ := by ring
  have h7 : -∑ τ, clamp L (Yv x τ) * Gam x (chi x) τ ≤ L * ∑ τ, |Gam x (chi x) τ| := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun τ _ => ?_
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hcl _) (abs_nonneg _)
  have h8 := sum_abs_chi hx2 hx0 hA0.le hA hA1 hm hs0 hs
  have h9 := sum_le_sum fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin m)))) => h1 τ
  simp only [sum_sub_distrib, ← mul_sum, ← sum_div] at h9
  have h10 : (∑ τ, nv x τ ^ 2) / η ≤ m.factorial * (5 / (4 * m * η)) := by
    refine (div_le_div_of_nonneg_right hn2 hη.le).trans (le_of_eq ?_)
    fsr
  have e11 : 8 / 9 * (1 / 2 : ℝ) ^ 2 / A ^ 2 = 2 / (9 * A ^ 2) := by fsr; try norm_num
  rw [e11] at htail
  have h12 : ∑ τ, |Yv x τ| * (1 + chi x τ) = ∑ τ, |Yv x τ| + ∑ τ, |Yv x τ| * chi x τ := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun τ _ => by ring
  rw [h12] at h6
  have hw : 0 ≤ 3 * (1 + 1 / (m : ℝ)) := by positivity
  have h13 := mul_le_mul_of_nonneg_left h6 hw
  have h14 := mul_le_mul_of_nonneg_left h8 hL0
  have H : (1 - η) * ∑ τ, I (Yv x τ)
      ≤ (3 * (1 + 1 / (m : ℝ)) * ∑ τ, |Yv x τ| + m.factorial * lossT m A s) * L
        + m.factorial * (5 / (4 * m * η) + Real.exp (-(2 / (9 * A ^ 2)))) := by
    linarith
  have eI : avgPerm (fun σ => I (lin x (wt σ))) = (∑ τ, I (Yv x τ)) / m.factorial :=
    congrArg (· / (m.factorial : ℝ)) (sum_lin x I)
  have eY : avgPerm (fun σ => |lin x (wt σ)|) = (∑ τ, |Yv x τ|) / m.factorial :=
    congrArg (· / (m.factorial : ℝ)) (sum_lin x fun y => |y|)
  rw [eI, eY]
  have H2 := div_le_div_of_nonneg_right H hF.le
  refine (le_of_eq ?_).trans (H2.trans (le_of_eq ?_))
  · ring
  · field_simp

end

end Shepp.Swap
