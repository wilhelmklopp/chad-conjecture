import Shepp.Ceiling.Basic

/-! # Adjacent swaps -/

open MeasureTheory Finset

namespace Shepp.Swap

variable {m : ℕ}

/-- `field_simp`, then `ring` if something is left. -/
local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp)

/-! ### The statistic and the swap of two places -/

/-- The weight of place `t`. -/
noncomputable def w (m : ℕ) (t : Fin m) : ℝ := (2 * ((t : ℕ) : ℝ) + 1 - m) / (m + 1)

/-- The linear statistic when the entry at place `t` is `x (τ t)`. -/
noncomputable def Yv (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ := ∑ t, w m t * x (τ t)

/-- The next place (the last place is its own neighbour). -/
def nx (s : Fin m) : Fin m := if h : (s : ℕ) + 1 < m then ⟨s + 1, h⟩ else s

/-- Unnormalised probability of the swap of the places `s`, `s + 1`; zero at the last place. -/
noncomputable def cf (s : Fin m) : ℝ := (((s : ℕ) : ℝ) + 1) * ((m : ℝ) - 1 - ((s : ℕ) : ℝ))

/-- Squared difference of the entries at places `a`, `b`. -/
noncomputable def u (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (a b : Fin m) : ℝ :=
  (x (τ a) - x (τ b)) ^ 2

/-- The unnormalised conditional variance of the step. -/
noncomputable def Qc (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ := ∑ s, cf s * u x τ s (nx s)

lemma lin_wt (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : lin x (wt σ) = Yv x σ⁻¹ := by
  unfold lin Yv
  rw [← Equiv.sum_comp σ (fun t => w m t * x (σ⁻¹ t))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : σ⁻¹ (σ j) = j := by simp
  rw [hj]
  simp only [wt, w]
  ring

lemma sum_lin (x : Fin m → ℝ) (F : ℝ → ℝ) :
    ∑ σ : Equiv.Perm (Fin m), F (lin x (wt σ)) = ∑ τ : Equiv.Perm (Fin m), F (Yv x τ) := by
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun τ => F (Yv x τ))]
  exact Finset.sum_congr rfl fun σ _ => by rw [lin_wt]; rfl

lemma sum_mul_swap (f g : Fin m → ℝ) (a b : Fin m) :
    ∑ t, f t * g (Equiv.swap a b t) - ∑ t, f t * g t = (f a - f b) * (g b - g a) := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [← Finset.sum_sub_distrib]
    have h : ∑ t ∈ ({a, b} : Finset (Fin m)), (f t * g (Equiv.swap a b t) - f t * g t)
        = ∑ t, (f t * g (Equiv.swap a b t) - f t * g t) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      have h1 : t ≠ a := fun h => ht (by simp [h])
      have h2 : t ≠ b := fun h => ht (by simp [h])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; ring
    rw [← h, Finset.sum_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

lemma Yv_swap (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (a b : Fin m) :
    Yv x (τ * Equiv.swap a b) - Yv x τ = (w m a - w m b) * (x (τ b) - x (τ a)) :=
  sum_mul_swap (w m) (fun t => x (τ t)) a b

lemma nx_of_lt {s : Fin m} (h : (s : ℕ) + 1 < m) : nx s = ⟨s + 1, h⟩ := by simp [nx, h]

lemma nx_of_not_lt {s : Fin m} (h : ¬ (s : ℕ) + 1 < m) : nx s = s := by simp [nx, h]

lemma cf_of_not_lt {s : Fin m} (h : ¬ (s : ℕ) + 1 < m) : cf s = 0 := by
  have h1 : (s : ℕ) + 1 = m := by have := s.2; omega
  have h2 : ((s : ℕ) : ℝ) + 1 = m := by exact_mod_cast h1
  have h3 : (m : ℝ) - 1 - ((s : ℕ) : ℝ) = 0 := by linarith
  unfold cf; rw [h3, mul_zero]

lemma cf_nonneg (s : Fin m) : 0 ≤ cf s := by
  unfold cf
  have : ((s : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast s.2
  exact mul_nonneg (by positivity) (by linarith)

lemma cf_le (s : Fin m) : cf s ≤ (m : ℝ) ^ 2 / 4 := by
  unfold cf; nlinarith [sq_nonneg (2 * ((s : ℕ) : ℝ) + 2 - m)]

lemma sum_cf : ∑ s : Fin m, cf s = (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) - 1) / 6 := by
  have h : ∀ k : ℕ, ∑ n ∈ Finset.range k, ((n : ℝ) + 1) * ((m : ℝ) - 1 - n)
      = (k : ℝ) * (k + 1) * (3 * m - 2 * k - 1) / 6 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have e : ∑ s : Fin m, cf s = ∑ n ∈ Finset.range m, ((n : ℝ) + 1) * ((m : ℝ) - 1 - n) :=
    Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1) * ((m : ℝ) - 1 - n)) m
  rw [e, h m]; ring

lemma Yv_nx (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (s : Fin m) :
    Yv x (τ * Equiv.swap s (nx s)) - Yv x τ = 2 / ((m : ℝ) + 1) * (x (τ s) - x (τ (nx s))) := by
  rw [Yv_swap]
  by_cases h : (s : ℕ) + 1 < m
  · rw [nx_of_lt h]
    have : w m s - w m ⟨s + 1, h⟩ = -(2 / ((m : ℝ) + 1)) := by
      simp only [w]; push_cast; ring
    rw [this]; ring
  · rw [nx_of_not_lt h]; ring

lemma sum_mul_right (F : Equiv.Perm (Fin m) → ℝ) (π : Equiv.Perm (Fin m)) :
    ∑ τ, F (τ * π) = ∑ τ, F τ := Equiv.sum_comp (Equiv.mulRight π) F

/-- Summation by parts. -/
lemma sum_cf_diff (z : Fin m → ℝ) :
    ∑ s : Fin m, cf s * (z s - z (nx s)) = ∑ t : Fin m, ((m : ℝ) - 1 - 2 * ((t : ℕ) : ℝ)) * z t := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ, ∀ s : Fin m, Z s = z s :=
    ⟨fun n => if h : n < m then z ⟨n, h⟩ else 0, fun s => by simp⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ n, G n = (n : ℝ) * ((m : ℝ) - n) * Z n := ⟨_, fun _ => rfl⟩
  have h1 : ∀ s : Fin m, cf s * (z s - z (nx s)) - ((m : ℝ) - 1 - 2 * ((s : ℕ) : ℝ)) * z s
      = G s - G ((s : ℕ) + 1) := by
    intro s
    by_cases h : (s : ℕ) + 1 < m
    · rw [nx_of_lt h, ← hZ s, ← hZ ⟨s + 1, h⟩, hG, hG]
      simp only [cf]; push_cast; ring
    · have hs : ((s : ℕ) : ℝ) + 1 = m := by
        have h1 : (s : ℕ) + 1 = m := by have := s.2; omega
        exact_mod_cast h1
      rw [nx_of_not_lt h, cf_of_not_lt h, hG, hG, hZ s]
      push_cast; rw [← hs]; ring
  have h2 : ∑ s : Fin m, (cf s * (z s - z (nx s)) - ((m : ℝ) - 1 - 2 * ((s : ℕ) : ℝ)) * z s) = 0 := by
    rw [Finset.sum_congr rfl fun s _ => h1 s]
    have e : ∑ s : Fin m, (G s - G ((s : ℕ) + 1)) = ∑ n ∈ Finset.range m, (G n - G (n + 1)) :=
      Fin.sum_univ_eq_sum_range (fun n => G n - G (n + 1)) m
    rw [e, Finset.sum_range_sub', hG, hG]; simp
  rw [Finset.sum_sub_distrib] at h2; linarith

lemma neg_Yv (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    ∑ t : Fin m, ((m : ℝ) - 1 - 2 * ((t : ℕ) : ℝ)) * x (τ t) = -((m : ℝ) + 1) * Yv x τ := by
  unfold Yv; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [w]; fsr

/-! ### The test function -/

/-- `y` cut off at `±L`. -/
noncomputable def clamp (L y : ℝ) : ℝ := max (-L) (min L y)

/-- Odd, slope `1` on `|y| < ℓ`, slope `1/2` on `ℓ ≤ |y| < ℓ + δ`, constant after. -/
noncomputable def gg (ℓ δ y : ℝ) : ℝ := (clamp ℓ y + clamp (ℓ + δ) y) / 2

lemma clamp_eq {L y : ℝ} (h1 : -L ≤ y) (h2 : y ≤ L) : clamp L y = y := by
  unfold clamp; rw [min_eq_right h2, max_eq_right h1]

lemma clamp_mono (L : ℝ) {a b : ℝ} (h : a ≤ b) : clamp L a ≤ clamp L b := by
  unfold clamp; exact max_le_max le_rfl (min_le_min le_rfl h)

lemma clamp_bounds {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : -L ≤ clamp L y ∧ clamp L y ≤ L := by
  unfold clamp; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma gg_step {ℓ δ a b : ℝ} (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1)
    (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) (hδ : 0 ≤ δ) (hab : a ≤ b) (hd : b - a ≤ δ) :
    (b - a) / 2 * (I a + I b) ≤ gg ℓ δ b - gg ℓ δ a := by
  have m1 := clamp_mono ℓ hab
  have m2 := clamp_mono (ℓ + δ) hab
  unfold gg
  by_cases ha : |a| < ℓ
  · have ha' := abs_lt.mp ha
    have e1 : clamp (ℓ + δ) a = a := clamp_eq (by linarith) (by linarith)
    have e2 : clamp (ℓ + δ) b = b := clamp_eq (by linarith) (by linarith)
    by_cases hb : |b| < ℓ
    · have hb' := abs_lt.mp hb
      have e3 : clamp ℓ a = a := clamp_eq ha'.1.le ha'.2.le
      have e4 : clamp ℓ b = b := clamp_eq hb'.1.le hb'.2.le
      rw [hI1 a ha, hI1 b hb, e1, e2, e3, e4]; linarith
    · rw [hI1 a ha, hI0 b hb, e1, e2]; linarith
  · by_cases hb : |b| < ℓ
    · have hb' := abs_lt.mp hb
      have e1 : clamp (ℓ + δ) a = a := clamp_eq (by linarith) (by linarith)
      have e2 : clamp (ℓ + δ) b = b := clamp_eq (by linarith) (by linarith)
      rw [hI0 a ha, hI1 b hb, e1, e2]; linarith
    · rw [hI0 a ha, hI0 b hb]; linarith

lemma gg_ineq {ℓ δ a b : ℝ} (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1)
    (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) (hδ : 0 ≤ δ) (hd : |b - a| ≤ δ) :
    1 / 2 * (b - a) ^ 2 * (I a + I b) ≤ (b - a) * (gg ℓ δ b - gg ℓ δ a) := by
  have hd' := abs_le.mp hd
  rcases le_total a b with hab | hab
  · have h := gg_step I hI1 hI0 hδ hab (by linarith)
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)
    nlinarith [this]
  · have h := gg_step I hI1 hI0 hδ hab (by linarith)
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)
    nlinarith [this]

lemma mul_gg_le {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (y : ℝ) :
    y * gg ℓ δ y ≤ (ℓ + δ / 2) * |y| := by
  have h1 := clamp_bounds hℓ y
  have h2 := clamp_bounds (add_nonneg hℓ hδ) y
  have h3 : |gg ℓ δ y| ≤ ℓ + δ / 2 := by
    unfold gg
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  calc y * gg ℓ δ y ≤ |y * gg ℓ δ y| := le_abs_self _
    _ = |y| * |gg ℓ δ y| := abs_mul _ _
    _ ≤ |y| * (ℓ + δ / 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- The exchangeable pair `(τ, τ * π)` for an involution `π`. -/
lemma swap_pair_ineq {ℓ δ : ℝ} (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1)
    (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) (hδ : 0 ≤ δ) (Y : Equiv.Perm (Fin m) → ℝ)
    (π : Equiv.Perm (Fin m)) (hπ : π * π = 1) (hd : ∀ τ, |Y (τ * π) - Y τ| ≤ δ) :
    ∑ τ, (Y (τ * π) - Y τ) ^ 2 * I (Y τ) ≤ -2 * ∑ τ, (Y (τ * π) - Y τ) * gg ℓ δ (Y τ) := by
  have hππ : ∀ τ : Equiv.Perm (Fin m), τ * π * π = τ := fun τ => by rw [mul_assoc, hπ, mul_one]
  have h1 : ∑ τ, 1 / 2 * (Y (τ * π) - Y τ) ^ 2 * (I (Y τ) + I (Y (τ * π)))
      ≤ ∑ τ, (Y (τ * π) - Y τ) * (gg ℓ δ (Y (τ * π)) - gg ℓ δ (Y τ)) :=
    Finset.sum_le_sum fun τ _ => gg_ineq I hI1 hI0 hδ (hd τ)
  have e1 : ∑ τ, (Y (τ * π) - Y τ) ^ 2 * I (Y (τ * π))
      = ∑ τ, (Y (τ * π) - Y τ) ^ 2 * I (Y τ) := by
    refine Eq.trans ?_ (sum_mul_right (fun τ => (Y (τ * π) - Y τ) ^ 2 * I (Y τ)) π)
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hππ]; ring
  have e2 : ∑ τ, -((Y (τ * π) - Y τ) * gg ℓ δ (Y (τ * π)))
      = ∑ τ, (Y (τ * π) - Y τ) * gg ℓ δ (Y τ) := by
    refine Eq.trans ?_ (sum_mul_right (fun τ => (Y (τ * π) - Y τ) * gg ℓ δ (Y τ)) π)
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hππ]; ring
  rw [Finset.sum_neg_distrib] at e2
  have s1 : ∑ τ, 1 / 2 * (Y (τ * π) - Y τ) ^ 2 * (I (Y τ) + I (Y (τ * π)))
      = 1 / 2 * (∑ τ, (Y (τ * π) - Y τ) ^ 2 * I (Y τ)
        + ∑ τ, (Y (τ * π) - Y τ) ^ 2 * I (Y (τ * π))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have s2 : ∑ τ, (Y (τ * π) - Y τ) * (gg ℓ δ (Y (τ * π)) - gg ℓ δ (Y τ))
      = ∑ τ, (Y (τ * π) - Y τ) * gg ℓ δ (Y (τ * π)) - ∑ τ, (Y (τ * π) - Y τ) * gg ℓ δ (Y τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [s1, s2] at h1
  linarith

/-- The exchangeable pair identity: the mean of the indicator times the conditional variance. -/
lemma ind_Qc_le {x : Fin m → ℝ} {A ℓ : ℝ} (hA : ∀ j, |x j| ≤ A) (hℓ : 0 ≤ ℓ) (hA0 : 0 ≤ A)
    (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1) (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) :
    ∑ τ, I (Yv x τ) * Qc x τ ≤ ((m : ℝ) + 1) ^ 2 * (ℓ + 2 * A / (m + 1)) * ∑ τ, |Yv x τ| := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hne : (m : ℝ) + 1 ≠ 0 := hm.ne'
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 4 * A / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [hδdef]; positivity
  have hd : ∀ (s : Fin m) (τ : Equiv.Perm (Fin m)),
      |Yv x (τ * Equiv.swap s (nx s)) - Yv x τ| ≤ δ := by
    intro s τ
    rw [Yv_nx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((m : ℝ) + 1))]
    have h1 : |x (τ s) - x (τ (nx s))| ≤ 2 * A := by
      obtain ⟨a1, a2⟩ := abs_le.mp (hA (τ s))
      obtain ⟨b1, b2⟩ := abs_le.mp (hA (τ (nx s)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc 2 / ((m : ℝ) + 1) * |x (τ s) - x (τ (nx s))| ≤ 2 / ((m : ℝ) + 1) * (2 * A) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ := by rw [hδdef]; ring
  have key2 : ∑ s : Fin m, cf s * ∑ τ, (Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) ^ 2 * I (Yv x τ)
      ≤ ∑ s : Fin m, cf s *
        (-2 * ∑ τ, (Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) * gg ℓ δ (Yv x τ)) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (swap_pair_ineq I hI1 hI0 hδ (Yv x) (Equiv.swap s (nx s)) (Equiv.swap_mul_self _ _) (hd s))
      (cf_nonneg s)
  have L : ∑ s : Fin m, cf s * ∑ τ, (Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) ^ 2 * I (Yv x τ)
      = 4 / ((m : ℝ) + 1) ^ 2 * ∑ τ, I (Yv x τ) * Qc x τ := by
    calc _ = ∑ s : Fin m, ∑ τ,
          cf s * ((Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) ^ 2 * I (Yv x τ)) := by
          simp only [Finset.mul_sum]
      _ = ∑ τ, ∑ s : Fin m,
          cf s * ((Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) ^ 2 * I (Yv x τ)) := Finset.sum_comm
      _ = ∑ τ, 4 / ((m : ℝ) + 1) ^ 2 * (I (Yv x τ) * Qc x τ) :=
          Finset.sum_congr rfl fun τ _ => by
            unfold Qc; rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by rw [Yv_nx]; unfold u; fsr
      _ = _ := by rw [Finset.mul_sum]
  have Rr : ∑ s : Fin m, cf s *
        (-2 * ∑ τ, (Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) * gg ℓ δ (Yv x τ))
      = 4 * ∑ τ, Yv x τ * gg ℓ δ (Yv x τ) := by
    calc _ = ∑ s : Fin m, ∑ τ, cf s *
          (-2 * ((Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) * gg ℓ δ (Yv x τ))) := by
          simp only [Finset.mul_sum]
      _ = ∑ τ, ∑ s : Fin m, cf s *
          (-2 * ((Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) * gg ℓ δ (Yv x τ))) := Finset.sum_comm
      _ = ∑ τ, 4 * (Yv x τ * gg ℓ δ (Yv x τ)) :=
          Finset.sum_congr rfl fun τ _ => by
            have h1 : ∀ s : Fin m, cf s *
                (-2 * ((Yv x (τ * Equiv.swap s (nx s)) - Yv x τ) * gg ℓ δ (Yv x τ)))
                = (-4 / ((m : ℝ) + 1) * gg ℓ δ (Yv x τ)) * (cf s * (x (τ s) - x (τ (nx s)))) := by
              intro s; rw [Yv_nx]; ring
            have hsc : ∑ s : Fin m, cf s * (x (τ s) - x (τ (nx s)))
                = ∑ t : Fin m, ((m : ℝ) - 1 - 2 * ((t : ℕ) : ℝ)) * x (τ t) :=
              sum_cf_diff (fun t => x (τ t))
            rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.mul_sum, hsc, neg_Yv]
            fsr
      _ = _ := by rw [Finset.mul_sum]
  have Gb : ∑ τ, Yv x τ * gg ℓ δ (Yv x τ) ≤ (ℓ + δ / 2) * ∑ τ, |Yv x τ| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun τ _ => mul_gg_le hℓ hδ _
  have h4 : 4 / ((m : ℝ) + 1) ^ 2 * ∑ τ, I (Yv x τ) * Qc x τ
      ≤ 4 * ((ℓ + δ / 2) * ∑ τ, |Yv x τ|) := by
    rw [← L]; refine key2.trans ?_; rw [Rr]; linarith
  have h5 : δ / 2 = 2 * A / ((m : ℝ) + 1) := by rw [hδdef]; ring
  rw [h5] at h4
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 / 4)
  calc ∑ τ, I (Yv x τ) * Qc x τ
      = ((m : ℝ) + 1) ^ 2 / 4 * (4 / ((m : ℝ) + 1) ^ 2 * ∑ τ, I (Yv x τ) * Qc x τ) := by
        field_simp
    _ ≤ _ := h6
    _ = _ := by ring

/-! ### Moments over a random order -/

lemma sum_perm_apply (f : Fin m → ℝ) (a : Fin m) :
    (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), f (τ a) = (m.factorial : ℝ) * ∑ i, f i := by
  have inv : ∀ a' : Fin m,
      ∑ τ : Equiv.Perm (Fin m), f (τ a') = ∑ τ : Equiv.Perm (Fin m), f (τ a) := by
    intro a'
    refine Eq.trans ?_ (sum_mul_right (fun τ => f (τ a)) (Equiv.swap a a'))
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Equiv.Perm.mul_apply]
  calc (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), f (τ a)
      = ∑ a' : Fin m, ∑ τ : Equiv.Perm (Fin m), f (τ a') := by
        rw [Finset.sum_congr rfl fun a' _ => inv a', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ τ : Equiv.Perm (Fin m), ∑ a' : Fin m, f (τ a') := Finset.sum_comm
    _ = ∑ _τ : Equiv.Perm (Fin m), ∑ i, f i :=
        Finset.sum_congr rfl fun τ _ => Equiv.sum_comp τ f
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma u_self (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (a : Fin m) : u x τ a a = 0 := by simp [u]

lemma u_nonneg (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (a b : Fin m) : 0 ≤ u x τ a b :=
  sq_nonneg _

lemma sum_u_row {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1)
    (τ : Equiv.Perm (Fin m)) (a : Fin m) : ∑ b, u x τ a b = m * x (τ a) ^ 2 + 1 := by
  have e0 : ∑ b, x (τ b) = 0 := (Equiv.sum_comp τ x).trans h0
  have e2 : ∑ b, x (τ b) ^ 2 = 1 := (Equiv.sum_comp τ (fun j => x j ^ 2)).trans h2
  calc ∑ b, u x τ a b = ∑ b, (x (τ a) ^ 2 - 2 * x (τ a) * x (τ b) + x (τ b) ^ 2) :=
        Finset.sum_congr rfl fun b _ => by unfold u; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e0, e2,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma sum_u_pair {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1) {a b : Fin m}
    (hab : a ≠ b) : ((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), u x τ a b = 2 * m.factorial := by
  have hm1 : 1 ≤ m := by have := a.2; omega
  have inv : ∀ b' : Fin m, b' ≠ a →
      ∑ τ : Equiv.Perm (Fin m), u x τ a b' = ∑ τ : Equiv.Perm (Fin m), u x τ a b := by
    intro b' hb'
    refine Eq.trans ?_ (sum_mul_right (fun τ => u x τ a b) (Equiv.swap b b'))
    refine Finset.sum_congr rfl fun τ _ => ?_
    show u x τ a b' = u x τ (Equiv.swap b b' a) (Equiv.swap b b' b)
    rw [Equiv.swap_apply_of_ne_of_ne hab hb'.symm, Equiv.swap_apply_left]
  have c : ∑ _τ : Equiv.Perm (Fin m), (1 : ℝ) = m.factorial := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have tot : ∑ b' : Fin m, ∑ τ : Equiv.Perm (Fin m), u x τ a b' = 2 * m.factorial := by
    calc ∑ b' : Fin m, ∑ τ : Equiv.Perm (Fin m), u x τ a b'
        = ∑ τ : Equiv.Perm (Fin m), ∑ b' : Fin m, u x τ a b' := Finset.sum_comm
      _ = ∑ τ : Equiv.Perm (Fin m), (m * x (τ a) ^ 2 + 1) :=
          Finset.sum_congr rfl fun τ _ => sum_u_row h0 h2 τ a
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_perm_apply (fun j => x j ^ 2) a, h2, c]
          ring
  have z0 : ∑ τ : Equiv.Perm (Fin m), u x τ a a = 0 := by simp [u_self]
  have e := Finset.sum_erase (Finset.univ : Finset (Fin m))
    (f := fun b' => ∑ τ : Equiv.Perm (Fin m), u x τ a b') (a := a) z0
  have split : ∑ b' : Fin m, ∑ τ : Equiv.Perm (Fin m), u x τ a b'
      = ((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), u x τ a b := by
    rw [← e, Finset.sum_congr rfl fun b' hb' => inv b' (Finset.ne_of_mem_erase hb'),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
  rw [← split, tot]

lemma P4_swap (x : Fin m → ℝ) (a b c d p q : Fin m) :
    ∑ τ : Equiv.Perm (Fin m), u x τ (Equiv.swap p q a) (Equiv.swap p q b)
        * u x τ (Equiv.swap p q c) (Equiv.swap p q d)
      = ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d :=
  sum_mul_right (fun τ => u x τ a b * u x τ c d) (Equiv.swap p q)

lemma P4_move_c (x : Fin m → ℝ) {a b c c' : Fin m} (d : Fin m) (hca : c ≠ a) (hcb : c ≠ b)
    (hca' : c' ≠ a) (hcb' : c' ≠ b) :
    ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      = ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' (Equiv.swap c c' d) := by
  have s := P4_swap x a b c d c c'
  rw [Equiv.swap_apply_of_ne_of_ne hca.symm hca'.symm,
    Equiv.swap_apply_of_ne_of_ne hcb.symm hcb'.symm, Equiv.swap_apply_left] at s
  exact s.symm

lemma P4_move_d (x : Fin m → ℝ) {a b c d d' : Fin m} (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hda' : d' ≠ a) (hdb' : d' ≠ b) (hdc' : d' ≠ c) :
    ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      = ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d' := by
  have e1 : Equiv.swap d d' a = a := Equiv.swap_apply_of_ne_of_ne hda.symm hda'.symm
  have e2 : Equiv.swap d d' b = b := Equiv.swap_apply_of_ne_of_ne hdb.symm hdb'.symm
  have e3 : Equiv.swap d d' c = c := Equiv.swap_apply_of_ne_of_ne hdc.symm hdc'.symm
  have s := P4_swap x a b c d d d'
  rw [e1, e2, e3, Equiv.swap_apply_left] at s
  exact s.symm

/-- The mixed moment over four distinct places does not depend on the last two. -/
lemma P4_far (x : Fin m → ℝ) {a b c d c' d' : Fin m} (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a)
    (hdb : d ≠ b) (hcd : c ≠ d) (hca' : c' ≠ a) (hcb' : c' ≠ b) (hda' : d' ≠ a) (hdb' : d' ≠ b)
    (hcd' : c' ≠ d') :
    ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      = ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d' := by
  have inj := (Equiv.swap c c').injective
  have e1 : Equiv.swap c c' d ≠ a := fun h =>
    hda (inj (h.trans (Equiv.swap_apply_of_ne_of_ne hca.symm hca'.symm).symm))
  have e2 : Equiv.swap c c' d ≠ b := fun h =>
    hdb (inj (h.trans (Equiv.swap_apply_of_ne_of_ne hcb.symm hcb'.symm).symm))
  have e3 : Equiv.swap c c' d ≠ c' := fun h =>
    hcd (inj (h.trans (Equiv.swap_apply_left c c').symm)).symm
  rw [P4_move_c x d hca hcb hca' hcb']
  exact P4_move_d x e1 e2 e3 hda' hdb' hcd'.symm

lemma sum_sq_diff (S : Finset (Fin m)) (z : Fin m → ℝ) :
    ∑ c ∈ S, ∑ d ∈ S, (z c - z d) ^ 2
      = 2 * (S.card : ℝ) * ∑ c ∈ S, z c ^ 2 - 2 * (∑ c ∈ S, z c) ^ 2 := by
  calc ∑ c ∈ S, ∑ d ∈ S, (z c - z d) ^ 2
      = ∑ c ∈ S, ∑ d ∈ S, (z c ^ 2 - 2 * (z c * z d) + z d ^ 2) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        ring

lemma sum_u_S_le {x : Fin m → ℝ} (h2 : ∑ j, x j ^ 2 = 1) (τ : Equiv.Perm (Fin m))
    (S : Finset (Fin m)) : ∑ c ∈ S, ∑ d ∈ S, u x τ c d ≤ 2 * (S.card : ℝ) := by
  have e2 : ∑ b, x (τ b) ^ 2 = 1 := (Equiv.sum_comp τ (fun j => x j ^ 2)).trans h2
  have h : ∑ c ∈ S, ∑ d ∈ S, u x τ c d
      = 2 * (S.card : ℝ) * ∑ c ∈ S, x (τ c) ^ 2 - 2 * (∑ c ∈ S, x (τ c)) ^ 2 :=
    sum_sq_diff S (fun c => x (τ c))
  have h3 : ∑ c ∈ S, x (τ c) ^ 2 ≤ 1 := by
    rw [← e2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h4 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rw [h]
  nlinarith [sq_nonneg (∑ c ∈ S, x (τ c)), mul_nonneg h4 (sub_nonneg.mpr h3)]

lemma P4_far_le {x : Fin m → ℝ} (h2 : ∑ j, x j ^ 2 = 1) {a b c d : Fin m} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d) (hm : 4 ≤ m) :
    ((m : ℝ) - 2) * ((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      ≤ 2 * ((m : ℝ) - 2) * ∑ τ : Equiv.Perm (Fin m), u x τ a b := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), S = (Finset.univ.erase a).erase b := ⟨_, rfl⟩
  have hcard : S.card = m - 2 := by
    rw [hS, Finset.card_erase_of_mem (by simp [hab.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardR : (S.card : ℝ) = (m : ℝ) - 2 := by
    rw [hcard, Nat.cast_sub (by omega)]; norm_num
  have c3 : ((m - 2 - 1 : ℕ) : ℝ) = (m : ℝ) - 3 := by
    rw [show m - 2 - 1 = m - 3 by omega, Nat.cast_sub (by omega)]; norm_num
  have memS : ∀ e : Fin m, e ∈ S → e ≠ b ∧ e ≠ a := by
    intro e he; rw [hS] at he
    exact ⟨Finset.ne_of_mem_erase he, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)⟩
  have hrow : ∀ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
      = ((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d := by
    intro c' hc'
    have hc'' := memS c' hc'
    have z0 : ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' c' = 0 := by simp [u_self]
    have e := Finset.sum_erase S
      (f := fun d' => ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d') (a := c') z0
    have hall : ∀ d' ∈ S.erase c', ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
        = ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d := by
      intro d' hd'
      have hd1 := Finset.ne_of_mem_erase hd'
      have hd2 := memS d' (Finset.mem_of_mem_erase hd')
      exact (P4_far x hca hcb hda hdb hcd hc''.2 hc''.1 hd2.2 hd2.1 hd1.symm).symm
    rw [← e, Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem hc', hcard,
      nsmul_eq_mul, c3]
  have hsum : ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
      = ((m : ℝ) - 2) * (((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcardR]
  have hle : ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
      ≤ ∑ τ : Equiv.Perm (Fin m), u x τ a b * (2 * ((m : ℝ) - 2)) := by
    have e : ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
        = ∑ τ : Equiv.Perm (Fin m), u x τ a b * ∑ c' ∈ S, ∑ d' ∈ S, u x τ c' d' := by
      calc ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
          = ∑ c' ∈ S, ∑ τ : Equiv.Perm (Fin m), ∑ d' ∈ S, u x τ a b * u x τ c' d' :=
            Finset.sum_congr rfl fun c' _ => Finset.sum_comm
        _ = ∑ τ : Equiv.Perm (Fin m), ∑ c' ∈ S, ∑ d' ∈ S, u x τ a b * u x τ c' d' :=
            Finset.sum_comm
        _ = _ := by simp only [Finset.mul_sum]
    rw [e]
    refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (u_nonneg x τ a b)
    have := sum_u_S_le h2 τ S
    rw [hcardR] at this; exact this
  rw [← Finset.sum_mul, hsum] at hle
  linarith

lemma four_le (p q : ℝ) : ((p - q) ^ 2) ^ 2 ≤ 8 * (p ^ 4 + q ^ 4) := by
  nlinarith [mul_nonneg (sq_nonneg (p - q)) (sq_nonneg (p + q)), sq_nonneg ((p + q) ^ 2),
    sq_nonneg (p ^ 2 - q ^ 2)]

lemma P4_le (x : Fin m → ℝ) (a b c d : Fin m) :
    (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      ≤ 16 * m.factorial * ∑ j, x j ^ 4 := by
  have h : ∀ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      ≤ 4 * (x (τ a) ^ 4 + x (τ b) ^ 4 + x (τ c) ^ 4 + x (τ d) ^ 4) := by
    intro τ
    have h1 := four_le (x (τ a)) (x (τ b))
    have h2 := four_le (x (τ c)) (x (τ d))
    unfold u
    nlinarith [sq_nonneg ((x (τ a) - x (τ b)) ^ 2 - (x (τ c) - x (τ d)) ^ 2)]
  have hs : ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      ≤ ∑ τ : Equiv.Perm (Fin m), 4 * (x (τ a) ^ 4 + x (τ b) ^ 4 + x (τ c) ^ 4 + x (τ d) ^ 4) :=
    Finset.sum_le_sum fun τ _ => h τ
  have pa : ∀ e : Fin m, (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), x (τ e) ^ 4
      = (m.factorial : ℝ) * ∑ j, x j ^ 4 := fun e => sum_perm_apply (fun j => x j ^ 4) e
  have e : (m : ℝ) * ∑ τ : Equiv.Perm (Fin m),
      4 * (x (τ a) ^ 4 + x (τ b) ^ 4 + x (τ c) ^ 4 + x (τ d) ^ 4)
      = 16 * m.factorial * ∑ j, x j ^ 4 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [pa a, pa b, pa c, pa d]
  calc (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      ≤ (m : ℝ) * ∑ τ : Equiv.Perm (Fin m),
        4 * (x (τ a) ^ 4 + x (τ b) ^ 4 + x (τ c) ^ 4 + x (τ d) ^ 4) :=
        mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)
    _ = _ := e

/-- The mean of the conditional variance. -/
lemma sum_Qc {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1) (hm : 2 ≤ m) :
    ∑ τ, Qc x τ = (m : ℝ) * ((m : ℝ) + 1) / 3 * m.factorial := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hne1 : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have h : ∀ s : Fin m, cf s * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s)
      = cf s * (2 * m.factorial / ((m : ℝ) - 1)) := by
    intro s
    by_cases hs : (s : ℕ) + 1 < m
    · have hne : s ≠ nx s := by
        rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s : ℕ) ≠ (s : ℕ) + 1 by omega)
      have := sum_u_pair h0 h2 hne
      congr 1
      rw [eq_div_iff hne1]; linarith
    · rw [cf_of_not_lt hs, zero_mul, zero_mul]
  calc ∑ τ, Qc x τ = ∑ τ : Equiv.Perm (Fin m), ∑ s : Fin m, cf s * u x τ s (nx s) := rfl
    _ = ∑ s : Fin m, ∑ τ : Equiv.Perm (Fin m), cf s * u x τ s (nx s) := Finset.sum_comm
    _ = ∑ s : Fin m, cf s * (2 * m.factorial / ((m : ℝ) - 1)) :=
        Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, h s]
    _ = _ := by
        rw [← Finset.sum_mul, sum_cf]
        fsr

/-- Indicator (as a sum) that the pairs `(s, s+1)` and `(s', s'+1)` meet. -/
noncomputable def near (s s' : Fin m) : ℝ :=
  (if (s' : ℕ) = (s : ℕ) then 1 else 0) + (if (s' : ℕ) = (s : ℕ) + 1 then 1 else 0)
    + (if (s' : ℕ) + 1 = (s : ℕ) then 1 else 0)

lemma near_nonneg (s s' : Fin m) : 0 ≤ near s s' := by
  unfold near; split_ifs <;> norm_num

lemma sum_ind_le_one (gf : Fin m → ℕ) (hg : Function.Injective gf) (k : ℕ) :
    ∑ s' : Fin m, (if gf s' = k then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun s' => gf s' = k).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hg ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  exact_mod_cast this

lemma sum_near_le (s : Fin m) : ∑ s' : Fin m, near s s' ≤ 3 := by
  unfold near
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ s' : Fin m, (if (s' : ℕ) = (s : ℕ) then (1 : ℝ) else 0) ≤ 1 :=
    sum_ind_le_one (fun s' : Fin m => (s' : ℕ)) Fin.val_injective (s : ℕ)
  have h2 : ∑ s' : Fin m, (if (s' : ℕ) = (s : ℕ) + 1 then (1 : ℝ) else 0) ≤ 1 :=
    sum_ind_le_one (fun s' : Fin m => (s' : ℕ)) Fin.val_injective ((s : ℕ) + 1)
  have h3 : ∑ s' : Fin m, (if (s' : ℕ) + 1 = (s : ℕ) then (1 : ℝ) else 0) ≤ 1 :=
    sum_ind_le_one (fun s' : Fin m => (s' : ℕ) + 1)
      (fun a b h => Fin.val_injective (Nat.add_right_cancel h)) (s : ℕ)
  linarith

lemma pair_bound {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1) (hm : 6 ≤ m)
    (s s' : Fin m) :
    cf s * cf s' * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
      ≤ cf s * cf s' * (4 * m.factorial / (((m : ℝ) - 1) * ((m : ℝ) - 3)))
        + cf s * cf s' * near s s' * (16 * m.factorial * (∑ j, x j ^ 4) / m) := by
  have hM : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
  have hV : 0 ≤ ∑ j, x j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  have hB1 : 0 ≤ 4 * (m.factorial : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 3)) :=
    div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have hB2 : 0 ≤ 16 * (m.factorial : ℝ) * (∑ j, x j ^ 4) / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF) hV) (Nat.cast_nonneg _)
  by_cases hs : (s : ℕ) + 1 < m
  swap
  · rw [cf_of_not_lt hs]; simp
  by_cases hs' : (s' : ℕ) + 1 < m
  swap
  · rw [cf_of_not_lt hs']; simp
  have hc : 0 ≤ cf s * cf s' := mul_nonneg (cf_nonneg s) (cf_nonneg s')
  have hP := P4_le x s (nx s) s' (nx s')
  have hMpos : (0 : ℝ) < m := by linarith
  have hP' : ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
      ≤ 16 * m.factorial * (∑ j, x j ^ 4) / m := by
    rw [le_div_iff₀ hMpos]; linarith
  by_cases hfar : (s' : ℕ) ≠ (s : ℕ) ∧ (s' : ℕ) ≠ (s : ℕ) + 1 ∧ (s' : ℕ) + 1 ≠ (s : ℕ)
  · obtain ⟨f1, f2, f3⟩ := hfar
    have hz : near s s' = 0 := by simp [near, f1, f2, f3]
    have hab : s ≠ nx s := by
      rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s : ℕ) ≠ (s : ℕ) + 1 by omega)
    have hca : s' ≠ s := Fin.ne_of_val_ne f1
    have hcb : s' ≠ nx s := by
      rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s' : ℕ) ≠ (s : ℕ) + 1 from f2)
    have hda : nx s' ≠ s := by
      rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s' : ℕ) + 1 ≠ (s : ℕ) from f3)
    have hdb : nx s' ≠ nx s := by
      rw [nx_of_lt hs', nx_of_lt hs]
      exact Fin.ne_of_val_ne (show (s' : ℕ) + 1 ≠ (s : ℕ) + 1 by omega)
    have hcd : s' ≠ nx s' := by
      rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s' : ℕ) ≠ (s' : ℕ) + 1 by omega)
    have R := sum_u_pair h0 h2 hab
    have Fb := P4_far_le h2 hab hca hcb hda hdb hcd (by omega : 4 ≤ m)
    have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have F' : ((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
        ≤ 2 * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) := by
      refine le_of_mul_le_mul_left ?_ hm2
      linarith
    have hP1 : ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
        ≤ 4 * m.factorial / (((m : ℝ) - 1) * ((m : ℝ) - 3)) := by
      rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
      have := mul_le_mul_of_nonneg_left F' (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)
      linarith
    rw [hz]
    have := mul_le_mul_of_nonneg_left hP1 hc
    linarith
  · have hn1 : 1 ≤ near s s' := by
      have t1 : (0 : ℝ) ≤ (if (s' : ℕ) = (s : ℕ) then 1 else 0) := by split_ifs <;> norm_num
      have t2 : (0 : ℝ) ≤ (if (s' : ℕ) = (s : ℕ) + 1 then 1 else 0) := by split_ifs <;> norm_num
      have t3 : (0 : ℝ) ≤ (if (s' : ℕ) + 1 = (s : ℕ) then 1 else 0) := by split_ifs <;> norm_num
      unfold near
      by_cases a1 : (s' : ℕ) = (s : ℕ)
      · rw [ite_eq_left a1]; linarith
      by_cases a2 : (s' : ℕ) = (s : ℕ) + 1
      · rw [ite_eq_left a2]; linarith
      by_cases a3 : (s' : ℕ) + 1 = (s : ℕ)
      · rw [ite_eq_left a3]; linarith
      exact absurd ⟨a1, a2, a3⟩ hfar
    have e1 := mul_le_mul_of_nonneg_left hP' hc
    have e2 := mul_nonneg (mul_nonneg hc hB2) (sub_nonneg.mpr hn1)
    have e3 := mul_nonneg hc hB1
    linarith

/-- The second moment of the conditional variance. -/
lemma sum_Qc_sq {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1) (hm : 6 ≤ m) :
    ∑ τ, Qc x τ ^ 2 ≤ ((∑ s : Fin m, cf s) ^ 2 * (4 / (((m : ℝ) - 1) * ((m : ℝ) - 3)))
        + 3 * ((m : ℝ) ^ 2 / 4) * (∑ s : Fin m, cf s) * (16 * (∑ j, x j ^ 4) / m))
          * m.factorial := by
  have hV : 0 ≤ ∑ j, x j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  have hF : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = 4 * m.factorial / (((m : ℝ) - 1) * ((m : ℝ) - 3)) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = 16 * m.factorial * (∑ j, x j ^ 4) / m := ⟨_, rfl⟩
  have hB2n : 0 ≤ B2 := by
    rw [hB2]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF) hV) (Nat.cast_nonneg _)
  have e : ∑ τ, Qc x τ ^ 2 = ∑ s : Fin m, ∑ s' : Fin m,
      cf s * cf s' * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s') := by
    calc ∑ τ, Qc x τ ^ 2
        = ∑ τ : Equiv.Perm (Fin m), ∑ s : Fin m, ∑ s' : Fin m,
            cf s * cf s' * (u x τ s (nx s) * u x τ s' (nx s')) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          unfold Qc; rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
      _ = ∑ s : Fin m, ∑ τ : Equiv.Perm (Fin m), ∑ s' : Fin m,
            cf s * cf s' * (u x τ s (nx s) * u x τ s' (nx s')) := Finset.sum_comm
      _ = ∑ s : Fin m, ∑ s' : Fin m, ∑ τ : Equiv.Perm (Fin m),
            cf s * cf s' * (u x τ s (nx s) * u x τ s' (nx s')) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  have t0 : ∑ s : Fin m, ∑ s' : Fin m,
      cf s * cf s' * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
      ≤ ∑ s : Fin m, ∑ s' : Fin m, (cf s * cf s' * B1 + cf s * cf s' * near s s' * B2) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
    rw [hB1, hB2]; exact pair_bound h0 h2 hm s s'
  have t1 : ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * B1 = (∑ s : Fin m, cf s) ^ 2 * B1 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
  have t2 : ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near s s' * B2
      ≤ 3 * ((m : ℝ) ^ 2 / 4) * (∑ s : Fin m, cf s) * B2 := by
    have hrow : ∀ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near s s' * B2
        ≤ cf s * (3 * ((m : ℝ) ^ 2 / 4) * B2) := by
      intro s
      have hK : 0 ≤ cf s * ((m : ℝ) ^ 2 / 4) * B2 :=
        mul_nonneg (mul_nonneg (cf_nonneg s) (by positivity)) hB2n
      have h1 : ∀ s' : Fin m, cf s * cf s' * near s s' * B2
          ≤ cf s * ((m : ℝ) ^ 2 / 4) * B2 * near s s' := by
        intro s'
        have := mul_le_mul_of_nonneg_left (cf_le s')
          (mul_nonneg (mul_nonneg (cf_nonneg s) (near_nonneg s s')) hB2n)
        linarith
      calc ∑ s' : Fin m, cf s * cf s' * near s s' * B2
          ≤ ∑ s' : Fin m, cf s * ((m : ℝ) ^ 2 / 4) * B2 * near s s' :=
            Finset.sum_le_sum fun s' _ => h1 s'
        _ = cf s * ((m : ℝ) ^ 2 / 4) * B2 * ∑ s' : Fin m, near s s' := by rw [Finset.mul_sum]
        _ ≤ cf s * ((m : ℝ) ^ 2 / 4) * B2 * 3 := mul_le_mul_of_nonneg_left (sum_near_le s) hK
        _ = _ := by ring
    calc ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near s s' * B2
        ≤ ∑ s : Fin m, cf s * (3 * ((m : ℝ) ^ 2 / 4) * B2) :=
          Finset.sum_le_sum fun s _ => hrow s
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [e]
  calc _ ≤ ∑ s : Fin m, ∑ s' : Fin m, (cf s * cf s' * B1 + cf s * cf s' * near s s' * B2) := t0
    _ = (∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * B1)
        + ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near s s' * B2 := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ s : Fin m, cf s) ^ 2 * B1 + 3 * ((m : ℝ) ^ 2 / 4) * (∑ s : Fin m, cf s) * B2 := by
        rw [t1]; linarith
    _ = _ := by rw [hB1, hB2]; ring

lemma var_arith (M V F : ℝ) (hM : 6 ≤ M) :
    (3 / (M * (M + 1))) ^ 2 * (((M * (M + 1) * (M - 1) / 6) ^ 2 * (4 / ((M - 1) * (M - 3)))
        + 3 * (M ^ 2 / 4) * (M * (M + 1) * (M - 1) / 6) * (16 * V / M)) * F)
      = ((M - 1) / (M - 3) + 18 * (M - 1) * V / (M + 1)) * F := by
  have h1 : M ≠ 0 := by linarith
  have h2 : M + 1 ≠ 0 := by linarith
  have h3 : M - 1 ≠ 0 := by linarith
  have h4 : M - 3 ≠ 0 := by linarith
  fsr

/-- The conditional variance is concentrated. -/
lemma var_Q {x : Fin m → ℝ} {A : ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1)
    (hA : ∀ j, |x j| ≤ A) (hm : 6 ≤ m) :
    ∑ τ, (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1) ^ 2 ≤ 22 * A ^ 2 * m.factorial := by
  have hM : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hV0 : 0 ≤ ∑ j, x j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  have hx2 : ∀ j, x j ^ 2 ≤ A ^ 2 := fun j =>
    sq_le_sq' (abs_le.mp (hA j)).1 (abs_le.mp (hA j)).2
  have hVA : ∑ j, x j ^ 4 ≤ A ^ 2 := by
    calc ∑ j, x j ^ 4 ≤ ∑ j, A ^ 2 * x j ^ 2 := Finset.sum_le_sum fun j _ => by
          nlinarith [mul_nonneg (sub_nonneg.mpr (hx2 j)) (sq_nonneg (x j))]
      _ = A ^ 2 := by rw [← Finset.mul_sum, h2, mul_one]
  have hMA : 1 ≤ (m : ℝ) * A ^ 2 := by
    calc (1 : ℝ) = ∑ j, x j ^ 2 := h2.symm
      _ ≤ ∑ _j : Fin m, A ^ 2 := Finset.sum_le_sum fun j _ => hx2 j
      _ = m * A ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c : ∑ _τ : Equiv.Perm (Fin m), (1 : ℝ) = m.factorial := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have e : ∑ τ, (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1) ^ 2
      = (3 / ((m : ℝ) * ((m : ℝ) + 1))) ^ 2 * ∑ τ, Qc x τ ^ 2
        - 2 * (3 / ((m : ℝ) * ((m : ℝ) + 1))) * ∑ τ, Qc x τ
        + ∑ _τ : Equiv.Perm (Fin m), (1 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have S1 := sum_Qc h0 h2 (by omega : 2 ≤ m)
  have S2 := sum_Qc_sq h0 h2 hm
  rw [sum_cf] at S2
  have S3 : (3 / ((m : ℝ) * ((m : ℝ) + 1))) ^ 2 * ∑ τ, Qc x τ ^ 2
      ≤ (((m : ℝ) - 1) / ((m : ℝ) - 3) + 18 * ((m : ℝ) - 1) * (∑ j, x j ^ 4) / ((m : ℝ) + 1))
        * m.factorial :=
    (mul_le_mul_of_nonneg_left S2 (sq_nonneg _)).trans (le_of_eq (var_arith _ _ _ hM))
  have eb : 2 * (3 / ((m : ℝ) * ((m : ℝ) + 1))) * ((m : ℝ) * ((m : ℝ) + 1) / 3 * m.factorial)
      = 2 * m.factorial := by
    have h1 : (m : ℝ) ≠ 0 := by linarith
    have h2 : (m : ℝ) + 1 ≠ 0 := by linarith
    fsr
  have b1 : ((m : ℝ) - 1) / ((m : ℝ) - 3) ≤ 1 + 4 * A ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg A) (by linarith : (0 : ℝ) ≤ (m : ℝ) - 6)]
  have b2 : 18 * ((m : ℝ) - 1) * (∑ j, x j ^ 4) / ((m : ℝ) + 1) ≤ 18 * A ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1) (sub_nonneg.mpr hVA)]
  have b3 := mul_le_mul_of_nonneg_right (add_le_add b1 b2) hF.le
  rw [e, S1, eb, c]
  linarith

/-! ### Assembly -/

lemma step1 {x : Fin m → ℝ} {A ℓ : ℝ} (hA : ∀ j, |x j| ≤ A) (hℓ : 0 ≤ ℓ) (hA0 : 0 ≤ A)
    (hm : 1 ≤ m) (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1) (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) :
    ∑ τ, I (Yv x τ) * (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ)
      ≤ 3 * (1 + 1 / (m : ℝ)) * (ℓ + 2 * A / (m + 1)) * ∑ τ, |Yv x τ| := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have h := ind_Qc_le hA hℓ hA0 I hI1 hI0
  have hκ : (0 : ℝ) ≤ 3 / ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
  have h' := mul_le_mul_of_nonneg_left h hκ
  have e : ∑ τ, I (Yv x τ) * (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ)
      = 3 / ((m : ℝ) * ((m : ℝ) + 1)) * ∑ τ, I (Yv x τ) * Qc x τ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
  rw [e]
  refine h'.trans (le_of_eq ?_)
  have h1 : (m : ℝ) ≠ 0 := hM.ne'
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  fsr

lemma step2 {ℓ η : ℝ} (hη : 0 < η) (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1)
    (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) (Y q : Equiv.Perm (Fin m) → ℝ) :
    (1 - η) * ∑ τ, I (Y τ) - (∑ τ, (q τ - 1) ^ 2) / (4 * η) ≤ ∑ τ, I (Y τ) * q τ := by
  have hne : η ≠ 0 := hη.ne'
  have h : ∀ τ, (1 - η) * I (Y τ) - (q τ - 1) ^ 2 / (4 * η) ≤ I (Y τ) * q τ := by
    intro τ
    have t0 : 0 ≤ (q τ - 1) ^ 2 / (4 * η) := by positivity
    by_cases hy : |Y τ| < ℓ
    · rw [hI1 _ hy]
      have t1 : 0 ≤ (q τ - 1 + 2 * η) ^ 2 / (4 * η) := by positivity
      have e : (q τ - 1 + 2 * η) ^ 2 / (4 * η) = (q τ - 1) ^ 2 / (4 * η) + (q τ - 1) + η := by
        fsr
      linarith
    · rw [hI0 _ hy]; linarith
  calc (1 - η) * ∑ τ, I (Y τ) - (∑ τ, (q τ - 1) ^ 2) / (4 * η)
      = ∑ τ, ((1 - η) * I (Y τ) - (q τ - 1) ^ 2 / (4 * η)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun τ _ => h τ

lemma arith {p R V η : ℝ} (hp : 0 ≤ p) (_hR : 0 ≤ R) (hV : 0 ≤ V) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (h : (1 - η) * p ≤ R + V / (4 * η)) : p ≤ (1 + 2 * η) * R + V / (2 * η) := by
  have h1 : p ≤ (1 + 2 * η) * ((1 - η) * p) := by
    nlinarith [mul_nonneg hp (mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ 1 - 2 * η))]
  have h2 : (1 + 2 * η) * ((1 - η) * p) ≤ (1 + 2 * η) * (R + V / (4 * η)) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have t0 : 0 ≤ V / (4 * η) := by positivity
  have ht : V / (2 * η) = 2 * (V / (4 * η)) := by ring
  have h3 : (1 + 2 * η) * (V / (4 * η)) ≤ V / (2 * η) := by
    rw [ht]; nlinarith
  rw [mul_add] at h2
  linarith

lemma div_aux (c S V F η : ℝ) (hF : F ≠ 0) (hη : η ≠ 0) :
    (c * S + V * F / (4 * η)) / F = c * (S / F) + V / (4 * η) := by
  fsr

theorem main {x : Fin m → ℝ} {A ℓ η : ℝ} (hm : 6 ≤ m) (h0 : ∑ j, x j = 0)
    (h2 : ∑ j, x j ^ 2 = 1) (hA : ∀ j, |x j| ≤ A) (hℓ : 0 ≤ ℓ) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1) (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) :
    avgPerm (fun σ => I (lin x (wt σ)))
      ≤ (1 + 2 * η) * (3 * (1 + 1 / m) * avgPerm (fun σ => |lin x (wt σ)|))
          * (ℓ + 2 * A / (m + 1)) + 11 * A ^ 2 / η := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA ⟨0, by omega⟩)
  have hM : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have eI : avgPerm (fun σ => I (lin x (wt σ))) = (∑ τ, I (Yv x τ)) / m.factorial :=
    congrArg (· / (m.factorial : ℝ)) (sum_lin x I)
  have eY : avgPerm (fun σ => |lin x (wt σ)|) = (∑ τ, |Yv x τ|) / m.factorial :=
    congrArg (· / (m.factorial : ℝ)) (sum_lin x fun y => |y|)
  have hInn : ∀ y, 0 ≤ I y := fun y => by
    by_cases h : |y| < ℓ
    · rw [hI1 y h]; norm_num
    · rw [hI0 y h]
  have hSI : 0 ≤ ∑ τ, I (Yv x τ) := Finset.sum_nonneg fun τ _ => hInn _
  have hSY : 0 ≤ ∑ τ, |Yv x τ| := Finset.sum_nonneg fun τ _ => abs_nonneg _
  have st1 := step1 hA hℓ hA0 (by omega : 1 ≤ m) I hI1 hI0
  have st2 : (1 - η) * ∑ τ, I (Yv x τ)
      - (∑ τ, (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1) ^ 2) / (4 * η)
      ≤ ∑ τ, I (Yv x τ) * (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ) :=
    step2 hη I hI1 hI0 (Yv x) (fun τ => 3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ)
  have st3 := var_Q h0 h2 hA hm
  have H : (1 - η) * ∑ τ, I (Yv x τ)
      ≤ 3 * (1 + 1 / (m : ℝ)) * (ℓ + 2 * A / (m + 1)) * ∑ τ, |Yv x τ|
        + 22 * A ^ 2 * m.factorial / (4 * η) := by
    have : (∑ τ, (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1) ^ 2) / (4 * η)
        ≤ 22 * A ^ 2 * m.factorial / (4 * η) :=
      div_le_div_of_nonneg_right st3 (by positivity)
    linarith
  have H2 : (1 - η) * ((∑ τ, I (Yv x τ)) / m.factorial)
      ≤ 3 * (1 + 1 / (m : ℝ)) * (ℓ + 2 * A / (m + 1)) * ((∑ τ, |Yv x τ|) / m.factorial)
        + 22 * A ^ 2 / (4 * η) := by
    have := div_le_div_of_nonneg_right H hF.le
    rw [div_aux _ _ _ _ _ hF.ne' hη.ne'] at this
    calc (1 - η) * ((∑ τ, I (Yv x τ)) / m.factorial)
        = (1 - η) * (∑ τ, I (Yv x τ)) / m.factorial := by ring
      _ ≤ _ := this
  have hc : 0 ≤ 3 * (1 + 1 / (m : ℝ)) * (ℓ + 2 * A / (m + 1))
      * ((∑ τ, |Yv x τ|) / m.factorial) :=
    mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg hℓ (div_nonneg (mul_nonneg (by norm_num) hA0) (by positivity))))
      (div_nonneg hSY hF.le)
  have fin := arith (div_nonneg hSI hF.le) hc (by positivity : (0 : ℝ) ≤ 22 * A ^ 2) hη hη2 H2
  rw [eI, eY]
  calc _ ≤ _ := fin
    _ = _ := by ring

end Shepp.Swap

namespace Shepp

variable {m N : ℕ}

open Classical in
/-- Anti-concentration of a permuted sum with small entries, by exchangeable pairs. -/
theorem exists_swap_bound : ∃ C : ℝ, ∀ (m : ℕ) (x : Fin m → ℝ) (A ℓ η : ℝ), 6 ≤ m →
    ∑ j, x j = 0 → ∑ j, x j ^ 2 = 1 → (∀ j, |x j| ≤ A) → 0 ≤ ℓ → 0 < η → η ≤ 1 / 2 →
    avgPerm (fun σ => if |lin x (wt σ)| < ℓ then 1 else 0)
      ≤ (1 + 2 * η) * (3 * (1 + 1 / m) * avgPerm (fun σ => |lin x (wt σ)|)) * (ℓ + 2 * A / (m + 1))
        + C * A ^ 2 / η := by
  refine ⟨11, fun m x A ℓ η hm h0 h2 hA hℓ hη hη2 => ?_⟩
  exact Swap.main hm h0 h2 hA hℓ hη hη2 (fun y => if |y| < ℓ then 1 else 0)
    (fun y h => by simp [h]) (fun y h => by simp [h])

end Shepp
