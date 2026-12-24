import Shepp.Exponents.Cells
import Shepp.Exponents.Exact

/-!
# Soundness of the bounds that the cells use
-/

open MeasureTheory Filter Topology

namespace Shepp.Eval

theorem lk_eq (T i : ℕ) : lk T i = Tab.look T i := rfl

theorem re_eq_SC (n : ℕ) : re n = (n : ℝ) / Tab.SC := by norm_num [re, Tab.SC]

theorem ble_cases (a b : ℕ) : (Nat.ble a b = true ∧ a ≤ b) ∨ (Nat.ble a b = false ∧ b < a) := by
  rcases le_or_gt a b with h | h
  · exact Or.inl ⟨Nat.ble_eq_true_of_le h, h⟩
  · refine Or.inr ⟨?_, h⟩
    rw [← Bool.not_eq_true, Nat.ble_eq]; omega

/-! ### The cosine -/

theorem cosC_sound {w x0 x1 : ℕ} {x : ℝ} (hx : re x0 ≤ x) (hx' : x ≤ re x1) :
    1 + Real.cos (re w * x) ≤ re (cosC w x0 x1) := by
  unfold cosC
  generalize Nat.div (Nat.mul w (Nat.add x0 x1)) 8589934592 = i
  unfold cosC.cosC'
  rcases ble_cases i 4096 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, Bool.cond_true, re_add, lk_eq]
    have h3 := Tab.cos_le (y := re w * x) h2
    rw [Tab.cosHi, ← re_eq_SC] at h3
    refine h3.trans (add_le_add le_rfl ?_)
    have h4 : ((i : ℝ)) / 256 = re (Nat.mul i 4096) := by
      simp only [re, Nat.mul_eq, Nat.cast_mul]; push_cast; ring
    rw [h4, re_mxx, abs_le]
    have h5 := re_sub_le (mulU w x1) (Nat.mul i 4096)
    have h6 := re_sub_le (Nat.mul i 4096) (mulL w x0)
    have h7 := re_mulU w x1
    have h8 := re_mulL w x0
    have h9 := mul_le_mul_of_nonneg_left hx (re_nonneg w)
    have h10 := mul_le_mul_of_nonneg_left hx' (re_nonneg w)
    constructor
    · have := le_max_right (re (Nat.sub (mulU w x1) (Nat.mul i 4096))) (re (Nat.sub (Nat.mul i 4096) (mulL w x0)))
      linarith
    · have := le_max_left (re (Nat.sub (mulU w x1) (Nat.mul i 4096))) (re (Nat.sub (Nat.mul i 4096) (mulL w x0)))
      linarith
  · rw [h1, Bool.cond_false]
    have : re 2097152 = 2 := by norm_num [re]
    rw [this]
    linarith [Real.cos_le_one (re w * x)]

/-! ### Crude bounds of `h` -/

section Crude

variable {h : ℝ → ℝ} {s : ℝ}

theorem hiC_sound {U K s0 s1 : ℕ} {V : ℝ} (hs0 : 0 < s0) (hs : re s0 ≤ s) (hs' : s ≤ re s1)
    (_hV : 0 ≤ V) (hU : V ≤ re U) (b1 : ∀ t, 0 ≤ t → h t ≤ V * s)
    (b2 : ∀ t, 0 ≤ t → h t ≤ V * s - t + re K * t ^ 2 / s)
    (b3 : ∀ t, 0 < t → h t ≤ s ^ 2 / (12 * t)) (b4 : ∀ t, 0 < t → h t ≤ 9 * s ^ 4 / (256 * t ^ 3)) (n : ℕ) :
    h (re n) ≤ re (hiC U K s0 s1 n) := by
  have hsp : 0 < s := (re_pos hs0).trans_le hs
  have hn := re_nonneg n
  unfold hiC
  have hA : V * s ≤ re (mulU U s1) := (mul_le_mul hU hs' hsp.le (re_nonneg _)).trans (re_mulU _ _)
  generalize mulU U s1 = A at hA
  have hq : s ^ 2 ≤ re (mulU s1 s1) := by
    have := (mul_le_mul hs' hs' hsp.le (re_nonneg s1)).trans (re_mulU s1 s1)
    linarith [sq s]
  unfold hiC.hiC'
  rw [re_mn, re_mn]
  refine le_min (le_min ((b1 _ hn).trans hA) ?_) ?_
  · refine (b2 _ hn).trans (le_trans ?_ (re_sub_le _ _))
    rw [re_add]
    have h1 := re_mulU n n
    have h2 := (mul_le_mul_of_nonneg_left h1 (re_nonneg K)).trans (re_mulU K (mulU n n))
    have h3 : re K * re n ^ 2 / s ≤ re (mulU K (mulU n n)) / re s0 := by
      refine div_le_div₀ (re_nonneg _) ?_ (re_pos hs0) hs
      rw [sq]; exact h2
    have h4 := h3.trans (re_divU _ hs0)
    linarith
  · rcases ble_cases 262144 n with ⟨h1, h2⟩ | ⟨h1, -⟩
    swap
    · rw [h1, Bool.cond_false]; exact (b1 _ hn).trans hA
    rw [h1, Bool.cond_true]
    have hnp : 0 < re n := re_pos (by omega)
    generalize mulU s1 s1 = q at hq
    unfold hiC.hiC''
    rw [re_mn]
    refine le_min ?_ ?_
    · refine (b3 _ hnp).trans (le_trans ?_ (re_divU q (Nat.mul_pos (by norm_num) (by omega))))
      rw [re_mul_const]
      push_cast
      gcongr
    · have k1 : 65536 ≤ mulL n n := by
        unfold mulL; rw [ndiv_eq, Nat.le_div_iff_mul_le (by norm_num)]
        exact le_trans (by norm_num) (Nat.mul_le_mul h2 h2)
      have k2 : 0 < mulL n (mulL n n) := by
        unfold mulL at k1 ⊢; rw [ndiv_eq]
        exact Nat.div_pos (le_trans (by norm_num) (Nat.mul_le_mul h2 k1)) (by norm_num)
      refine (b4 _ hnp).trans (le_trans ?_ (re_divU _ (Nat.mul_pos (by norm_num) k2)))
      rw [re_mul_const, re_mul_const]
      push_cast
      have k3 : re (mulL n (mulL n n)) ≤ re n ^ 3 := by
        refine (re_mulL _ _).trans ?_
        have := mul_le_mul_of_nonneg_left (re_mulL n n) hn
        linarith [show re n ^ 3 = re n * (re n * re n) by ring]
      have k4 : s ^ 4 ≤ re (mulU q q) := by
        have := (mul_le_mul hq hq (by positivity) (re_nonneg q)).trans (re_mulU q q)
        linarith [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
      have k5 := re_pos k2
      have k6 := re_nonneg (mulU q q)
      gcongr

theorem loC_sound {s0 : ℕ} (hs : re s0 ≤ s) (h0 : ∀ t, 0 ≤ h t) (b : ∀ t, 0 ≤ t → 0.45 * s - t ≤ h t) (n : ℕ) :
    re (loC s0 n) ≤ h (re n) := by
  unfold loC
  rw [re_sub_eq]
  refine max_le (le_trans ?_ (b _ (re_nonneg n))) (h0 _)
  have h1 := re_mulL 471859 s0
  have h2 : re 471859 ≤ (0.45 : ℝ) := by norm_num [re]
  have h3 := mul_le_mul h2 hs (re_nonneg s0) (by norm_num)
  linarith

theorem loD_sound {K s0 : ℕ} (hK : 0 < K) (hs0 : 0 < s0) (hs : re s0 ≤ s) (h0 : ∀ t, 0 ≤ h t)
    (b : ∀ t, 0 ≤ t → 0.4528 * s - t ≤ h t)
    (b' : ∀ t, 0 ≤ t → t ≤ s / (2 * re K) → re K * (s / (2 * re K) - t) ^ 2 / s ≤ h t) (n : ℕ) :
    re (loD K s0 n) ≤ h (re n) := by
  have hKp := re_pos hK
  have hs0p := re_pos hs0
  have hsp : 0 < s := hs0p.trans_le hs
  unfold loD
  rw [re_mxx, re_sub_eq]
  refine max_le (max_le (le_trans ?_ (b _ (re_nonneg n))) (h0 _)) ?_
  · have h1 := re_mulL 474795 s0
    have h2 : re 474795 ≤ (0.4528 : ℝ) := by norm_num [re]
    have h3 := mul_le_mul h2 hs (re_nonneg s0) (by norm_num)
    linarith
  have hz : re (Nat.sub (divL s0 (Nat.mul 2 K)) n) ≤ max (re s0 / (2 * re K) - re n) 0 := by
    rw [re_sub_eq]
    have := re_divL s0 (b := Nat.mul 2 K) (Nat.mul_pos (by norm_num) hK)
    rw [re_two_mul] at this
    exact max_le_max (by linarith) le_rfl
  generalize Nat.sub (divL s0 (Nat.mul 2 K)) n = z at hz
  unfold loD.loD'
  have h1 : re (mulL K (divL (mulL z z) s0)) ≤ re K * (re z * re z / re s0) :=
    (re_mulL _ _).trans (mul_le_mul_of_nonneg_left ((re_divL _ hs0).trans
      (div_le_div_of_nonneg_right (re_mulL z z) hs0p.le)) hKp.le)
  refine h1.trans ?_
  rcases le_total (re s0 / (2 * re K)) (re n) with h2 | h2
  · rw [max_eq_right (by linarith)] at hz
    have : re z = 0 := le_antisymm hz (re_nonneg z)
    rw [this]
    simpa using h0 (re n)
  rw [max_eq_left (by linarith)] at hz
  have h3 : re s0 / (2 * re K) ≤ s / (2 * re K) := by gcongr
  refine le_trans ?_ (b' _ (re_nonneg n) (h2.trans h3))
  set p := re s0 / (2 * re K) - re n with hp
  have hp0 : 0 ≤ p := by linarith
  have h4 : re z * re z ≤ p ^ 2 := by
    have := mul_le_mul hz hz (re_nonneg z) hp0
    linarith [sq p]
  rw [mul_div_assoc (re K) (_ ^ 2) s]
  refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h4 hs0p.le).trans ?_) hKp.le
  rw [div_le_div_iff₀ hs0p hsp]
  have h5 : s / (2 * re K) - re n = p + (s - re s0) / (2 * re K) := by rw [hp]; field_simp; ring
  have h6 : 2 * re K * p ≤ re s0 := by
    have h7 : 2 * re K * (re s0 / (2 * re K)) = re s0 := by field_simp
    have h8 := mul_nonneg (mul_nonneg zero_le_two hKp.le) (re_nonneg n)
    rw [hp, mul_sub, h7]; linarith
  rw [h5]
  set δ := (s - re s0) / (2 * re K) with hδ
  have h7 : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
  have h8 : s = re s0 + 2 * re K * δ := by rw [hδ]; field_simp; ring
  rw [h8]
  have h9 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hp0 h7)
  have h10 := mul_nonneg hs0p.le (sq_nonneg δ)
  have h11 := mul_nonneg hs0p.le (mul_nonneg hp0 h7)
  nlinarith

end Crude

/-! ### The normal law -/

theorem eta_hi {i : ℕ} (hi : i ≤ 3072) : etaN (i / 1024) ≤ re (lk Tab.etaHiT i) := by
  rw [re_eq_SC, lk_eq]
  exact Tab.eta_le etaN_zero (fun x y hx hy => etaN_sub hx hy) hi

theorem eta_lo {i : ℕ} (hi : i ≤ 3072) : re (lk Tab.etaLoT i) ≤ etaN (i / 1024) := by
  rw [re_eq_SC, lk_eq]
  exact Tab.le_eta etaN_zero (fun x y hx hy => etaN_sub hx hy) hi

theorem hN_div {s : ℝ} (t : ℝ) : hN s t = s * etaN (t / s) := rfl

theorem etaN_anti {x y : ℝ} (h : x ≤ y) : etaN y ≤ etaN x := by
  have := hN_antitone (s := 1) one_pos h
  simpa [hN_div] using this

theorem idx_le (n s : ℕ) (hs : 0 < s) : ((Nat.div (Nat.mul n 1024) s : ℕ) : ℝ) / 1024 ≤ re n / re s := by
  have h1 : n * 1024 / s * s ≤ n * 1024 := Nat.div_mul_le_self _ _
  have h2 : ((n * 1024 / s : ℕ) : ℝ) * s ≤ (n : ℝ) * 1024 := by exact_mod_cast h1
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [re, ndiv_eq, Nat.mul_eq]
  rw [div_div_div_cancel_right₀ (by norm_num), div_le_div_iff₀ (by norm_num) hs']
  exact h2

theorem le_idx (n s : ℕ) (hs : 0 < s) :
    re n / re s ≤ ((Nat.add (Nat.div (Nat.mul n 1024) s) 1 : ℕ) : ℝ) / 1024 := by
  have h1 : n * 1024 < (n * 1024 / s + 1) * s := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hs
  have h2 : (n : ℝ) * 1024 ≤ ((n * 1024 / s + 1 : ℕ) : ℝ) * s := by exact_mod_cast h1.le
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [re, ndiv_eq, Nat.mul_eq, Nat.add_eq]
  rw [div_div_div_cancel_right₀ (by norm_num), div_le_div_iff₀ hs' (by norm_num)]
  exact h2

theorem hiN_sound {s : ℝ} {s1 : ℕ} (hs : 0 < s) (hs' : s ≤ re s1) (n : ℕ) : hN s (re n) ≤ re (hiN s1 n) := by
  have hs1 : 0 < s1 := Nat.pos_of_ne_zero fun h' => by
    subst h'; have : re 0 = 0 := by simp [re]
    linarith
  refine (hN_mono hs hs' _).trans (le_trans ?_ (re_mulU _ _))
  rw [hN_div]
  refine mul_le_mul_of_nonneg_left ((etaN_anti ?_).trans (eta_hi (by rw [mn_eq]; exact min_le_left _ _)))
    (re_nonneg _)
  refine le_trans ?_ (idx_le n s1 hs1)
  rw [mn_eq]
  gcongr
  exact min_le_right _ _

theorem loN_sound {s : ℝ} {s0 : ℕ} (hs0 : 0 < s0) (hs : re s0 ≤ s) (n : ℕ) : re (loN s0 n) ≤ hN s (re n) := by
  have h0 := re_pos hs0
  unfold loN
  have h1 := le_idx n s0 hs0
  generalize Nat.add (Nat.div (Nat.mul n 1024) s0) 1 = i at h1
  unfold loN.loN'
  rcases ble_cases i 3072 with ⟨h2, h3⟩ | ⟨h2, -⟩
  · rw [h2, Bool.cond_true]
    refine (re_mulL _ _).trans (le_trans ?_ (hN_mono h0 hs _))
    rw [hN_div]
    exact mul_le_mul_of_nonneg_left ((eta_lo h3).trans (etaN_anti h1)) h0.le
  · rw [h2, Bool.cond_false]
    simpa [re] using hN_nonneg (h0.le.trans hs) (re n)

/-! ### The density of the normal law and its integral -/

theorem gauss_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : gauss y ≤ gauss x := by
  unfold gauss
  have := pow_le_pow_left₀ hx h 2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.sqrt_nonneg _)

theorem ix_le (n : ℕ) : ((ix n : ℕ) : ℝ) / 1024 ≤ re n := by
  have h1 : ix n * 1024 ≤ n := by
    rw [ix, mn_eq, ndiv_eq]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have h2 : ((ix n : ℕ) : ℝ) * 1024 ≤ n := by exact_mod_cast h1
  unfold re
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

theorem gauss_ix (n : ℕ) : gauss (re n) ≤ re (lk Tab.gaussT (ix n)) := by
  have h : ix n ≤ 3072 := by rw [ix, mn_eq]; exact min_le_left _ _
  refine (gauss_anti (by positivity) (ix_le n)).trans ?_
  rw [re_eq_SC, lk_eq]
  exact Tab.gauss_le h

theorem Phi0_mono : Monotone Φ0 := fun x y h => by
  rw [← sub_nonneg, Φ0_sub]
  exact intervalIntegral.integral_nonneg h fun z _ => by unfold gauss; positivity

theorem Phi0_zero : Φ0 0 = 0 := by
  have := Φ0_neg 0
  rw [neg_zero] at this
  linarith

theorem Phi0_eq (y : ℝ) : Φ0 y = ∫ z in (0 : ℝ)..y, gauss z := by
  rw [← Φ0_sub, Phi0_zero, sub_zero]

theorem Phi0_le_half (y : ℝ) : Φ0 y ≤ 1 / 2 := by
  have h1 : Tendsto Φ0 atTop (𝓝 (1 / 2)) := by
    have := Tab.Phi_tendsto
    refine this.congr fun y => ?_
    rw [Phi0_eq, Tab.Phi]
  exact Phi0_mono.ge_of_tendsto h1 y

theorem phiU_sound (n : ℕ) : Φ0 (re n) ≤ re (phiU n) := by
  unfold phiU
  rcases ble_cases 3145728 n with ⟨h1, -⟩ | ⟨h1, h2⟩
  · rw [h1, Bool.cond_true]
    have : re 524288 = 1 / 2 := by norm_num [re]
    rw [this]; exact Phi0_le_half _
  · rw [h1, Bool.cond_false]
    have h3 : Nat.add (Nat.div n 1024) 1 ≤ 3072 := by
      rw [Nat.add_eq, ndiv_eq]; omega
    have h4 : re n ≤ ((Nat.add (Nat.div n 1024) 1 : ℕ) : ℝ) / 1024 := by
      have h5 : n ≤ (n / 1024 + 1) * 1024 := by omega
      have h6 : (n : ℝ) ≤ ((n / 1024 + 1 : ℕ) : ℝ) * 1024 := by exact_mod_cast h5
      rw [Nat.add_eq, ndiv_eq, re, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    refine (Phi0_mono h4).trans ?_
    rw [Phi0_eq, re_eq_SC, lk_eq]
    exact Tab.phi_le h3

theorem phiL_sound (n : ℕ) : re (lk Tab.phiLoT (ix n)) ≤ Φ0 (re n) := by
  have h : ix n ≤ 3072 := by rw [ix, mn_eq]; exact min_le_left _ _
  refine le_trans ?_ (Phi0_mono (ix_le n))
  rw [Phi0_eq, re_eq_SC, lk_eq]
  exact Tab.le_phi h

/-- `Φ₀ a / a` decreases. -/
theorem Phi0_div_anti {a a' : ℝ} (h0 : 0 < a) (h : a ≤ a') : Φ0 a' / a' ≤ Φ0 a / a := by
  have h0' : 0 < a' := h0.trans_le h
  have hi : ∀ x y : ℝ, IntervalIntegrable gauss volume x y := fun x y =>
    Normal.continuous_gauss.intervalIntegrable x y
  have h1 : a * gauss a ≤ Φ0 a := by
    rw [Phi0_eq]
    have := intervalIntegral.integral_mono_on h0.le (by simp : IntervalIntegrable (fun _ => gauss a) volume 0 a)
      (hi 0 a) fun x hx => gauss_anti hx.1 hx.2
    simpa using this
  have h2 : Φ0 a' - Φ0 a ≤ (a' - a) * gauss a := by
    rw [Φ0_sub]
    have := intervalIntegral.integral_mono_on h (hi a a')
      (by simp : IntervalIntegrable (fun _ => gauss a) volume a a') fun x hx => gauss_anti h0.le hx.1
    simpa using this
  rw [div_le_div_iff₀ h0' h0]
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)
  nlinarith

/-! ### The two density bounds -/

theorem re_146801 : (0.14 : ℝ) ≤ re 146801 := by norm_num [re]

theorem sq_term {a : ℝ} {a1 : ℕ} (ha : 0 ≤ a) (ha' : a ≤ re a1) :
    0.14 * a ^ 2 ≤ re (mulU 146801 (mulU a1 a1)) := by
  have h1 := (mul_le_mul ha' ha' ha (re_nonneg _)).trans (re_mulU a1 a1)
  have h2 := mul_le_mul re_146801 h1 (mul_nonneg ha ha) (re_nonneg _)
  have h3 := re_mulU 146801 (mulU a1 a1)
  rw [sq]; linarith

theorem dA_sound {a : ℝ} {a1 : ℕ} (ha : 0 ≤ a) (ha' : a ≤ re a1) (n : ℕ) :
    gauss (re n) + 0.14 * a ^ 2 ≤ re (dA a1 n) := by
  unfold dA
  rw [re_add]
  exact add_le_add (gauss_ix n) (sq_term ha ha')

theorem dB_num {e t : ℕ} : Φ0 (re t + re e) - Φ0 (re t - re e) ≤ re (dB.dB' t e) := by
  unfold dB.dB'
  have h1 := phiU_sound (Nat.add t e)
  rw [re_add] at h1
  rcases ble_cases e t with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, Bool.cond_true]
    refine le_trans ?_ (re_sub_le _ _)
    have h4 := phiL_sound (Nat.sub t e)
    rw [re_sub_eq, max_eq_left (sub_nonneg.2 (re_le h3))] at h4
    linarith
  · rw [h2, Bool.cond_false, re_add]
    have h4 := phiU_sound (Nat.sub e t)
    rw [re_sub_eq, max_eq_left (sub_nonneg.2 (re_le h3.le)), ← neg_sub, Φ0_neg] at h4
    linarith

theorem dB_sound {a b : ℝ} {a0 a1 b1 : ℕ} (ha0 : 0 < a0) (ha : re a0 ≤ a) (ha' : a ≤ re a1) (hb : 0 ≤ b)
    (hb' : b ≤ re b1) (n : ℕ) :
    (Φ0 (re n + a) - Φ0 (re n - a)) / (2 * a) + 0.14 * b ^ 2 ≤ re (dB a0 a1 b1 n) := by
  have h0 := re_pos ha0
  have hap : 0 < a := h0.trans_le ha
  unfold dB
  rw [re_add]
  refine add_le_add (le_trans ?_ (re_divU _ (Nat.mul_pos (by norm_num) ha0))) (sq_term hb hb')
  rw [re_two_mul]
  rcases ble_cases n 0 with ⟨h1, h2⟩ | ⟨h1, -⟩
  · rw [h1, Bool.cond_true]
    have h3 : n = 0 := by omega
    subst h3
    have h4 : re 0 = 0 := by simp [re]
    have h5 := dB_num (e := a0) (t := 0)
    rw [h4, zero_add, zero_sub, Φ0_neg] at h5 ⊢
    refine le_trans ?_ (div_le_div_of_nonneg_right h5 (by positivity))
    have h6 := Phi0_div_anti h0 ha
    have e1 : ∀ y : ℝ, (Φ0 y - -Φ0 y) / (2 * y) = Φ0 y / y := fun y => by
      rw [sub_neg_eq_add, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
    rw [e1, e1]; exact h6
  · rw [h1, Bool.cond_false]
    refine div_le_div₀ (re_nonneg _) (le_trans ?_ dB_num) (by positivity) (by linarith)
    exact sub_le_sub (Phi0_mono (by linarith)) (Phi0_mono (by linarith))

end Shepp.Eval
