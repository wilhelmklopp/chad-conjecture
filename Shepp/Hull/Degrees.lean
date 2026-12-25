import Shepp.Hull.MainEstimate

/-!
# The choice of the degrees, and Theorem 10
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace Shepp.Hull

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma T_eq_cdf (w : ℝ) : T μ w = 1 - ProbabilityTheory.cdf μ w := by
  rw [ProbabilityTheory.cdf_eq_real, T, ← probReal_compl_eq_one_sub measurableSet_Iic,
    Set.compl_Iic]

lemma T_tendsto_top : Tendsto (T μ) atTop (𝓝 0) := by
  have h := (ProbabilityTheory.tendsto_cdf_atTop μ).const_sub 1
  rw [sub_self] at h
  exact h.congr fun w => (T_eq_cdf μ w).symm

lemma T_tendsto_bot : Tendsto (T μ) atBot (𝓝 1) := by
  have h := (ProbabilityTheory.tendsto_cdf_atBot μ).const_sub 1
  rw [sub_zero] at h
  exact h.congr fun w => (T_eq_cdf μ w).symm

/-- The upper quantile for `0 < p < 1`. -/
lemma exists_quantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ q, T μ q ≤ p ∧ p ≤ μ.real (Set.Ici q) ∧ ∀ w < q, p < T μ w := by
  set S : Set ℝ := {w | T μ w ≤ p} with hS
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((T_tendsto_top μ).eventually (gt_mem_nhds hp0)).exists
    exact ⟨w, hw.le⟩
  have hbd : BddBelow S := by
    obtain ⟨m, hm⟩ := ((T_tendsto_bot μ).eventually (lt_mem_nhds hp1)).exists
    refine ⟨m, fun w hw => ?_⟩
    by_contra h
    exact absurd (hm.trans_le (T_antitone μ (not_le.1 h).le)) (not_lt.2 hw)
  have hlt : ∀ w < sInf S, p < T μ w := fun w hw => not_le.1 fun h => notMem_of_lt_csInf hw hbd h
  refine ⟨sInf S, ?_, ?_, hlt⟩
  · by_contra h
    have h1 := (T_right μ (sInf S)).eventually (lt_mem_nhds (not_le.1 h))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    obtain ⟨w, hw, hw2⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hε)
    have hw3 : sInf S ≤ w := csInf_le hbd hw
    have := h2 (y := w) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hw3
    exact absurd this (not_lt.2 hw)
  · set q := sInf S
    have hI : ⋂ m : ℕ, Set.Ioi (q - 1 / ((m : ℝ) + 1)) = Set.Ici q := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_Ici]
      refine ⟨fun h => ?_, fun h m => ?_⟩
      · by_contra hx
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
        linarith [h m]
      · have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    have hanti : Antitone fun m : ℕ => Set.Ioi (q - 1 / ((m : ℝ) + 1)) := by
      intro m m' h
      refine Set.Ioi_subset_Ioi ?_
      have : (m : ℝ) ≤ m' := by exact_mod_cast h
      have : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (fun m : ℕ => (measurableSet_Ioi (a := q - 1 / ((m : ℝ) + 1))).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hI] at hlim
    have h1 : ENNReal.ofReal p ≤ μ (Set.Ici q) := by
      refine ge_of_tendsto' hlim fun m => ?_
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have h2 := hlt (q - 1 / ((m : ℝ) + 1)) (by linarith)
      simp only [Function.comp_apply]
      rw [← ofReal_T]
      exact ENNReal.ofReal_le_ofReal h2.le
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

/-- Quantiles of the levels `2 ^ (-k)`. -/
theorem exists_quantiles (hT : ∀ w, 0 < T μ w) : ∃ b : ℕ → ℝ, Monotone b ∧ Tendsto b atTop atTop ∧
    ∀ k, 1 ≤ k → T μ (b k) ≤ (1 / 2) ^ k ∧ (1 / 2) ^ k ≤ μ.real (Set.Ici (b k)) ∧
      ∀ w < b k, (1 / 2) ^ k < T μ w := by
  have hex : ∀ k : ℕ, ∃ q, T μ q ≤ (1 / 2) ^ (max k 1) ∧ (1 / 2) ^ (max k 1) ≤ μ.real (Set.Ici q) ∧
      ∀ w < q, (1 / 2) ^ (max k 1) < T μ w := fun k =>
    exists_quantile μ (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by have := le_max_right k 1; omega))
  choose b h1 h2 h3 using hex
  refine ⟨b, ?_, ?_, fun k hk => ?_⟩
  · intro k k' hkk
    by_contra h
    have h4 := h3 k (b k') (not_le.1 h)
    have h5 : ((1 : ℝ) / 2) ^ (max k' 1) ≤ (1 / 2) ^ (max k 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (max_le_max_right 1 hkk)
    linarith [h1 k']
  · refine tendsto_atTop.2 fun w => ?_
    have h4 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [h4.eventually (gt_mem_nhds (hT w)), eventually_ge_atTop 1] with k hk hk1
    by_contra h
    have h5 := T_antitone μ (not_le.1 h).le
    have h6 := h1 k
    rw [max_eq_left hk1] at h6
    linarith
  · have := h1 k
    have := h2 k
    have := h3 k
    simp only [max_eq_left hk] at *
    exact ⟨by assumption, by assumption, by assumption⟩

theorem frequently_big_step {W : ℕ → ℝ} (hpos : ∀ k, 0 < W k) (hmono : Monotone W)
    (hsum : ¬ Summable fun k => 4 ^ k * (W (k + 1) - W k)) :
    ∃ᶠ k : ℕ in atTop, W (k + 1) / (4 ^ k * (k : ℝ) ^ 2) ≤ W (k + 1) - W k := by
  intro hcon
  apply hsum
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hcon.and (eventually_ge_atTop 1))
  have hstep : ∀ k, K ≤ k → W (k + 1) - W k < W (k + 1) / (4 ^ k * (k : ℝ) ^ 2) :=
    fun k hk => not_le.1 (hK k hk).1
  have hk1 : ∀ k, K ≤ k → (1 : ℝ) ≤ k := fun k hk => by exact_mod_cast (hK k hk).2
  -- `W k * (1 + 1 / k)` decreases
  have hdec : ∀ k, K ≤ k → W (k + 1) * (1 + 1 / ((k : ℝ) + 1)) ≤ W k * (1 + 1 / (k : ℝ)) := by
    intro k hk
    have h1 := hk1 k hk
    have h0 : (0 : ℝ) < k := by linarith
    have h4 : ((k : ℝ) + 1) ^ 2 ≤ 4 ^ k * (k : ℝ) ^ 2 := by
      have h5 : (4 : ℝ) ≤ 4 ^ k := by
        calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
          _ ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (hK k hk).2
      nlinarith [sq_nonneg (k : ℝ)]
    have h6 : W (k + 1) / (4 ^ k * (k : ℝ) ^ 2) ≤ W (k + 1) / ((k : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (hpos _).le (by positivity) h4
    have h7 : W (k + 1) * (1 - 1 / ((k : ℝ) + 1) ^ 2) ≤ W k := by
      have := hstep k hk
      rw [mul_sub, mul_one, mul_one_div]
      linarith
    calc W (k + 1) * (1 + 1 / ((k : ℝ) + 1))
        = W (k + 1) * (1 - 1 / ((k : ℝ) + 1) ^ 2) * (1 + 1 / (k : ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)
  set C := W K * (1 + 1 / (K : ℝ)) with hC
  have hbd : ∀ m : ℕ, W (K + m) * (1 + 1 / ((K + m : ℕ) : ℝ)) ≤ C := by
    intro m
    induction m with
    | zero => simp [hC]
    | succ m ih =>
      refine le_trans ?_ ih
      have := hdec (K + m) (Nat.le_add_right _ _)
      rw [← add_assoc]
      push_cast at this ⊢
      exact this
  have hW : ∀ k, K ≤ k → W k ≤ C := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine le_trans ?_ (hbd m)
    have : 0 ≤ 1 / ((K + m : ℕ) : ℝ) := by positivity
    nlinarith [hpos (K + m)]
  have hs : Summable fun k : ℕ => C * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  have h0 : (0 : ℝ) < k := by linarith [hk1 k hk]
  have h1 : 0 ≤ W (k + 1) - W k := sub_nonneg.2 (hmono (Nat.le_succ k))
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := (hstep k hk).le.trans
    (div_le_div_of_nonneg_right (hW (k + 1) (hk.trans (Nat.le_succ k))) (by positivity))
  calc (4 : ℝ) ^ k * (W (k + 1) - W k) ≤ 4 ^ k * (C / (4 ^ k * (k : ℝ) ^ 2)) := by gcongr
    _ = _ := by field_simp

omit [IsProbabilityMeasure μ] in
/-- All rising edges, by five kinds. -/
lemma meanPos_split {n : ℕ} (u a b : ℝ) : meanPos μ n (fun _ _ _ => True)
    ≤ meanPos μ n (fun i _ _ => i = 0) + meanPos μ n (fun i _ y => y i ≤ u)
      + meanPos μ n (fun _ j y => a < y j) + meanPos μ n (fun i j y => line y i j n < b)
      + meanPos μ n (fun i j y => i ≠ 0 ∧ u < y i ∧ y j ≤ a ∧ b ≤ line y i j n) := by
  unfold meanPos
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add_left
    ((measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _)) _)) _))
  rintro y ⟨h1, h2, -⟩
  by_cases c1 : i = 0
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2, c1⟩)))
  by_cases c2 : y i ≤ u
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2, c2⟩)))
  by_cases c3 : a < y j
  · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, c3⟩))
  by_cases c4 : line y i j n < b
  · exact Or.inl (Or.inr ⟨h1, h2, c4⟩)
  · exact Or.inr ⟨h1, h2, c1, not_le.1 c2, not_lt.1 c3, not_lt.1 c4⟩

/-- The bound for one degree. -/
lemma expectedEdges_bound (hT : ∀ w, 0 < T μ w) {n : ℕ} {u a b : ℝ} (hua : u < a) (hab : a < b) :
    expectedEdges μ n ≤ 2 * (1 + 1 / T μ u + 2 * Real.log (1 + (n + 1) * T μ a)
      + n * (1 - μ.real (Set.Ici b)) ^ (n + 1)
      + Real.exp (2 * T μ u) * (1 + Real.log (V μ b u / V μ b a) / 4)) + 1 := by
  have p2 : 0 ≤ 1 / T μ u := by have := hT u; positivity
  have p3 : 0 ≤ 2 * Real.log (1 + (n + 1) * T μ a) := by
    have := (hT a).le
    have : 0 ≤ Real.log (1 + (n + 1) * T μ a) := Real.log_nonneg (by
      have : 0 ≤ ((n : ℝ) + 1) * T μ a := by positivity
      linarith)
    linarith
  have p4 : 0 ≤ (n : ℝ) * (1 - μ.real (Set.Ici b)) ^ (n + 1) :=
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (sub_nonneg.2 measureReal_le_one) _)
  have p5 : 0 ≤ Real.exp (2 * T μ u) * (1 + Real.log (V μ b u / V μ b a) / 4) := by
    have : 0 ≤ Real.log (V μ b u / V μ b a) :=
      Real.log_nonneg ((one_le_div (V_pos μ hT hab)).2 (V_antitone μ b hua.le))
    positivity
  have h1 : meanPos μ n (fun _ _ _ => True) ≤ ENNReal.ofReal (1 + 1 / T μ u
      + 2 * Real.log (1 + (n + 1) * T μ a) + n * (1 - μ.real (Set.Ici b)) ^ (n + 1)
      + Real.exp (2 * T μ u) * (1 + Real.log (V μ b u / V μ b a) / 4)) := by
    rw [ENNReal.ofReal_add (by positivity) p5, ENNReal.ofReal_add (by positivity) p4,
      ENNReal.ofReal_add (by positivity) p3, ENNReal.ofReal_add zero_le_one p2, ENNReal.ofReal_one]
    exact (meanPos_split μ u a b).trans (add_le_add (add_le_add (add_le_add (add_le_add
      (meanPos_zero μ) (meanPos_low μ (hT u))) (meanPos_high μ a)) (meanPos_short μ b))
        (meanPos_main μ hua hab hT))
  have p : 0 ≤ 1 + 1 / T μ u + 2 * Real.log (1 + (n + 1) * T μ a)
      + n * (1 - μ.real (Set.Ici b)) ^ (n + 1)
      + Real.exp (2 * T μ u) * (1 + Real.log (V μ b u / V μ b a) / 4) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine (expectedEdges_le μ n).trans ?_
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  gcongr

/-- The degree that belongs to `k`. -/
def degN (k : ℕ) : ℕ := k ^ 2 * 2 ^ (k + 1)

lemma short_bound {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : (1 / 2) ^ (k + 1) ≤ p) (hp1 : p ≤ 1) :
    (degN k : ℝ) * (1 - p) ^ (degN k + 1) ≤ 4 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : (1 - p) ^ (degN k + 1) ≤ (1 - p) ^ degN k :=
    pow_le_pow_of_le_one h0 (by have : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
                                linarith) (Nat.le_succ _)
  have hdeg : (degN k : ℝ) = (k : ℝ) ^ 2 * 2 ^ (k + 1) := by simp [degN]
  have h2 : (1 - p) ^ degN k ≤ Real.exp (-(k : ℝ) ^ 2) := by
    have h3 : 1 - p ≤ Real.exp (-(1 / 2) ^ (k + 1)) := by
      linarith [Real.add_one_le_exp (-((1 : ℝ) / 2) ^ (k + 1))]
    refine (pow_le_pow_left₀ h0 h3 _).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul, hdeg]
    congr 1
    rw [mul_neg, mul_assoc, ← mul_pow]
    norm_num
  have h4 : (2 : ℝ) ^ (k + 1) ≤ 2 * Real.exp k := by
    have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h6 : (2 : ℝ) ^ k ≤ Real.exp k := by
      calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h5 k
        _ = Real.exp k := by rw [← Real.exp_natCast_mul, mul_one]
    rw [pow_succ]; linarith
  have h7 : (k : ℝ) ^ 2 ≤ 2 * Real.exp ((k : ℝ) ^ 2 / 2) := by
    linarith [Real.add_one_le_exp ((k : ℝ) ^ 2 / 2)]
  have h8 : Real.exp ((k : ℝ) ^ 2 / 2) * Real.exp k * Real.exp (-(k : ℝ) ^ 2) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith
  calc (degN k : ℝ) * (1 - p) ^ (degN k + 1) ≤ degN k * Real.exp (-(k : ℝ) ^ 2) := by
        gcongr; exact h1.trans h2
    _ = (k : ℝ) ^ 2 * 2 ^ (k + 1) * Real.exp (-(k : ℝ) ^ 2) := by rw [hdeg]
    _ ≤ (2 * Real.exp ((k : ℝ) ^ 2 / 2)) * (2 * Real.exp k) * Real.exp (-(k : ℝ) ^ 2) := by gcongr
    _ = 4 * (Real.exp ((k : ℝ) ^ 2 / 2) * Real.exp k * Real.exp (-(k : ℝ) ^ 2)) := by ring
    _ ≤ 4 := by linarith

lemma log_degN {k : ℕ} (hk : 1 ≤ k) :
    Real.log (degN k) = 2 * Real.log k + (k + 1) * Real.log 2 := by
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have hdeg : (degN k : ℝ) = (k : ℝ) ^ 2 * 2 ^ (k + 1) := by simp [degN]
  rw [hdeg, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

/-- The bound along the good degrees. -/
lemma expectedEdges_degN_le (hT : ∀ w, 0 < T μ w) {u : ℝ} {b : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hub : u < b k) (hbb : b k < b (k + 1)) (h1 : T μ (b k) ≤ (1 / 2) ^ k)
    (h2 : (1 / 2) ^ (k + 1) ≤ μ.real (Set.Ici (b (k + 1))))
    (hgood : V μ (b (k + 1)) u / (4 ^ k * (k : ℝ) ^ 2) ≤ V μ (b (k + 1)) (b k)) :
    expectedEdges μ (degN k) ≤ Real.exp (2 * T μ u) * Real.log (degN k)
      + (11 + 2 / T μ u + 2 * Real.exp (2 * T μ u) + 4 * Real.log 4 + 8 * Real.log k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hdeg : (degN k : ℝ) = (k : ℝ) ^ 2 * 2 ^ (k + 1) := by simp [degN]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hE := Real.exp_pos (2 * T μ u)
  refine (expectedEdges_bound μ hT hub hbb).trans ?_
  have a3 : Real.log (1 + ((degN k : ℝ) + 1) * T μ (b k)) ≤ Real.log 4 + 2 * Real.log k := by
    have e : Real.log 4 + 2 * Real.log k = Real.log (4 * (k : ℝ) ^ 2) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [e]
    have hT0 := (hT (b k)).le
    refine Real.log_le_log (by positivity) ?_
    have h3 : ((degN k : ℝ) + 1) * T μ (b k) ≤ ((degN k : ℝ) + 1) * (1 / 2) ^ k := by gcongr
    have h4 : (degN k : ℝ) * (1 / 2) ^ k = 2 * (k : ℝ) ^ 2 := by
      have h6 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
      have h7 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
      rw [hdeg, h7]
      linear_combination 2 * (k : ℝ) ^ 2 * h6
    have h5 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have a4 := short_bound hk h2 measureReal_le_one
  have a5 : Real.log (V μ (b (k + 1)) u / V μ (b (k + 1)) (b k))
      ≤ 2 * k * Real.log 2 + 2 * Real.log k := by
    have hV := V_pos μ hT hbb
    have hV' := V_pos μ hT (hub.trans hbb)
    have e : 2 * k * Real.log 2 + 2 * Real.log k = Real.log (4 ^ k * (k : ℝ) ^ 2) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)] at hgood
    rw [div_le_iff₀ hV]
    linarith
  have a6 := log_degN (k := k) (by omega)
  have a7 : 2 * (Real.exp (2 * T μ u) *
      (1 + Real.log (V μ (b (k + 1)) u / V μ (b (k + 1)) (b k)) / 4))
        ≤ Real.exp (2 * T μ u) * Real.log (degN k) + 2 * Real.exp (2 * T μ u) := by
    have h9 : 2 * (1 + Real.log (V μ (b (k + 1)) u / V μ (b (k + 1)) (b k)) / 4)
        ≤ Real.log (degN k) + 2 := by
      rw [a6]; linarith
    have := mul_le_mul_of_nonneg_left h9 hE.le
    linarith
  have e2 : 2 * (1 / T μ u) = 2 / T μ u := by ring
  linarith

theorem liminf_le_exp (hT : ∀ w, 0 < T μ w) (u : ℝ) :
    liminf (fun n : ℕ => ((expectedEdges μ n / Real.log n : ℝ) : EReal)) atTop
      ≤ ((Real.exp (2 * T μ u) : ℝ) : EReal) := by
  obtain ⟨b, hbm, hbt, hb⟩ := exists_quantiles μ hT
  -- the good `k`
  set W : ℕ → ℝ := fun k => V μ (max (b k) (u + 1)) u with hW
  have hWpos : ∀ k, 0 < W k := fun k => V_pos μ hT (by
    have := le_max_right (b k) (u + 1); linarith)
  have hVadd : ∀ x y z : ℝ, V μ z x - V μ y x = V μ z y := fun x y z => by
    have := intervalIntegral.integral_add_adjacent_intervals (T_sq_int μ x y) (T_sq_int μ y z)
    unfold V; linarith
  have hWmono : Monotone W := by
    intro k k' h
    have h1 : max (b k) (u + 1) ≤ max (b k') (u + 1) := max_le_max_right _ (hbm h)
    have := V_nonneg μ h1
    rw [← hVadd u] at this
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hbt.eventually_ge_atTop (u + 1)).and
    (eventually_ge_atTop 2))
  have hWb : ∀ k, K ≤ k → W k = V μ (b k) u := fun k hk => by
    simp only [hW]; rw [max_eq_left (hK k hk).1]
  have hD : ∀ k, K ≤ k → W (k + 1) - W k = V μ (b (k + 1)) (b k) := fun k hk => by
    rw [hWb k hk, hWb (k + 1) (hk.trans (Nat.le_succ k)), hVadd]
  have hDge : ∀ k, K ≤ k → (b (k + 1) - b k) / 4 ≤ 4 ^ k * (W (k + 1) - W k) := by
    intro k hk
    rw [hD k hk]
    have hle := hbm (Nat.le_succ k)
    have h1 : ∫ _ in b k..b (k + 1), ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤ V μ (b (k + 1)) (b k) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const
        (T_sq_int μ _ _) fun w hw => ?_
      have := (hb (k + 1) (by omega)).2.2 w hw.2
      gcongr
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = 1 / 4 := by
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    calc (b (k + 1) - b k) / 4
        = 4 ^ k * ((b (k + 1) - b k) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) := by
          rw [mul_left_comm, h2]; ring
      _ ≤ _ := by gcongr
  have hns : ¬ Summable fun k => 4 ^ k * (W (k + 1) - W k) := by
    intro hs
    have hs2 : Summable fun k => (b (k + 1) - b k) / 4 := by
      refine Summable.of_norm_bounded_eventually_nat hs ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      have : 0 ≤ b (k + 1) - b k := sub_nonneg.2 (hbm (Nat.le_succ k))
      rw [Real.norm_of_nonneg (by positivity)]
      exact hDge k hk
    have hlim := hs2.hasSum.tendsto_sum_nat
    have h1 : Tendsto (fun m => ∑ k ∈ range m, (b (k + 1) - b k) / 4) atTop atTop := by
      have e : (fun m => ∑ k ∈ range m, (b (k + 1) - b k) / 4) = fun m => (b m - b 0) / 4 := by
        funext m; rw [← sum_div, sum_range_sub]
      rw [e]
      exact (tendsto_atTop_add_const_right _ (-b 0) hbt).atTop_div_const (by norm_num)
    exact not_tendsto_nhds_of_tendsto_atTop h1 _ hlim
  have hfreq := frequently_big_step hWpos hWmono hns
  -- the error term
  set A : ℝ := 11 + 2 / T μ u + 2 * Real.exp (2 * T μ u) + 4 * Real.log 4 with hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc => ?_
  have hc' : Real.exp (2 * T μ u) < c := EReal.coe_lt_coe_iff.1 hc
  have herr : ∀ᶠ k : ℕ in atTop, A + 8 * Real.log k
      ≤ (c - Real.exp (2 * T μ u)) * Real.log 2 * k := by
    have hε : 0 < (c - Real.exp (2 * T μ u)) * Real.log 2 := mul_pos (sub_pos.2 hc') hl2
    set ε := (c - Real.exp (2 * T μ u)) * Real.log 2
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
      (show 0 < ε / 16 by positivity)
    filter_upwards [h1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * A / ε)]
      with k hk1 hk2
    simp only [Function.comp_apply, id, Real.norm_eq_abs, Nat.abs_cast] at hk1
    have h3 := (le_abs_self _).trans hk1
    rw [div_le_iff₀ hε] at hk2
    linarith
  have hfr : ∃ᶠ k : ℕ in atTop, ((expectedEdges μ (degN k) / Real.log (degN k) : ℝ) : EReal)
      ≤ (c : EReal) := by
    refine (hfreq.and_eventually (herr.and (eventually_ge_atTop K))).mono ?_
    rintro k ⟨hg, he, hk⟩
    have hk2 := (hK k hk).2
    have hub : u < b k := by linarith [(hK k hk).1]
    rw [hD k hk, hWb (k + 1) (hk.trans (Nat.le_succ k))] at hg
    have hbb : b k < b (k + 1) := by
      refine lt_of_le_of_ne (hbm (Nat.le_succ k)) fun e => ?_
      have hp : 0 < V μ (b (k + 1)) u := V_pos μ hT (hub.trans_le (hbm (Nat.le_succ k)))
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have h5 : 0 < V μ (b (k + 1)) u / (4 ^ k * (k : ℝ) ^ 2) := by positivity
      have h6 : V μ (b (k + 1)) (b k) = 0 := by rw [V, ← e, intervalIntegral.integral_same]
      linarith
    have hbd := expectedEdges_degN_le μ hT hk2 hub hbb (hb k (by omega)).1
      (hb (k + 1) (by omega)).2.1 hg
    have hlog := log_degN (k := k) (by omega)
    have hlk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hge : Real.log 2 * k ≤ Real.log (degN k) := by rw [hlog]; linarith
    have hpos : 0 < Real.log (degN k) := lt_of_lt_of_le (by positivity) hge
    refine EReal.coe_le_coe_iff.2 ?_
    rw [div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hge (sub_pos.2 hc').le
    linarith
  have hdt : Tendsto degN atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    simp only [id, degN]
    nlinarith
  exact liminf_le_of_frequently_le' (hdt.frequently hfr)

/-- **Theorem 10** of the paper (Theorem C of the supplement): for iid heights that are not bounded
above, the mean number of edges of the least concave majorant, divided by `log n`, has lower limit
at most `1`. -/
theorem liminf_expectedEdges_le (hT : ∀ u : ℝ, 0 < μ (Set.Ioi u)) :
    liminf (fun n : ℕ => ((expectedEdges μ n / Real.log n : ℝ) : EReal)) atTop ≤ 1 := by
  have hT' : ∀ w, 0 < T μ w := fun w =>
    ENNReal.toReal_pos (hT w).ne' (measure_ne_top _ _)
  have h1 : Tendsto (fun u => ((Real.exp (2 * T μ u) : ℝ) : EReal)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun u => Real.exp (2 * T μ u)) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp ((T_tendsto_top μ).const_mul 2)
      simpa [Function.comp_def] using this
    have := (continuous_coe_real_ereal.tendsto 1).comp h2
    simpa [Function.comp_def] using this
  exact ge_of_tendsto' h1 fun u => liminf_le_exp μ hT' u

end Shepp.Hull
