import Shepp.Gauss.Simple

/-!
# Simple zeros are found on fine grids

The number of simple zeros in an interval is at most the number of cells of a fine grid at whose two
ends the function has opposite signs.
-/

open Finset Filter Topology

namespace Shepp.Gauss

/-- At a simple zero the function changes its sign, also after a strictly increasing substitution. -/
theorem sign_change {f g : ℝ → ℝ} (hg : StrictMono g) (hgc : Continuous g) {z d : ℝ}
    (hf : HasDerivAt f d (g z)) (hd : d ≠ 0) (h0 : f (g z) = 0) :
    ∃ ε > 0, ∀ s t, z - ε < s → s < z → z < t → t < z + ε → f (g s) * f (g t) < 0 := by
  have h1 : ∀ᶠ x in 𝓝[≠] (g z), 0 < slope f (g z) x * d :=
    ((hasDerivAt_iff_tendsto_slope.1 hf).mul_const d).eventually
      (lt_mem_nhds (mul_self_pos.2 hd))
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (hgc.continuousAt.eventually h1)
  refine ⟨ε, hε, fun s t hs1 hs2 ht1 ht2 => ?_⟩
  have e : ∀ x, f x = slope f (g z) x * (x - g z) := by
    intro x
    rcases eq_or_ne x (g z) with rfl | hx
    · simp [h0]
    · rw [slope_def_field, h0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.2 hx)]
  have k1 := h2 (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) (hg hs2).ne
  have k2 := h2 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) (hg ht1).ne'
  have k3 : 0 < slope f (g z) (g s) * slope f (g z) (g t) := by
    have k4 := mul_pos k1 k2
    have k5 : 0 < d * d := mul_self_pos.2 hd
    by_contra k6
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 k6)) k5.le]
  rw [e (g s), e (g t)]
  have k7 : 0 < (g z - g s) * (g t - g z) := mul_pos (sub_pos.2 (hg hs2)) (sub_pos.2 (hg ht1))
  nlinarith [mul_pos k3 k7]

/-- On all sufficiently fine grids each point of `Z` has a cell of its own with a sign change. -/
theorem eventually_card_le {F : ℝ → ℝ} (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z ∧ z < 1)
    (hZ0 : ∀ z ∈ Z, F z = 0) (hgrid : ∀ M i : ℕ, F ((i : ℝ) / M) ≠ 0)
    (hs : ∀ z ∈ Z, ∃ ε > 0, ∀ s t, z - ε < s → s < z → z < t → t < z + ε → F s * F t < 0) :
    ∀ᶠ M : ℕ in atTop,
      #Z ≤ #((range M).filter fun i : ℕ => F ((i : ℝ) / M) * F (((i + 1 : ℕ) : ℝ) / M) < 0) := by
  classical
  have hlim : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : ∀ᶠ M : ℕ in atTop, ∀ z ∈ Z, ∃ ε > 1 / (M : ℝ),
      ∀ s t, z - ε < s → s < z → z < t → t < z + ε → F s * F t < 0 := by
    rw [eventually_all_finset]
    intro z hz
    obtain ⟨ε, hε, h⟩ := hs z hz
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with M hM
    exact ⟨ε, hM, h⟩
  have h2 : ∀ᶠ M : ℕ in atTop, ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 1 / (M : ℝ) < |z - z'| := by
    rw [eventually_all_finset]
    intro z _
    rw [eventually_all_finset]
    intro z' _
    by_cases h : z = z'
    · exact Eventually.of_forall fun M h' => absurd h h'
    · filter_upwards [hlim.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 h)))] with M hM _
      exact hM
  filter_upwards [h1, h2, eventually_gt_atTop 0] with M h1 h2 hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ z ∈ Z, ((⌊z * M⌋₊ : ℕ) : ℝ) / M < z ∧ z < ((⌊z * M⌋₊ + 1 : ℕ) : ℝ) / M := by
    intro z hz
    have a1 := Nat.floor_le (mul_nonneg (hZ z hz).1.le hM'.le)
    have a2 := Nat.lt_floor_add_one (z * M)
    constructor
    · refine lt_of_le_of_ne ((div_le_iff₀ hM').2 a1) fun h => hgrid M ⌊z * M⌋₊ ?_
      rw [h]; exact hZ0 z hz
    · rw [lt_div_iff₀ hM']; exact_mod_cast a2
  have hstep : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) / M = (i : ℝ) / M + 1 / M := by
    intro i; push_cast; ring
  refine card_le_card_of_injOn (fun z => ⌊z * M⌋₊) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
  · obtain ⟨ε, hε, h⟩ := h1 z hz
    obtain ⟨b1, b2⟩ := hfl z hz
    rw [mem_coe, mem_filter, mem_range]
    refine ⟨?_, h _ _ ?_ b1 b2 ?_⟩
    · have : (⌊z * M⌋₊ : ℝ) < M := by
        have := (div_lt_iff₀ hM').1 b1
        have := mul_lt_mul_of_pos_right (hZ z hz).2 hM'
        linarith
      exact_mod_cast this
    · rw [hstep] at b2; linarith
    · rw [hstep]; linarith
  · by_contra hne
    have c1 := h2 z hz z' hz' hne
    obtain ⟨b1, b2⟩ := hfl z hz
    obtain ⟨b1', b2'⟩ := hfl z' hz'
    simp only at h
    rw [h, hstep] at b2
    rw [h] at b1
    rw [hstep] at b2'
    have : |z - z'| < 1 / (M : ℝ) := by rw [abs_lt]; constructor <;> linarith
    linarith

end Shepp.Gauss
