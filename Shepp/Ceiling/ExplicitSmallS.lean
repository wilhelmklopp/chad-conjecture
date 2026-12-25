import Shepp.Ceiling.ExplicitLargeS2

/-! # Only small magnitudes: the error with the sharp variance -/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace SmallEntries

/-- The mean absolute value for ranks against uniform variables, with the exact variance. -/
theorem avg_abs_le_sharp (hm : 1 ≤ m) (v : Fin m → ℝ) :
    avgPerm (fun σ => |lin v (wt σ)|)
      ≤ ∫ u, |lin v u| ∂(cube m) + √((∑ j, v j ^ 2 + (∑ j, v j) ^ 2) / (3 * ((m : ℝ) + 1))) := by
  obtain ⟨ρ, h1, h2, h3⟩ := Coupling.exists_ranks_eq hm
  have mY := Coupling.measurable_comp_rank h1 fun σ => lin v (wt σ)
  have iX : Integrable (fun u => |lin v u|) (cube m) :=
    Coupling.integrable_of_bdd (measurable_abs.comp (Coupling.measurable_lin v)) (∑ j, |v j|)
      fun u hu => by rw [abs_abs]; exact Coupling.abs_lin_le v hu
  have iY : Integrable (fun u => |lin v (wt (ρ u))|) (cube m) :=
    Coupling.integrable_of_bdd (measurable_abs.comp mY) (∑ j, |v j|) fun u _ => by
      rw [abs_abs]; exact Coupling.abs_lin_le v (Coupling.abs_wt_le (ρ u))
  have iW : Integrable (fun u => |lin v u - lin v (wt (ρ u))|) (cube m) :=
    Coupling.integrable_of_bdd (measurable_abs.comp ((Coupling.measurable_lin v).sub mY))
      (2 * ∑ j, |v j|) fun u hu => by
        rw [abs_abs]
        refine (abs_sub _ _).trans ?_
        linarith [Coupling.abs_lin_le v hu, Coupling.abs_lin_le v (Coupling.abs_wt_le (ρ u))]
  rw [← Coupling.integral_comp_rank h1 h2 fun σ => |lin v (wt σ)|, ← h3 v]
  calc ∫ u, |lin v (wt (ρ u))| ∂cube m
      ≤ ∫ u, (|lin v u| + |lin v u - lin v (wt (ρ u))|) ∂cube m :=
        integral_mono iY (iX.add iW) fun u => by
          show |lin v (wt (ρ u))| ≤ |lin v u| + |lin v u - lin v (wt (ρ u))|
          have := abs_sub (lin v u) (lin v u - lin v (wt (ρ u)))
          rwa [sub_sub_cancel] at this
    _ = ∫ u, |lin v u| ∂cube m + ∫ u, |lin v u - lin v (wt (ρ u))| ∂cube m := integral_add iX iW
    _ ≤ _ := add_le_add le_rfl
        (Coupling.integral_abs_le_sqrt iW (Coupling.integrable_diff_sq h1 v))

/-- The factor of `h` before division by `1 - η`. -/
theorem factor_arith {θ y M S d F : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 7712 / 10000) (hy : y = θ ^ 7)
    (hM0 : 0 ≤ M) (hM : M ≤ 7165 / 10000) (hS1 : S ≤ 1) (hS : 9554 / 10000 ≤ S) (hd0 : 0 < d)
    (hd : S - 6 / 10000 * y ≤ d ^ 2) (hd' : 9554 / 10000 ≤ d ^ 2)
    (hF : d * F ≤ 2 / 3 * M * (S / (1 - 26 / 10 * y * M)) + 578 / 1000 * θ ^ 12) :
    (1 + θ ^ 24) * (3 * F / d) ≤ 2 * M + 435 / 100 * y := by
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 16225 / 100000 := by
    rw [hy]; exact (pow_le_pow_left₀ hθ0.le hθ1 7).trans (by norm_num)
  have h12 : θ ^ 12 ≤ 2729 / 10000 * y := by
    have := Comparison.pow_le_mul' hθ0 hθ1 7 5
    rw [← hy] at this; norm_num at this ⊢; linarith
  have h24 : θ ^ 24 ≤ 121 / 10000 * y := by
    have := Comparison.pow_le_mul' hθ0 hθ1 7 17
    rw [← hy] at this; norm_num at this ⊢; linarith
  have h24' : 0 < θ ^ 24 := by positivity
  have hyM : y * M ≤ 7165 / 10000 * y := by nlinarith
  have hx : 0 < 1 - 26 / 10 * y * M := by nlinarith
  -- `1 / (1 - x) ≤ 1 + 2.6704 y`
  have e1 : S / (1 - 26 / 10 * y * M) ≤ S * (1 + 26704 / 10000 * y) := by
    rw [div_le_iff₀ hx]
    have : 1 ≤ (1 + 26704 / 10000 * y) * (1 - 26 / 10 * y * M) := by
      have h1 : 1 - 18629 / 10000 * y ≤ 1 - 26 / 10 * y * M := by linarith
      have h2 : 1 ≤ (1 + 26704 / 10000 * y) * (1 - 18629 / 10000 * y) := by nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * ((1 + 26704 / 10000 * y) * (1 - 26 / 10 * y * M)) :=
        mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have hSd : S ≤ d ^ 2 * (1 + 7 / 10000 * y) := by nlinarith
  -- `3 F / d ≤ 2 M + 4.323 y`
  have e2 : 3 * F / d ≤ 2 * M + 4324 / 1000 * y := by
    have h0 : 3 * F / d = 3 * (d * F) / d ^ 2 := by field_simp
    rw [h0, div_le_iff₀ (by positivity)]
    have h1 : 3 * (d * F) ≤ 2 * M * (S * (1 + 26704 / 10000 * y)) + 1734 / 1000 * θ ^ 12 := by
      have := mul_le_mul_of_nonneg_left e1 hM0
      linarith
    have h2 : 2 * M * (S * (1 + 26704 / 10000 * y))
        ≤ 2 * M * (d ^ 2 * (1 + 7 / 10000 * y) * (1 + 26704 / 10000 * y)) := by gcongr
    have h3 : (1 + 7 / 10000 * y) * (1 + 26704 / 10000 * y) ≤ 1 + 26715 / 10000 * y := by nlinarith
    have h4 : 2 * M * (d ^ 2 * (1 + 7 / 10000 * y) * (1 + 26704 / 10000 * y))
        ≤ 2 * M * (d ^ 2 * (1 + 26715 / 10000 * y)) := by
      have : d ^ 2 * (1 + 7 / 10000 * y) * (1 + 26704 / 10000 * y)
          = d ^ 2 * ((1 + 7 / 10000 * y) * (1 + 26704 / 10000 * y)) := by ring
      rw [this]
      gcongr
    have h5 : 2 * M * (d ^ 2 * (1 + 26715 / 10000 * y))
        ≤ d ^ 2 * (2 * M + 38283 / 10000 * y) := by
      have : 2 * M * (26715 / 10000 * y) ≤ 38283 / 10000 * y := by nlinarith
      nlinarith [sq_nonneg d]
    have h6 : 1734 / 1000 * θ ^ 12 ≤ d ^ 2 * (4953 / 10000 * y) := by
      have : 9554 / 10000 * (4953 / 10000 * y) ≤ d ^ 2 * (4953 / 10000 * y) := by gcongr
      linarith
    have h7 : d ^ 2 * (38283 / 10000 * y) + d ^ 2 * (4953 / 10000 * y)
        ≤ d ^ 2 * (4324 / 1000 * y) := by
      have : 0 ≤ d ^ 2 * y := by positivity
      linarith
    linarith
  calc (1 + θ ^ 24) * (3 * F / d) ≤ (1 + θ ^ 24) * (2 * M + 4324 / 1000 * y) := by gcongr
    _ ≤ _ := by nlinarith

/-- The arithmetic for one pivotal kick. -/
theorem index_arith {θ y M h G d c p P : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 7712 / 10000) (hy : y = θ ^ 7)
    (hM0 : 0 ≤ M) (hM : M ≤ 7165 / 10000) (h0 : 0 ≤ h) (hh : h ≤ 13 / 10 * y) (hG0 : 0 ≤ G)
    (hG : G ≤ 2 * M + 435 / 100 * y) (hd0 : 0 < d) (hd1 : d ≤ 1) (hc0 : 0 ≤ c)
    (hc : c ≤ 2666 / 1000 * θ ^ 31)
    (hp : (1 - θ / 4) * p ≤ G * (h + d * c) + (3910 / 10000 * θ ^ 13 + 58 / 10 * θ ^ 23))
    (hP : 2 * h * ((1 - 2 * h * M) * M) ≤ P) :
    p - P ≤ h * (445 / 1000 * θ + 807 / 100 * y)
      + (4846 / 10000 * θ ^ 13 + 72 / 10 * θ ^ 23 + 71 / 10 * θ ^ 31) := by
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 16225 / 100000 := by
    rw [hy]; exact (pow_le_pow_left₀ hθ0.le hθ1 7).trans (by norm_num)
  have h13 : 0 < θ ^ 13 := by positivity
  have h23 : 0 < θ ^ 23 := by positivity
  have h31 : 0 < θ ^ 31 := by positivity
  set R := G * (h + d * c) + (3910 / 10000 * θ ^ 13 + 58 / 10 * θ ^ 23) with hR
  have hR0 : 0 ≤ R := by positivity
  have k1 : p ≤ (1 + 31 / 100 * θ) * R := by
    have e1 : 1 ≤ (1 + 31 / 100 * θ) * (1 - θ / 4) := by nlinarith
    have hq : 0 < 1 - θ / 4 := by linarith
    refine le_of_mul_le_mul_left (a := 1 - θ / 4) ?_ hq
    calc (1 - θ / 4) * p ≤ R := hp
      _ = 1 * R := (one_mul R).symm
      _ ≤ ((1 + 31 / 100 * θ) * (1 - θ / 4)) * R := mul_le_mul_of_nonneg_right e1 hR0
      _ = _ := by ring
  have k2 : (1 + 31 / 100 * θ) * G ≤ 2 * M + 445 / 1000 * θ + 539 / 100 * y := by
    calc (1 + 31 / 100 * θ) * G ≤ (1 + 31 / 100 * θ) * (2 * M + 435 / 100 * y) := by gcongr
      _ ≤ _ := by
        have a1 : θ * M ≤ 7165 / 10000 * θ := by nlinarith
        have a2 : θ * y ≤ 7712 / 10000 * y := by gcongr
        nlinarith
  have k3 : (1 + 31 / 100 * θ) * (G * (d * c)) ≤ 71 / 10 * θ ^ 31 := by
    have a1 : 1 + 31 / 100 * θ ≤ 12391 / 10000 := by linarith
    have a2 : G ≤ 2139 / 1000 := by linarith
    have a3 : d * c ≤ 2666 / 1000 * θ ^ 31 := (mul_le_of_le_one_left hc0 hd1).trans hc
    calc (1 + 31 / 100 * θ) * (G * (d * c))
        ≤ 12391 / 10000 * (2139 / 1000 * (2666 / 1000 * θ ^ 31)) := by gcongr
      _ ≤ _ := by linarith
  have k4 : (1 + 31 / 100 * θ) * (3910 / 10000 * θ ^ 13 + 58 / 10 * θ ^ 23)
      ≤ 4846 / 10000 * θ ^ 13 + 72 / 10 * θ ^ 23 := by
    calc _ ≤ 12391 / 10000 * (3910 / 10000 * θ ^ 13 + 58 / 10 * θ ^ 23) := by gcongr; linarith
      _ ≤ _ := by linarith
  have k5 : 2 * M * h - 268 / 100 * y * h ≤ P := by
    refine le_trans ?_ hP
    have a1 : M * M ≤ 5134 / 10000 := by nlinarith
    have a2 : h * (M * M) ≤ 13 / 10 * y * (5134 / 10000) :=
      mul_le_mul hh a1 (mul_nonneg hM0 hM0) (by positivity)
    have a3 := mul_le_mul_of_nonneg_left a2 h0
    nlinarith [mul_nonneg hy0.le h0]
  have k6 := mul_le_mul_of_nonneg_right k2 h0
  have e : (1 + 31 / 100 * θ) * R = (1 + 31 / 100 * θ) * G * h + (1 + 31 / 100 * θ) * (G * (d * c))
      + (1 + 31 / 100 * θ) * (3910 / 10000 * θ ^ 13 + 58 / 10 * θ ^ 23) := by rw [hR]; ring
  rw [e] at k1
  linarith

set_option maxHeartbeats 1600000 in
/-- One pivotal kick when all magnitudes are at most `1.3 θ ^ 7`. -/
theorem small_index_sharp {k : ℕ} (hk : 512 ≤ k + 1) (v : Fin (k + 1) → ℝ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 7712 / 10000) (hθ : θ ^ 24 * ((k : ℝ) + 1) = 1) (hv : ∀ j, v j ≠ 0)
    (hvr : ∀ j, |v j| ≤ 13 / 10 * θ ^ 7) (hD1 : 1 - (13 / 10 * θ ^ 7) ^ 2 ≤ ∑ j, v j ^ 2)
    (hD2 : ∑ j, v j ^ 2 + (∑ j, v j) ^ 2 ≤ 1) (hT : |∑ j, v j| ≤ 13 / 10 * θ ^ 7) :
    PD v - PC v ≤ |∑ j, v j| * (445 / 1000 * θ + 807 / 100 * θ ^ 7)
      + (4846 / 10000 * θ ^ 13 + 72 / 10 * θ ^ 23 + 71 / 10 * θ ^ 31) := by
  have hb : ∀ j, 0 < |v j| := fun j => abs_pos.2 (hv j)
  have hk64 : 64 ≤ k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  clear hk
  have h24 : θ ^ 24 = 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast; exact eq_div_of_mul_eq (by positivity) hθ
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set h := |∑ j, v j| with hh
  have h0 : 0 ≤ h := abs_nonneg _
  have hTsq : (∑ j, v j) ^ 2 = h ^ 2 := (sq_abs _).symm
  set S := ∑ j, v j ^ 2 with hS
  set M := dens (fun j => |v j|) 0 with hMdef
  have hM0 : 0 ≤ M := dens_nonneg hb 0
  obtain ⟨y, hy⟩ : ∃ y, y = θ ^ 7 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 16225 / 100000 := by
    rw [hy]; exact (pow_le_pow_left₀ hθ0.le hθ1 7).trans (by norm_num)
  rw [← hy] at hvr hD1 hT ⊢
  have t24 : θ ^ 24 ≤ 197 / 100000 := (pow_le_pow_left₀ hθ0.le hθ1 24).trans (by norm_num)
  have hyy : (13 / 10 * y) ^ 2 ≤ 2743 / 10000 * y := by nlinarith
  have hyy1 : (13 / 10 * y) ^ 2 ≤ 445 / 10000 := by nlinarith
  have hhr : h ^ 2 ≤ (13 / 10 * y) ^ 2 := pow_le_pow_left₀ h0 hT 2
  have hS1 : S ≤ 1 := by nlinarith [sq_nonneg (∑ j, v j)]
  have hS9 : 9555 / 10000 ≤ S := by linarith
  -- the density at zero
  have hSs : 9774 / 10000 ≤ √S := Real.le_sqrt_of_sq_le (by nlinarith)
  have hM : M ≤ 7165 / 10000 := by
    have h2 : ∑ l, |v l| ^ 2 = S := by simp only [sq_abs]; rfl
    have h1 := dens_zero_le hb (fun j => by
      rw [h2]
      have := hvr j
      linarith)
    rw [h2, ← hMdef] at h1
    have h4 : M * (9774 / 10000) ≤ M * √S := mul_le_mul_of_nonneg_left hSs hM0
    linarith
  -- the scale
  have hTm : h ^ 2 / ((k + 1 : ℕ) : ℝ) ≤ 2743 / 10000 * y * (197 / 100000) := by
    rw [div_eq_mul_one_div, ← h24]
    exact mul_le_mul (hhr.trans hyy) t24 (by positivity) (by positivity)
  have hTm0 : 0 ≤ h ^ 2 / ((k + 1 : ℕ) : ℝ) := by positivity
  set d := √(S - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ)) with hd
  have hge : S - 6 / 10000 * y ≤ S - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ) := by
    rw [hTsq]; linarith
  have hge2 : 9554 / 10000 ≤ S - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ) := by
    linarith
  have hd2 : d ^ 2 = S - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by linarith)
  have hd977 : 9774 / 10000 ≤ d := Real.le_sqrt_of_sq_le (by norm_num at hge2 ⊢; linarith)
  have hdp : 0 < d := by linarith
  have hd1 : d ≤ 1 := Real.sqrt_le_one.2 (by rw [hTsq]; linarith)
  obtain ⟨x, hx, hx0, hx1, hxl⟩ := exists_center (by omega) v hdp hd2
  -- entries of x
  have hxA : ∀ j, |x j| ≤ 1333 / 1000 * y := by
    intro j
    rw [hx, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have h1 : |v j - (∑ l, v l) / ((k + 1 : ℕ) : ℝ)| ≤ |v j| + |(∑ l, v l) / ((k + 1 : ℕ) : ℝ)| :=
      abs_sub _ _
    have h2 : |(∑ l, v l) / ((k + 1 : ℕ) : ℝ)| ≤ 13 / 10 * y * (197 / 100000) := by
      rw [abs_div, abs_of_pos hNpos, ← hh, div_eq_mul_one_div, ← h24]
      exact mul_le_mul hT t24 (by positivity) (by positivity)
    have h6 := hvr j
    have h7 : 1333 / 1000 * y * (9774 / 10000) ≤ 1333 / 1000 * y * d := by gcongr
    linarith
  -- the mean absolute value
  set F := avgPerm fun σ => |lin x (wt σ)| with hF
  have hF0 : 0 ≤ F := avgPerm_nonneg fun σ => abs_nonneg _
  have hdF : d * F = avgPerm fun σ => |lin v (wt σ)| := by
    rw [hF, mul_avgPerm]
    congr 1
    funext σ
    rw [hxl, abs_mul, abs_of_pos hdp]
  have hint : ∫ u, |lin v u| ∂(cube (k + 1)) ≤ 2 / 3 * M * (S / (1 - 26 / 10 * y * M)) := by
    rw [integral_abs_lin]
    have e : 2 * (13 / 10 * y) * M = 26 / 10 * y * M := by ring
    have hlt : 26 / 10 * y * M < 1 := by nlinarith
    refine (integral_abs_lin_le hk1 hb hvr (by rw [← hMdef, e]; exact hlt)).trans ?_
    rw [← hMdef, e, ← sum_div]
    simp only [sq_abs]
    exact le_of_eq rfl
  have hF1 : d * F ≤ 2 / 3 * M * (S / (1 - 26 / 10 * y * M)) + 578 / 1000 * θ ^ 12 := by
    rw [hdF]
    refine (avg_abs_le_sharp (by omega) v).trans (add_le_add hint ?_)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← hS]
    calc (S + (∑ j, v j) ^ 2) / (3 * (((k + 1 : ℕ) : ℝ) + 1))
        ≤ 1 / (3 * ((k + 1 : ℕ) : ℝ)) := by gcongr; linarith
      _ = 1 / 3 * θ ^ 24 := by rw [h24]; field_simp
      _ ≤ (578 / 1000) ^ 2 * θ ^ 24 := by gcongr; norm_num
      _ = _ := by ring
  have hG := factor_arith hθ0 hθ1 hy hM0 hM hS1 (by linarith) hdp (by rw [hd2]; exact hge)
    (by rw [hd2]; exact hge2) hF1
  -- the swap bound
  have hswap := by
    classical
    exact Swap.main_sharp (x := x) (A := 1333 / 1000 * y) (ℓ := h / d) (η := θ / 4) hk64 hx0 hx1
      hxA (by positivity) (by positivity) (fun y => if |y| < h / d then 1 else 0)
      (fun y hy => by simp [hy]) (fun y hy => by simp [hy])
  have e1 : PD v = avgPerm (fun σ => if |lin x (wt σ)| < h / d then 1 else 0) := by
    unfold PD
    congr 1
    funext σ
    have : |lin v (wt σ)| < |∑ j, v j| ↔ |lin x (wt σ)| < h / d := by
      rw [hxl, abs_mul, abs_of_pos hdp, lt_div_iff₀ hdp, mul_comm, ← hh]
    simp only [this]
  have e2 : (29 : ℝ) / 5 / ((k + 1 : ℕ) : ℝ) = 29 / 5 * θ ^ 24 := by rw [h24]; ring
  rw [← e1, e2, ← h24, ← hF] at hswap
  have hc : 2 * (1333 / 1000 * y) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 2666 / 1000 * θ ^ 31 := by
    have h1 : 2 * (1333 / 1000 * y) / (((k + 1 : ℕ) : ℝ) + 1)
        ≤ 2 * (1333 / 1000 * y) / ((k + 1 : ℕ) : ℝ) := by gcongr; linarith
    refine h1.trans (le_of_eq ?_)
    rw [div_eq_mul_one_div, ← h24, hy]; ring
  have hV : (11 / 50 * (1333 / 1000 * y) ^ 2 + 29 / 5 * θ ^ 24) / (4 * (θ / 4))
      ≤ 3910 / 10000 * θ ^ 13 + 58 / 10 * θ ^ 23 := by
    rw [div_le_iff₀ (by positivity), hy]
    have : 0 < θ ^ 14 := by positivity
    have e : 11 / 50 * (1333 / 1000 * θ ^ 7) ^ 2 = 11 / 50 * (1333 / 1000) ^ 2 * θ ^ 14 := by ring
    have e3 : (3910 / 10000 * θ ^ 13 + 58 / 10 * θ ^ 23) * (4 * (θ / 4))
        = 3910 / 10000 * θ ^ 14 + 58 / 10 * θ ^ 24 := by ring
    rw [e, e3]
    linarith
  have hlow := lower_bound v hv
  rw [← hh, ← hMdef] at hlow
  refine index_arith hθ0 hθ1 hy hM0 hM h0 hT (by positivity) hG hdp hd1 (by positivity) hc ?_ hlow
  refine hswap.trans (add_le_add (le_of_eq ?_) hV)
  field_simp

end SmallEntries

namespace Comparison

set_option maxHeartbeats 800000 in
/-- The comparison when all magnitudes are at most `1.3 θ ^ 7`. -/
theorem small_case_sharp (hn : 512 ≤ n + 1) {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 7712 / 10000)
    (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) (hr : ∀ i, b i ≤ 13 / 10 * θ ^ 7) :
    ∑ i, part b i ≤ θ + 31 / 10 * θ ^ 5 + 6 * θ ^ 7 := by
  classical
  have h1 := sum_part_le hb univ (X := 445 / 1000 * θ + 807 / 100 * θ ^ 7)
    (Y := 4846 / 10000 * θ ^ 13 + 72 / 10 * θ ^ 23 + 71 / 10 * θ ^ 31)
    (D := 1) (by positivity) (by positivity) hnorm.le (fun i _ => by
      refine part_le b i _ fun e he => ?_
      obtain ⟨hvne, hvabs, hsq⟩ := signed_facts hb hnorm i e
      set v : Fin (n + 1) → ℝ := fun j => others b i j * sg (e j) with hv
      have hbi := hb.1 i
      have hT : |∑ j, v j| < b i := he
      have hTsq : (∑ j, v j) ^ 2 ≤ b i ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT.le 2
      have hbi2 : b i ^ 2 ≤ (13 / 10 * θ ^ 7) ^ 2 := pow_le_pow_left₀ hbi.le (hr i) 2
      have h := SmallEntries.small_index_sharp hn v hθ0 hθ1 hθ hvne
        (fun j => by rw [hvabs]; exact hr _)
        (by rw [hsq]; linarith) (by rw [hsq]; linarith) (hT.le.trans (hr i))
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_right hT.le
        (by positivity : 0 ≤ 445 / 1000 * θ + 807 / 100 * θ ^ 7)
      linarith)
  rw [Real.sqrt_one, mul_one] at h1
  have hM : (512 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn
  clear hn
  have hW := sqrt_mul_le' hM hθ0 hθ
  have eN : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 := by push_cast; ring
  rw [eN] at h1
  have h2 : (4846 / 10000 * θ ^ 13 + 72 / 10 * θ ^ 23 + 71 / 10 * θ ^ 31) * √((n : ℝ) + 1 + 1)
      ≤ 1001 / 1000 * (4846 / 10000 * θ + 72 / 10 * θ ^ 11 + 71 / 10 * θ ^ 19) := by
    calc _ = (√((n : ℝ) + 1 + 1) * θ ^ 12)
          * (4846 / 10000 * θ + 72 / 10 * θ ^ 11 + 71 / 10 * θ ^ 19) := by ring
      _ ≤ _ := by gcongr
  have t11 := pow_le_mul' hθ0 hθ1 7 4
  have t19 := pow_le_mul' hθ0 hθ1 7 12
  have t7 := pow_le_mul' hθ0 hθ1 5 2
  have t71 := pow_le_mul' hθ0 hθ1 1 6
  norm_num at t11 t19 t7 t71
  have : 0 < θ ^ 7 := by positivity
  linarith

end Comparison

end Shepp
