import Shepp.Ceiling.Basic
import Shepp.Ceiling.Density
import Shepp.Ceiling.DensityBound

/-! # Coupling random ranks with uniform variables -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace Coupling

open ProbabilityTheory

variable {n : ℕ}

/-! ### One uniform variable -/

lemma ae_unif : ∀ᵐ x ∂unif, |x| ≤ 1 := by
  refine Measure.ae_smul_measure ?_ _
  exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => abs_le.2 hx

lemma ae_cube (m : ℕ) : ∀ᵐ u ∂cube m, ∀ l, |u l| ≤ 1 :=
  ae_all_iff.2 fun l =>
    (measurePreserving_eval (fun _ : Fin m => unif) l).quasiMeasurePreserving.ae ae_unif

/-- Measurable functions bounded on the cube are integrable. -/
lemma integrable_of_bdd {f : (Fin m → ℝ) → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ u : Fin m → ℝ, (∀ j, |u j| ≤ 1) → |f u| ≤ C) : Integrable f (cube m) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_cube m).mono fun u hu => by rw [Real.norm_eq_abs]; exact h u hu)

lemma memLp_unif {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |x| ≤ 1 → |f x| ≤ C) :
    MemLp f 2 unif :=
  MemLp.of_bound hf.aestronglyMeasurable C
    (ae_unif.mono fun x hx => by rw [Real.norm_eq_abs]; exact h x hx)

lemma integral_id_unif : ∫ t, t ∂unif = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => t) unif
  rw [integral_neg] at h
  linarith

/-- Twice the indicator of `t < x`, minus one. -/
noncomputable def sf (x t : ℝ) : ℝ := 2 * (if t < x then 1 else 0) - 1

lemma measurable_sf (x : ℝ) : Measurable (sf x) :=
  ((Measurable.ite measurableSet_Iio measurable_const measurable_const).const_mul 2).sub_const 1

lemma sf_sq (x t : ℝ) : sf x t ^ 2 = 1 := by
  unfold sf; split_ifs <;> norm_num

lemma abs_sf (x t : ℝ) : |sf x t| ≤ 1 := by
  unfold sf; split_ifs <;> norm_num

lemma unif_Iio {x : ℝ} (hx : |x| ≤ 1) : unif.real (Set.Iio x) = (1 + x) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have : Set.Iio x ∩ Set.Icc (-1) 1 = Set.Ico (-1) x := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, by linarith [h.2]⟩
  rw [measureReal_def, unif, smul_apply, Measure.restrict_apply measurableSet_Iio, this,
    Real.volume_Ico, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  norm_num
  ring

lemma integrable_sf (x : ℝ) : Integrable (sf x) unif :=
  (memLp_unif (measurable_sf x) 1 fun t _ => abs_sf x t).integrable one_le_two

lemma integral_sf {x : ℝ} (hx : |x| ≤ 1) : ∫ t, sf x t ∂unif = x := by
  have e : sf x = fun t => 2 * (Set.Iio x).indicator (fun _ => (1 : ℝ)) t - 1 := by
    funext t; simp [sf, Set.indicator_apply]
  have hi : Integrable ((Set.Iio x).indicator (fun _ => (1 : ℝ))) unif :=
    (integrable_const 1).indicator measurableSet_Iio
  rw [e, integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_const _ measurableSet_Iio, unif_Iio hx]
  simp
  ring

/-! ### Second moments of sums of independent centred variables -/

/-- Second moment of a constant plus a sum of centred functions of the coordinates. -/
lemma integral_sq_sum (X : Fin n → ℝ → ℝ) (h : ∀ i, MemLp (X i) 2 unif)
    (h0 : ∀ i, ∫ t, X i t ∂unif = 0) (c : ℝ) :
    ∫ v, (c + ∑ i, X i (v i)) ^ 2 ∂cube n = c ^ 2 + ∑ i, ∫ t, X i t ^ 2 ∂unif := by
  have hm : ∀ i, MemLp (fun v : Fin n → ℝ => X i (v i)) 2 (cube n) := fun i =>
    (h i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => unif) i)
  have hZ : MemLp (∑ i, fun v : Fin n → ℝ => X i (v i)) 2 (cube n) :=
    memLp_finsetSum' _ fun i _ => hm i
  have hV := variance_sum_pi (μ := fun _ : Fin n => unif) h
  have hE : ∫ v, (∑ i, fun v : Fin n → ℝ => X i (v i)) v ∂cube n = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hm i).integrable one_le_two]
    refine sum_eq_zero fun i _ => ?_
    rw [← h0 i]
    exact integral_comp_eval (μ := fun _ : Fin n => unif) (i := i) (h i).aestronglyMeasurable
  have hVi : ∀ i, Var[X i; unif] = ∫ t, X i t ^ 2 ∂unif := by
    intro i
    rw [variance_eq_sub (h i), h0 i]; simp
  rw [variance_eq_sub hZ, hE] at hV
  simp only [hVi] at hV
  have hZi := hZ.integrable one_le_two
  have hZs := hZ.integrable_sq
  have hI : Integrable (fun v => c ^ 2 + 2 * c * (∑ i, fun v : Fin n → ℝ => X i (v i)) v) (cube n) :=
    (integrable_const _).add (hZi.const_mul _)
  calc ∫ v, (c + ∑ i, X i (v i)) ^ 2 ∂cube n
      = ∫ v, (c ^ 2 + 2 * c * (∑ i, fun v : Fin n → ℝ => X i (v i)) v)
          + ((∑ i, fun v : Fin n → ℝ => X i (v i)) v) ^ 2 ∂cube n := by
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [Finset.sum_apply]; ring
    _ = c ^ 2 + ∑ i, ∫ t, X i t ^ 2 ∂unif := by
        rw [integral_add hI hZs,
          integral_add (integrable_const _) (hZi.const_mul _), integral_const_mul, hE, ← hV]
        simp

lemma measurable_lin (v : Fin m → ℝ) : Measurable (lin v) := by
  unfold lin
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _

lemma abs_lin_le (v : Fin m → ℝ) {u : Fin m → ℝ} (hu : ∀ j, |u j| ≤ 1) :
    |lin v u| ≤ ∑ j, |v j| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu j)

lemma integral_lin_sq_le (v : Fin m → ℝ) : ∫ u, lin v u ^ 2 ∂cube m ≤ ∑ j, v j ^ 2 := by
  have h := integral_sq_sum (fun j t => v j * t)
    (fun j => memLp_unif (measurable_id.const_mul _) |v j| fun x hx => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx)
    (fun j => by rw [integral_const_mul, integral_id_unif, mul_zero]) 0
  simp only [zero_add] at h
  have h2 : ∫ t, t ^ 2 ∂unif ≤ 1 := by
    have hi : Integrable (fun t : ℝ => t ^ 2) unif :=
      (memLp_unif measurable_id 1 fun x hx => hx).integrable_sq
    refine (integral_mono_ae hi (integrable_const (1 : ℝ)) (ae_unif.mono fun x hx => ?_)).trans
      (by simp)
    exact (sq_le_one_iff_abs_le_one x).2 hx
  unfold lin
  rw [h]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_pow]
  refine sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) h2

/-! ### Ranks -/

/-- The number of coordinates below the `j`-th. -/
noncomputable def rk (u : Fin m → ℝ) (j : Fin m) : ℝ := ∑ l, if u l < u j then 1 else 0

/-- The distance of a coordinate from its centred rank. -/
noncomputable def dv (u : Fin m → ℝ) (j : Fin m) : ℝ := u j - (2 * rk u j + 1 - m) / (m + 1)

lemma measurable_dv (j : Fin m) : Measurable fun u : Fin m → ℝ => dv u j := by
  have : Measurable fun u : Fin m → ℝ => rk u j :=
    Finset.measurable_sum _ fun l _ => Measurable.ite
      (measurableSet_lt (measurable_pi_apply l) (measurable_pi_apply j))
      measurable_const measurable_const
  exact (measurable_pi_apply j).sub ((((this.const_mul 2).add_const 1).sub_const _).div_const _)

lemma abs_dv_le {u : Fin m → ℝ} (hu : ∀ j, |u j| ≤ 1) (j : Fin m) : |dv u j| ≤ 2 := by
  have h0 : 0 ≤ rk u j := sum_nonneg fun l _ => by split_ifs <;> norm_num
  have h1 : rk u j ≤ m := by
    calc rk u j ≤ ∑ _l : Fin m, (1 : ℝ) := sum_le_sum fun l _ => by split_ifs <;> norm_num
      _ = m := by simp
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h2 : |(2 * rk u j + 1 - m) / (m + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hm, div_le_one hm, abs_le]
    constructor <;> linarith
  calc |dv u j| ≤ |u j| + |(2 * rk u j + 1 - m) / (m + 1)| := abs_sub _ _
    _ ≤ 2 := by linarith [hu j]

lemma integrable_dv_mul (i j : Fin m) : Integrable (fun u => dv u i * dv u j) (cube m) :=
  integrable_of_bdd ((measurable_dv i).mul (measurable_dv j)) 4 fun u hu => by
    rw [abs_mul]
    nlinarith [abs_dv_le hu i, abs_dv_le hu j, abs_nonneg (dv u i), abs_nonneg (dv u j)]

lemma dv_eq (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    dv u j = (2 * u j + ∑ l, (u j - sf (u j) (u (j.succAbove l)))) / (n + 2) := by
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold dv rk sf
  rw [Fin.sum_univ_succAbove _ j, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  simp only [lt_irrefl, ite_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  field_simp
  ring

lemma integral_inner {x : ℝ} (hx : |x| ≤ 1) :
    ∫ w, ((2 * x + ∑ l, (x - sf x (w l))) / ((n : ℝ) + 2)) ^ 2 ∂cube n ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
  have hs : Integrable (fun t => 2 * x * sf x t) unif := (integrable_sf x).const_mul _
  have h := integral_sq_sum (n := n) (fun _ t => x - sf x t)
    (fun _ => memLp_unif (measurable_const.sub (measurable_sf x)) 2 fun t _ =>
      (abs_sub _ _).trans (by linarith [abs_sf x t]))
    (fun _ => by
      rw [integral_sub (integrable_const _) (integrable_sf x), integral_sf hx]; simp) (2 * x)
  have h2 : ∫ t, (x - sf x t) ^ 2 ∂unif = 1 - x ^ 2 := by
    calc ∫ t, (x - sf x t) ^ 2 ∂unif = ∫ t, (x ^ 2 + 1) - 2 * x * sf x t ∂unif := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          show (x - sf x t) ^ 2 = (x ^ 2 + 1) - 2 * x * sf x t
          linear_combination sf_sq x t
      _ = 1 - x ^ 2 := by
          rw [integral_sub (integrable_const _) hs, integral_const_mul, integral_sf hx]
          simp; ring
  simp only [div_pow]
  rw [integral_div, h]
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hn (sq_nonneg x), mul_nonneg hn (sub_nonneg.2 hx2),
    mul_nonneg (mul_nonneg hn hn) (sq_nonneg x)]

lemma integral_dv_sq (j : Fin (n + 1)) :
    ∫ u, dv u j * dv u j ∂cube (n + 1) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have he : MeasurePreserving e (cube (n + 1)) (unif.prod (cube n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unif) j
  set G : ℝ × (Fin n → ℝ) → ℝ :=
    fun p => ((2 * p.1 + ∑ l, (p.1 - sf p.1 (p.2 l))) / (n + 2)) ^ 2
  have hG : ∀ u, G (e u) = dv u j * dv u j := fun u => by
    rw [dv_eq u j, ← pow_two]; rfl
  have hint : Integrable G (unif.prod (cube n)) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding]
    exact (integrable_dv_mul j j).congr (ae_of_all _ fun u => (hG u).symm)
  calc ∫ u, dv u j * dv u j ∂cube (n + 1) = ∫ u, G (e u) ∂cube (n + 1) := by simp only [hG]
    _ = ∫ p, G p ∂(unif.prod (cube n)) := he.integral_comp e.measurableEmbedding G
    _ = ∫ x, ∫ w, G (x, w) ∂cube n ∂unif := integral_prod _ hint
    _ ≤ ∫ _x, 1 / ((n + 1 : ℕ) : ℝ) ∂unif := by
        refine integral_mono_ae hint.integral_prod_left (integrable_const _)
          (ae_unif.mono fun x hx => ?_)
        push_cast
        exact integral_inner hx
    _ = _ := by simp

lemma dv_comp (u : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    dv (u ∘ σ) j = dv u (σ j) := by
  have : rk (u ∘ σ) j = rk u (σ j) :=
    Equiv.sum_comp σ fun l => if u l < u (σ j) then (1 : ℝ) else 0
  unfold dv
  rw [this]; rfl

lemma integral_perm (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    ∫ u, dv u i * dv u j ∂cube (n + 1) = ∫ u, dv u (σ i) * dv u (σ j) ∂cube (n + 1) := by
  have h := measurePreserving_comp_perm unif σ
  have hm : AEStronglyMeasurable (fun u : Fin (n + 1) → ℝ => dv u i * dv u j)
      ((cube (n + 1)).map fun u : Fin (n + 1) → ℝ => u ∘ σ) :=
    ((measurable_dv i).mul (measurable_dv j)).aestronglyMeasurable
  have h2 := integral_map h.measurable.aemeasurable hm
  rw [h.map_eq] at h2
  rw [h2]
  simp only [dv_comp]

lemma exists_perm {i j k l : Fin m} (h : i ≠ j) (h' : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin m), σ i = k ∧ σ j = l := by
  have hne : k ≠ Equiv.swap i k j := by
    intro hk
    apply h
    apply (Equiv.swap i k).injective
    rw [Equiv.swap_apply_left]; exact hk
  refine ⟨Equiv.swap (Equiv.swap i k j) l * Equiv.swap i k, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne h']
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- All mixed moments agree, and are bounded by the second moments. -/
lemma exists_cross (n : ℕ) : ∃ γ : ℝ, |γ| ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧
    ∀ i j : Fin (n + 1), i ≠ j → ∫ u, dv u i * dv u j ∂cube (n + 1) = γ := by
  by_cases h : ∃ i j : Fin (n + 1), i ≠ j
  · obtain ⟨i, j, hij⟩ := h
    refine ⟨∫ u, dv u i * dv u j ∂cube (n + 1), ?_, fun k l hkl => ?_⟩
    · have hi := integral_dv_sq i
      have hj := integral_dv_sq j
      have I1 := (integrable_dv_mul i i).add (integrable_dv_mul j j)
      have hs : ∫ u, (dv u i * dv u i + dv u j * dv u j) ∂cube (n + 1)
          = ∫ u, dv u i * dv u i ∂cube (n + 1) + ∫ u, dv u j * dv u j ∂cube (n + 1) :=
        integral_add (integrable_dv_mul i i) (integrable_dv_mul j j)
      have h1 : ∫ u, 2 * (dv u i * dv u j) ∂cube (n + 1)
          ≤ ∫ u, (dv u i * dv u i + dv u j * dv u j) ∂cube (n + 1) :=
        integral_mono ((integrable_dv_mul i j).const_mul 2) I1 fun u => by
          show 2 * (dv u i * dv u j) ≤ dv u i * dv u i + dv u j * dv u j
          nlinarith [sq_nonneg (dv u i - dv u j)]
      have h2 : ∫ u, (-2) * (dv u i * dv u j) ∂cube (n + 1)
          ≤ ∫ u, (dv u i * dv u i + dv u j * dv u j) ∂cube (n + 1) :=
        integral_mono ((integrable_dv_mul i j).const_mul (-2)) I1 fun u => by
          show (-2) * (dv u i * dv u j) ≤ dv u i * dv u i + dv u j * dv u j
          nlinarith [sq_nonneg (dv u i + dv u j)]
      rw [integral_const_mul, hs] at h1 h2
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨σ, rfl, rfl⟩ := exists_perm hij hkl
      exact (integral_perm σ i j).symm
  · exact ⟨0, by rw [abs_zero]; positivity, fun i j hij => absurd ⟨i, j, hij⟩ h⟩

lemma integral_sum_dv_sq (v : Fin (n + 1) → ℝ) :
    ∫ u, (∑ j, v j * dv u j) ^ 2 ∂cube (n + 1)
      ≤ 2 * (∑ j, v j ^ 2 + (∑ j, v j) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨γ, hγ, hc⟩ := exists_cross n
  set a : ℝ := 1 / ((n + 1 : ℕ) : ℝ) with ha
  have e1 : ∫ u, (∑ j, v j * dv u j) ^ 2 ∂cube (n + 1)
      = ∑ i, ∑ j, v i * v j * ∫ u, dv u i * dv u j ∂cube (n + 1) := by
    have : ∀ u, (∑ j, v j * dv u j) ^ 2 = ∑ i, ∑ j, v i * v j * (dv u i * dv u j) := fun u => by
      rw [pow_two, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_dv_mul i j).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_dv_mul i j).const_mul _]
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  have e2 : ∀ i j, v i * v j * ∫ u, dv u i * dv u j ∂cube (n + 1)
      ≤ γ * (v i * v j) + if i = j then 2 * a * v i ^ 2 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl]
      have := integral_dv_sq i
      nlinarith [sq_nonneg (v i), (abs_le.1 hγ).1, mul_le_mul_of_nonneg_left this (sq_nonneg (v i)),
        mul_le_mul_of_nonneg_left (abs_le.1 hγ).1 (sq_nonneg (v i))]
    · rw [ite_eq_right h, hc i j h]; linarith
  rw [e1]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => e2 i j).trans ?_
  have e3 : ∑ i, ∑ j, (γ * (v i * v j) + if i = j then 2 * a * v i ^ 2 else 0)
      = γ * (∑ j, v j) ^ 2 + 2 * a * ∑ j, v j ^ 2 := by
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
    rw [pow_two, sum_mul_sum]
    simp only [← mul_sum]
  rw [e3]
  have e4 : 2 * (∑ j, v j ^ 2 + (∑ j, v j) ^ 2) / ((n + 1 : ℕ) : ℝ)
      = 2 * a * ∑ j, v j ^ 2 + 2 * a * (∑ j, v j) ^ 2 := by rw [ha]; ring
  rw [e4]
  have ha0 : 0 ≤ a := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (abs_le.1 hγ).2 (sq_nonneg (∑ j, v j)),
    mul_nonneg ha0 (sq_nonneg (∑ j, v j))]

/-! ### The ranks as a permutation -/

lemma sort_inv_eq_rk {u : Fin m → ℝ} (hu : Function.Injective u) (j : Fin m) :
    (((Tuple.sort u)⁻¹ j : ℕ) : ℝ) = rk u j := by
  set τ := Tuple.sort u with hτ
  have hs : StrictMono (u ∘ τ) :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu.comp τ.injective)
  have h : (univ.filter fun l => u l < u j) = (Iio (τ⁻¹ j)).map τ.toEmbedding := by
    ext l
    rw [mem_map_equiv, mem_filter, mem_Iio]
    have := hs.lt_iff_lt (a := τ⁻¹ l) (b := τ⁻¹ j)
    have e : ∀ k, τ (τ⁻¹ k) = k := fun k => τ.apply_symm_apply k
    simp only [Function.comp, e] at this
    exact (and_iff_right (mem_univ l)).trans this
  unfold rk
  rw [sum_boole, h, card_map, Fin.card_Iio]

lemma sort_comp {u : Fin m → ℝ} (hu : Function.Injective u) (π : Equiv.Perm (Fin m)) :
    Tuple.sort (u ∘ π) = π⁻¹ * Tuple.sort u := by
  symm
  rw [Tuple.eq_sort_iff]
  have e : (u ∘ π) ∘ (π⁻¹ * Tuple.sort u : Equiv.Perm (Fin m)) = u ∘ Tuple.sort u := by
    funext l; simp
  refine ⟨by rw [e]; exact Tuple.monotone_sort u, fun i j hij h => ?_⟩
  exact le_of_eq (congrArg _ ((hu.comp π.injective).comp (Equiv.injective _) h))

lemma measurableSet_sort (σ : Equiv.Perm (Fin m)) :
    MeasurableSet {u : Fin m → ℝ | σ = Tuple.sort u} := by
  have : {u : Fin m → ℝ | σ = Tuple.sort u}
      = (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {u : Fin m → ℝ | u (σ i) ≤ u (σ j)})
        ∩ ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), ({u : Fin m → ℝ | u (σ i) = u (σ j)}ᶜ ∪ {_u | σ i ≤ σ j}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Tuple.eq_sort_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff]
    refine and_congr Iff.rfl ⟨fun h i j hij => ?_, fun h i j hij he => ?_⟩
    · exact or_iff_not_imp_left.2 fun h1 => h hij (not_not.1 h1)
    · exact (h i j hij).resolve_left (not_not.2 he)
  rw [this]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl.union
        (MeasurableSet.const (σ i ≤ σ j))

lemma ae_injective (n : ℕ) : ∀ᵐ u ∂cube (n + 1), Function.Injective u := by
  have h : ∀ i j : Fin (n + 1), i ≠ j → ∀ᵐ u ∂cube (n + 1), u i ≠ u j := by
    intro i j hij
    have h0 : cube (n + 1) {u | u i = u j} ≤ 0 := by
      refine ge_of_tendsto' (x := Filter.atTop) (f := fun k : ℕ =>
        ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1)))) ?_ fun k => ?_
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        have h2 := ENNReal.tendsto_ofReal this
        simpa using h2
      · refine le_trans (measure_mono fun u hu => ?_) (prob_close hij (by positivity))
        have hu' : u i = u j := hu
        show |(|u i| - |u j|)| < 1 / ((k : ℝ) + 1)
        rw [hu', sub_self, abs_zero]; positivity
    rw [ae_iff]
    simpa using h0
  have h2 : ∀ᵐ u ∂cube (n + 1), ∀ i j : Fin (n + 1), i ≠ j → u i ≠ u j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun u hne => absurd hij hne
    · exact (h i j hij).mono fun u hu _ => hu
  exact h2.mono fun u hu i j he => by_contra fun hne => hu i j hne he

lemma preimage_eq (σ : Equiv.Perm (Fin m)) :
    (fun u : Fin m → ℝ => (Tuple.sort u)⁻¹) ⁻¹' {σ} = {u | σ⁻¹ = Tuple.sort u} := by
  ext u
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  rw [inv_eq_iff_eq_inv, eq_comm]

lemma prob_rank (σ : Equiv.Perm (Fin (n + 1))) :
    (cube (n + 1)).real ((fun u : Fin (n + 1) → ℝ => (Tuple.sort u)⁻¹) ⁻¹' {σ})
      = 1 / (n + 1).factorial := by
  have hmeas : ∀ σ : Equiv.Perm (Fin (n + 1)), MeasurableSet
      ((fun u : Fin (n + 1) → ℝ => (Tuple.sort u)⁻¹) ⁻¹' {σ}) := fun σ => by
    rw [preimage_eq]; exact measurableSet_sort _
  have hsame : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (cube (n + 1)).real ((fun u : Fin (n + 1) → ℝ => (Tuple.sort u)⁻¹) ⁻¹' {σ})
      = (cube (n + 1)).real ((fun u : Fin (n + 1) → ℝ => (Tuple.sort u)⁻¹) ⁻¹' {1}) := by
    intro σ
    rw [← (measurePreserving_comp_perm unif σ).measureReal_preimage (hmeas σ).nullMeasurableSet]
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ((ae_injective n).mono fun u hu => ?_))
    show (Tuple.sort (u ∘ σ))⁻¹ = σ ↔ (Tuple.sort u)⁻¹ = 1
    rw [sort_comp hu, mul_inv_rev, inv_inv, mul_eq_right]
  have hsum := sum_measureReal_preimage_singleton (μ := cube (n + 1)) univ fun σ _ => hmeas σ
  simp only [coe_univ, Set.preimage_univ, probReal_univ] at hsum
  rw [sum_congr rfl fun σ _ => hsame σ, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hsame σ, eq_div_iff (by positivity), mul_comm]
  exact hsum

/-! ### Transfer from permutations to the cube -/

section transfer

variable {ρ : (Fin m → ℝ) → Equiv.Perm (Fin m)} (h1 : ∀ σ, MeasurableSet (ρ ⁻¹' {σ}))
  (h2 : ∀ σ, (cube m).real (ρ ⁻¹' {σ}) = 1 / m.factorial)

include h1 in
lemma measurable_comp_rank {β : Type*} [MeasurableSpace β] (F : Equiv.Perm (Fin m) → β) :
    Measurable fun u => F (ρ u) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
  have h : Measurable ρ := measurable_to_countable' h1
  exact (measurable_from_top (f := F)).comp h

include h1 h2 in
lemma integral_comp_rank (F : Equiv.Perm (Fin m) → ℝ) :
    ∫ u, F (ρ u) ∂cube m = avgPerm F := by
  classical
  have e : ∀ u, F (ρ u) = ∑ σ, (ρ ⁻¹' {σ}).indicator (fun _ => F σ) u := fun u => by
    simp [Set.indicator_apply]
  simp only [e]
  rw [integral_finsetSum _ fun σ _ => (integrable_const _).indicator (h1 σ)]
  unfold avgPerm
  rw [sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_indicator_const _ (h1 σ), h2, smul_eq_mul]
  ring

include h1 h2 in
lemma prob_comp_rank (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P] :
    avgPerm (fun σ => if P σ then 1 else 0) = (cube m).real {u | P (ρ u)} := by
  have hP : MeasurableSet {u | P (ρ u)} :=
    measurableSet_setOfPred.2 (measurable_comp_rank h1 P)
  rw [← integral_comp_rank h1 h2, ← integral_indicator_one hP]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [Set.indicator_apply]

end transfer

lemma abs_wt_le (σ : Equiv.Perm (Fin m)) (j : Fin m) : |wt σ j| ≤ 1 := by
  have h1 : ((σ j : ℕ) : ℝ) ≤ m := by exact_mod_cast (σ j).2.le
  have h0 : (0 : ℝ) ≤ ((σ j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) < m + 1 := by positivity
  unfold wt
  rw [abs_div, abs_of_pos hm, div_le_one hm, abs_le]
  constructor <;> linarith

/-! ### Intervals -/

/-- The signs of the coefficients do not matter. -/
lemma prob_abs (v : Fin m → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (cube m).real {u | lin v u ∈ A} = (cube m).real {u | lin (fun j => |v j|) u ∈ A} := by
  have h := measurePreserving_pi (fun _ : Fin m => unif) (fun _ : Fin m => unif)
    (f := fun l => if v l < 0 then (Neg.neg : ℝ → ℝ) else id)
    (fun l => by
      split_ifs
      · exact Measure.measurePreserving_neg unif
      · exact MeasurePreserving.id unif)
  rw [← h.measureReal_preimage (s := {u | lin (fun j => |v j|) u ∈ A})
    ((measurable_lin (fun j => |v j|)) hA).nullMeasurableSet]
  congr 1
  ext u
  have : lin v u
      = lin (fun j => |v j|) fun i => (if v i < 0 then (Neg.neg : ℝ → ℝ) else id) (u i) := by
    unfold lin
    refine sum_congr rfl fun j _ => ?_
    show v j * u j = |v j| * (if v j < 0 then (Neg.neg : ℝ → ℝ) else id) (u j)
    split_ifs with hj
    · rw [abs_of_neg hj]; ring
    · rw [abs_of_nonneg (not_lt.1 hj)]; rfl
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, this]

lemma prob_Icc_le (hm : 1 ≤ m) (v : Fin m → ℝ) (hv : ∀ j, v j ≠ 0) {a c : ℝ} (hac : a ≤ c) :
    (cube m).real {u | lin v u ∈ Set.Icc a c} ≤ (c - a) / √(∑ j, v j ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hb : ∀ j, 0 < |v j| := fun j => abs_pos.2 (hv j)
  have hS : 0 < ∑ j, v j ^ 2 :=
    sum_pos (fun j _ => by have := hv j; positivity) univ_nonempty
  have hd := Real.sqrt_pos.2 hS
  rw [prob_abs v measurableSet_Icc, prob_eq_integral_dens hb measurableSet_Icc]
  have hle : ∀ x, dens (fun j => |v j|) x ≤ 1 / √(∑ j, v j ^ 2) := fun x => by
    have := dens_le hb x
    simp only [sq_abs] at this
    rwa [le_div_iff₀ hd]
  refine (setIntegral_mono_on (integrable_dens hb).integrableOn
    (integrable_const (1 / √(∑ j, v j ^ 2))) measurableSet_Icc fun x _ => hle x).trans ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le hac, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Chebyshev's inequality with squares. -/
lemma prob_sq_le {W : (Fin m → ℝ) → ℝ} (hW : Integrable (fun u => W u ^ 2) (cube m)) {t : ℝ}
    (ht : 0 < t) : (cube m).real {u | t ≤ |W u|} ≤ (∫ u, W u ^ 2 ∂cube m) / t ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u => sq_nonneg (W u)) hW (t ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext u
  show t ≤ |W u| ↔ t ^ 2 ≤ W u ^ 2
  rw [sq_le_sq, abs_of_pos ht]

lemma integral_abs_le_sqrt {W : (Fin m → ℝ) → ℝ} (h1 : Integrable (fun u => |W u|) (cube m))
    (h2 : Integrable (fun u => W u ^ 2) (cube m)) :
    ∫ u, |W u| ∂cube m ≤ √(∫ u, W u ^ 2 ∂cube m) := by
  refine Real.le_sqrt_of_sq_le ?_
  set c := ∫ u, |W u| ∂cube m with hc
  have h0 : 0 ≤ ∫ u, (|W u| - c) ^ 2 ∂cube m := integral_nonneg fun u => sq_nonneg _
  have e : ∫ u, (|W u| - c) ^ 2 ∂cube m = ∫ u, (W u ^ 2 + c ^ 2) - 2 * c * |W u| ∂cube m := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show (|W u| - c) ^ 2 = (W u ^ 2 + c ^ 2) - 2 * c * |W u|
    rw [← sq_abs (W u)]; ring
  have hI : Integrable (fun u => W u ^ 2 + c ^ 2) (cube m) := h2.add (integrable_const _)
  rw [e, integral_sub hI (h1.const_mul _),
    integral_add h2 (integrable_const _), integral_const_mul, ← hc] at h0
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  nlinarith

end Coupling

open Coupling

/-- The ranks of independent uniform variables are a uniform permutation, and are close to them. -/
theorem exists_ranks (hm : 1 ≤ m) : ∃ ρ : (Fin m → ℝ) → Equiv.Perm (Fin m),
    (∀ σ, MeasurableSet (ρ ⁻¹' {σ})) ∧ (∀ σ, (cube m).real (ρ ⁻¹' {σ}) = 1 / m.factorial) ∧
    ∀ v : Fin m → ℝ, ∫ u, (lin v u - lin v (wt (ρ u))) ^ 2 ∂(cube m)
      ≤ 2 * (∑ j, v j ^ 2 + (∑ j, v j) ^ 2) / m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨fun u => (Tuple.sort u)⁻¹, fun σ => ?_, prob_rank, fun v => ?_⟩
  · rw [preimage_eq]; exact measurableSet_sort _
  · refine le_trans (le_of_eq ?_) (integral_sum_dv_sq v)
    refine integral_congr_ae ((ae_injective n).mono fun u hu => ?_)
    show (lin v u - lin v (wt (Tuple.sort u)⁻¹)) ^ 2 = (∑ j, v j * dv u j) ^ 2
    congr 1
    unfold lin
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold wt dv
    rw [sort_inv_eq_rk hu j]
    ring

namespace Coupling

lemma integrable_diff_sq {ρ : (Fin m → ℝ) → Equiv.Perm (Fin m)}
    (h1 : ∀ σ, MeasurableSet (ρ ⁻¹' {σ})) (v : Fin m → ℝ) :
    Integrable (fun u => (lin v u - lin v (wt (ρ u))) ^ 2) (cube m) :=
  integrable_of_bdd (((measurable_lin v).sub
    (measurable_comp_rank h1 fun σ => lin v (wt σ))).pow_const 2) ((2 * ∑ j, |v j|) ^ 2)
    fun u hu => by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      linarith [abs_lin_le v hu, abs_lin_le v (abs_wt_le (ρ u))]

end Coupling

open Classical in
/-- Comparison on any interval. -/
theorem interval_le (hm : 1 ≤ m) (v : Fin m → ℝ) (hv : ∀ j, v j ≠ 0) (α β : ℝ) :
    avgPerm (fun σ => if α ≤ lin v (wt σ) ∧ lin v (wt σ) ≤ β then 1 else 0)
      ≤ (cube m).real {u | α ≤ lin v u ∧ lin v u ≤ β}
        + 4 * ((1 + (∑ j, v j) ^ 2 / ∑ j, v j ^ 2) / m) ^ (1 / 3 : ℝ) := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_ranks hm
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hS : 0 < ∑ j, v j ^ 2 := sum_pos (fun j _ => by have := hv j; positivity) hne
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set S := ∑ j, v j ^ 2
  set T := ∑ j, v j
  set κ : ℝ := (1 + T ^ 2 / S) / m with hκ
  have hκ0 : 0 < κ := by positivity
  set q : ℝ := κ ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hκ0 _
  have hq3 : q ^ 3 = κ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  set d := √S with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hS
  have hd2 : d ^ 2 = S := Real.sq_sqrt hS.le
  have ht : 0 < d * q := mul_pos hd0 hq0
  rw [prob_comp_rank h1 h2 fun σ => α ≤ lin v (wt σ) ∧ lin v (wt σ) ≤ β]
  have hsub : {u | α ≤ lin v (wt (ρ u)) ∧ lin v (wt (ρ u)) ≤ β}
      ⊆ ({u | α ≤ lin v u ∧ lin v u ≤ β} ∪ {u | d * q ≤ |lin v u - lin v (wt (ρ u))|})
        ∪ ({u | lin v u ∈ Set.Icc (α - d * q) α} ∪ {u | lin v u ∈ Set.Icc β (β + d * q)}) := by
    rintro u ⟨ha, hb⟩
    by_cases h : d * q ≤ |lin v u - lin v (wt (ρ u))|
    · exact Or.inl (Or.inr h)
    obtain ⟨h4, h5⟩ := abs_lt.1 (not_le.1 h)
    by_cases h6 : lin v u < α
    · exact Or.inr (Or.inl ⟨by linarith, h6.le⟩)
    by_cases h7 : β < lin v u
    · exact Or.inr (Or.inr ⟨h7.le, by linarith⟩)
    · exact Or.inl (Or.inl ⟨not_lt.1 h6, not_lt.1 h7⟩)
  have c1 : (cube m).real {u | d * q ≤ |lin v u - lin v (wt (ρ u))|} ≤ 2 * q := by
    refine (prob_sq_le (integrable_diff_sq h1 v) ht).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine (h3 v).trans (le_of_eq ?_)
    calc 2 * (S + T ^ 2) / m = 2 * S * κ := by rw [hκ]; field_simp
      _ = 2 * q * (d * q) ^ 2 := by rw [← hq3, ← hd2]; ring
  have c2 : (cube m).real {u | lin v u ∈ Set.Icc (α - d * q) α} ≤ q := by
    refine (prob_Icc_le hm v hv (by linarith)).trans (le_of_eq ?_)
    rw [div_eq_iff hd0.ne']; ring
  have c3 : (cube m).real {u | lin v u ∈ Set.Icc β (β + d * q)} ≤ q := by
    refine (prob_Icc_le hm v hv (by linarith)).trans (le_of_eq ?_)
    rw [div_eq_iff hd0.ne']; ring
  have c4 := (measureReal_mono (μ := cube m) hsub).trans (measureReal_union_le _ _)
  have c5 := measureReal_union_le (μ := cube m) {u | α ≤ lin v u ∧ lin v u ≤ β}
    {u | d * q ≤ |lin v u - lin v (wt (ρ u))|}
  have c6 := measureReal_union_le (μ := cube m) {u | lin v u ∈ Set.Icc (α - d * q) α}
    {u | lin v u ∈ Set.Icc β (β + d * q)}
  linarith

theorem avg_abs_le (hm : 1 ≤ m) (v : Fin m → ℝ) :
    avgPerm (fun σ => |lin v (wt σ)|)
      ≤ ∫ u, |lin v u| ∂(cube m) + √(2 * (∑ j, v j ^ 2 + (∑ j, v j) ^ 2) / m) := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_ranks hm
  have mY := measurable_comp_rank h1 fun σ => lin v (wt σ)
  have iX : Integrable (fun u => |lin v u|) (cube m) :=
    integrable_of_bdd (measurable_abs.comp (measurable_lin v)) (∑ j, |v j|) fun u hu => by
      rw [abs_abs]; exact abs_lin_le v hu
  have iY : Integrable (fun u => |lin v (wt (ρ u))|) (cube m) :=
    integrable_of_bdd (measurable_abs.comp mY) (∑ j, |v j|) fun u _ => by
      rw [abs_abs]; exact abs_lin_le v (abs_wt_le (ρ u))
  have iW : Integrable (fun u => |lin v u - lin v (wt (ρ u))|) (cube m) :=
    integrable_of_bdd (measurable_abs.comp ((measurable_lin v).sub mY)) (2 * ∑ j, |v j|)
      fun u hu => by
        rw [abs_abs]
        refine (abs_sub _ _).trans ?_
        linarith [abs_lin_le v hu, abs_lin_le v (abs_wt_le (ρ u))]
  rw [← integral_comp_rank h1 h2 fun σ => |lin v (wt σ)|]
  calc ∫ u, |lin v (wt (ρ u))| ∂cube m
      ≤ ∫ u, (|lin v u| + |lin v u - lin v (wt (ρ u))|) ∂cube m :=
        integral_mono iY (iX.add iW) fun u => by
          show |lin v (wt (ρ u))| ≤ |lin v u| + |lin v u - lin v (wt (ρ u))|
          have := abs_sub (lin v u) (lin v u - lin v (wt (ρ u)))
          rwa [sub_sub_cancel] at this
    _ = ∫ u, |lin v u| ∂cube m + ∫ u, |lin v u - lin v (wt (ρ u))| ∂cube m := integral_add iX iW
    _ ≤ _ := by
        gcongr
        exact (integral_abs_le_sqrt iW (integrable_diff_sq h1 v)).trans (Real.sqrt_le_sqrt (h3 v))

theorem PD_le (hm : 1 ≤ m) (v : Fin m → ℝ) (hv : ∀ j, v j ≠ 0) :
    PD v ≤ PC v + 8 * (m : ℝ) ^ (-(1 / 4) : ℝ) := by
  classical
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hS : 0 < ∑ j, v j ^ 2 := sum_pos (fun j _ => by have := hv j; positivity) hne
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set p : ℝ := (m : ℝ) ^ (-(1 / 4) : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hm0 _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num)
  have hp4 : p ^ 4 = 1 / m := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
    rw [Real.rpow_neg_one]
  rcases le_or_gt ((∑ j, v j) ^ 2 * p) (∑ j, v j ^ 2) with h | h
  · have hI := interval_le hm v hv (-|∑ j, v j|) |∑ j, v j|
    have hκ : ((1 + (∑ j, v j) ^ 2 / ∑ j, v j ^ 2) / m) ^ (1 / 3 : ℝ) ≤ 2 * p := by
      have h3 : (1 + (∑ j, v j) ^ 2 / ∑ j, v j ^ 2) / m ≤ (2 * p) ^ 3 := by
        have h4 : (∑ j, v j) ^ 2 / ∑ j, v j ^ 2 ≤ 1 / p := by
          rw [div_le_div_iff₀ hS hp0]; linarith
        calc (1 + (∑ j, v j) ^ 2 / ∑ j, v j ^ 2) / m
            = (1 + (∑ j, v j) ^ 2 / ∑ j, v j ^ 2) * p ^ 4 := by rw [hp4]; ring
          _ ≤ (1 + 1 / p) * p ^ 4 := by gcongr
          _ = p ^ 3 * (p + 1) := by field_simp
          _ ≤ (2 * p) ^ 3 := by nlinarith [pow_pos hp0 3]
      calc _ ≤ ((2 * p) ^ 3) ^ (1 / 3 : ℝ) := by gcongr
        _ = 2 * p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hD : PD v ≤ avgPerm (fun σ =>
        if -|∑ j, v j| ≤ lin v (wt σ) ∧ lin v (wt σ) ≤ |∑ j, v j| then 1 else 0) := by
      unfold PD avgPerm
      refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
      by_cases h5 : |lin v (wt σ)| < |∑ j, v j|
      · rw [ite_eq_left h5, ite_eq_left (abs_le.1 h5.le)]
      · rw [ite_eq_right h5]; split_ifs <;> norm_num
    have hC : (cube m).real {u | -|∑ j, v j| ≤ lin v u ∧ lin v u ≤ |∑ j, v j|} ≤ PC v := by
      have hsub : {u : Fin m → ℝ | -|∑ j, v j| ≤ lin v u ∧ lin v u ≤ |∑ j, v j|}
          ⊆ {u | |lin v u| < |∑ j, v j|} ∪ ({u | lin v u ∈ Set.Icc (-|∑ j, v j|) (-|∑ j, v j|)}
            ∪ {u | lin v u ∈ Set.Icc |∑ j, v j| |∑ j, v j|}) := by
        rintro u ⟨ha, hb⟩
        by_cases h6 : |lin v u| < |∑ j, v j|
        · exact Or.inl h6
        rcases le_abs'.1 (not_lt.1 h6) with h7 | h7
        · exact Or.inr (Or.inl ⟨ha, h7⟩)
        · exact Or.inr (Or.inr ⟨h7, hb⟩)
      have c1 := (measureReal_mono (μ := cube m) hsub).trans (measureReal_union_le _ _)
      have c2 := measureReal_union_le (μ := cube m)
        {u | lin v u ∈ Set.Icc (-|∑ j, v j|) (-|∑ j, v j|)}
        {u | lin v u ∈ Set.Icc |∑ j, v j| |∑ j, v j|}
      have c3 := prob_Icc_le hm v hv (le_refl (-|∑ j, v j|))
      have c4 := prob_Icc_le hm v hv (le_refl |∑ j, v j|)
      rw [sub_self, zero_div] at c3 c4
      unfold PC
      linarith
    linarith
  · have hT2 : 0 < (∑ j, v j) ^ 2 := by
      by_contra h0
      nlinarith [sq_nonneg (∑ j, v j)]
    have hT : 0 < |∑ j, v j| := abs_pos.2 fun h0 => by rw [h0] at hT2; simp at hT2
    have hD : PD v ≤ 1 := by
      unfold PD avgPerm
      rw [div_le_one (by positivity)]
      calc _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℝ) :=
            sum_le_sum fun σ _ => by split_ifs <;> norm_num
        _ = _ := by simp [Fintype.card_perm]
    have hX : Integrable (fun u => lin v u ^ 2) (cube m) :=
      integrable_of_bdd ((measurable_lin v).pow_const 2) ((∑ j, |v j|) ^ 2) fun u hu => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_lin_le v hu) 2
    have hC : 1 - p ≤ PC v := by
      have c1 := prob_sq_le hX hT
      rw [sq_abs] at c1
      have c2 : (∫ u, lin v u ^ 2 ∂cube m) / (∑ j, v j) ^ 2 ≤ p := by
        rw [div_le_iff₀ hT2]
        linarith [integral_lin_sq_le v]
      have hms : MeasurableSet {u : Fin m → ℝ | |lin v u| < |∑ j, v j|} :=
        measurableSet_lt (measurable_abs.comp (measurable_lin v)) measurable_const
      have c3 := probReal_compl_eq_one_sub (μ := cube m) hms
      have c4 : {u : Fin m → ℝ | |lin v u| < |∑ j, v j|}ᶜ = {u | |∑ j, v j| ≤ |lin v u|} := by
        ext u; simp
      rw [c4] at c3
      unfold PC
      linarith
    linarith

end Shepp
