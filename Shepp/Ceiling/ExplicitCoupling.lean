import Shepp.Ceiling.ExplicitRange

/-!
# The coupling with exact constants

`E (X - Y)² = (∑ v j² + (∑ v j)²) / (3 (m + 1))` for `X = ∑ v j u j` and `Y` the same sum with the ranks,
and the comparison on intervals that follows from it.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Coupling

lemma integral_sq_unif : ∫ t, t ^ 2 ∂unif = 1 / 3 := by
  rw [unif, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
  norm_num

lemma integral_inner_eq {x : ℝ} (hx : |x| ≤ 1) :
    ∫ w, ((2 * x + ∑ l, (x - sf x (w l))) / ((n : ℝ) + 2)) ^ 2 ∂cube n
      = ((4 - (n : ℝ)) * x ^ 2 + n) / ((n : ℝ) + 2) ^ 2 := by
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
  congr 1
  ring

lemma integral_dv_sq_eq (j : Fin (n + 1)) :
    ∫ u, dv u j * dv u j ∂cube (n + 1) = 2 / (3 * ((n : ℝ) + 2)) := by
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
  have hsq : Integrable (fun x : ℝ => (4 - (n : ℝ)) * x ^ 2) unif :=
    ((memLp_unif measurable_id 1 fun x hx => hx).integrable_sq).const_mul _
  calc ∫ u, dv u j * dv u j ∂cube (n + 1) = ∫ u, G (e u) ∂cube (n + 1) := by simp only [hG]
    _ = ∫ p, G p ∂(unif.prod (cube n)) := he.integral_comp e.measurableEmbedding G
    _ = ∫ x, ∫ w, G (x, w) ∂cube n ∂unif := integral_prod _ hint
    _ = ∫ x, ((4 - (n : ℝ)) * x ^ 2 + n) / ((n : ℝ) + 2) ^ 2 ∂unif :=
        integral_congr_ae (ae_unif.mono fun x hx => integral_inner_eq hx)
    _ = _ := by
        rw [integral_div, integral_add hsq (integrable_const _), integral_const_mul,
          integral_sq_unif]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        field_simp
        ring

lemma sum_dv_ae (n : ℕ) : ∀ᵐ u ∂cube (n + 1), ∑ j, dv u j = ∑ j, u j := by
  refine (ae_injective n).mono fun u hu => ?_
  have h : ∑ j, wt (Tuple.sort u)⁻¹ j = 0 := SmallEntries.sum_wt _
  have h2 : ∀ j, dv u j = u j - wt (Tuple.sort u)⁻¹ j := fun j => by
    unfold wt dv
    rw [sort_inv_eq_rk hu j]
  simp only [h2, sum_sub_distrib, h, sub_zero]

lemma integral_sum_dv_sq_eq (v : Fin (n + 1) → ℝ) :
    ∫ u, (∑ j, v j * dv u j) ^ 2 ∂cube (n + 1)
      = (∑ j, v j ^ 2 + (∑ j, v j) ^ 2) / (3 * ((n : ℝ) + 2)) := by
  obtain ⟨γ, -, hc⟩ := exists_cross n
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  set a : ℝ := 2 / (3 * ((n : ℝ) + 2)) with ha
  have e1 : ∀ v : Fin (n + 1) → ℝ, ∫ u, (∑ j, v j * dv u j) ^ 2 ∂cube (n + 1)
      = γ * (∑ j, v j) ^ 2 + (a - γ) * ∑ j, v j ^ 2 := by
    intro v
    have : ∀ u, (∑ j, v j * dv u j) ^ 2 = ∑ i, ∑ j, v i * v j * (dv u i * dv u j) := fun u => by
      rw [pow_two, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_dv_mul i j).const_mul _]
    have e2 : ∀ i j, v i * v j * ∫ u, dv u i * dv u j ∂cube (n + 1)
        = γ * (v i * v j) + if i = j then (a - γ) * v i ^ 2 else 0 := by
      intro i j
      by_cases h : i = j
      · subst h
        rw [ite_eq_left rfl, integral_dv_sq_eq i]; ring
      · rw [ite_eq_right h, hc i j h]; ring
    have e3 : ∀ i, ∫ u, ∑ j, v i * v j * (dv u i * dv u j) ∂cube (n + 1)
        = ∑ j, (γ * (v i * v j) + if i = j then (a - γ) * v i ^ 2 else 0) := fun i => by
      rw [integral_finsetSum _ fun j _ => (integrable_dv_mul i j).const_mul _]
      exact sum_congr rfl fun j _ => by rw [integral_const_mul, e2]
    simp only [e3, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
    rw [pow_two (∑ j, v j), sum_mul_sum]
    simp only [← mul_sum]
  have e4 : ∫ u, (∑ j, (1 : ℝ) * dv u j) ^ 2 ∂cube (n + 1) = ((n : ℝ) + 1) / 3 := by
    have h1 : ∫ u, (∑ j, (1 : ℝ) * dv u j) ^ 2 ∂cube (n + 1)
        = ∫ u, (0 + ∑ j : Fin (n + 1), u j) ^ 2 ∂cube (n + 1) :=
      integral_congr_ae ((sum_dv_ae n).mono fun u hu => by
        show (∑ j, (1 : ℝ) * dv u j) ^ 2 = (0 + ∑ j, u j) ^ 2
        simp only [one_mul, zero_add, hu])
    rw [h1, integral_sq_sum (fun _ t => t) (fun _ => memLp_unif measurable_id 1 fun x hx => hx)
      (fun _ => integral_id_unif) 0]
    simp only [integral_sq_unif, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [e1 v]
  have e5 := e1 fun _ => 1
  rw [e4] at e5
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one] at e5
  push_cast at e5
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ∑ j, v j ^ 2 = (∑ j, v j) ^ 2 := by simp
    rw [h1, ha]
    push_cast
    ring
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hγ : γ = 1 / (3 * ((n : ℝ) + 2)) := by
      have h1 : ((n : ℝ) + 1) * n * γ = ((n : ℝ) + 1) * n * (1 / (3 * ((n : ℝ) + 2))) := by
        have h2 : ((n : ℝ) + 1) * n * γ = ((n : ℝ) + 1) / 3 - a * ((n : ℝ) + 1) := by
          linarith
        rw [h2, ha]; field_simp; ring
      exact mul_left_cancel₀ (by positivity) h1
    rw [hγ, ha]; field_simp; ring

/-- The exact form of `exists_ranks`. -/
theorem exists_ranks_eq (hm : 1 ≤ m) : ∃ ρ : (Fin m → ℝ) → Equiv.Perm (Fin m),
    (∀ σ, MeasurableSet (ρ ⁻¹' {σ})) ∧ (∀ σ, (cube m).real (ρ ⁻¹' {σ}) = 1 / m.factorial) ∧
    ∀ v : Fin m → ℝ, ∫ u, (lin v u - lin v (wt (ρ u))) ^ 2 ∂(cube m)
      = (∑ j, v j ^ 2 + (∑ j, v j) ^ 2) / (3 * ((m : ℝ) + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨fun u => (Tuple.sort u)⁻¹, fun σ => ?_, prob_rank, fun v => ?_⟩
  · rw [preimage_eq]; exact measurableSet_sort _
  · have e : 3 * (((n + 1 : ℕ) : ℝ) + 1) = 3 * ((n : ℝ) + 2) := by push_cast; ring
    rw [e, ← integral_sum_dv_sq_eq v]
    refine integral_congr_ae ((ae_injective n).mono fun u hu => ?_)
    show (lin v u - lin v (wt (Tuple.sort u)⁻¹)) ^ 2 = (∑ j, v j * dv u j) ^ 2
    congr 1
    unfold lin
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold wt dv
    rw [sort_inv_eq_rk hu j]
    ring

/-- The part of `1 - (distance)² / t²` on the right of `β`. -/
noncomputable def tent (β t x : ℝ) : ℝ :=
  (Set.Icc β (β + t)).indicator (fun x => 1 - ((x - β) / t) ^ 2) x

lemma tent_nonneg {β t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ tent β t x := by
  unfold tent
  refine Set.indicator_nonneg (fun x hx => ?_) x
  have h1 : 0 ≤ (x - β) / t := div_nonneg (by linarith [hx.1]) ht.le
  have h2 : (x - β) / t ≤ 1 := (div_le_one ht).2 (by linarith [hx.2])
  nlinarith

lemma measurable_tent (β t : ℝ) : Measurable (tent β t) :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

lemma tent_le_one {β t : ℝ} (x : ℝ) : tent β t x ≤ 1 := by
  unfold tent
  refine Set.indicator_le' (fun x _ => ?_) (fun _ _ => zero_le_one) x
  show 1 - ((x - β) / t) ^ 2 ≤ 1
  linarith [sq_nonneg ((x - β) / t)]

lemma integral_tent {β t : ℝ} (ht : 0 < t) : ∫ x, tent β t x = 2 * t / 3 := by
  unfold tent
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∀ x ∈ Set.uIcc β (β + t),
      HasDerivAt (fun x => x - (x - β) ^ 3 / (3 * t ^ 2)) (1 - ((x - β) / t) ^ 2) x := by
    intro x _
    have h2 := (hasDerivAt_id' x).sub ((((hasDerivAt_id' x).sub_const β).pow 3).div_const (3 * t ^ 2))
    convert h2 using 1
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((by fun_prop : Continuous fun x : ℝ => 1 - ((x - β) / t) ^ 2).intervalIntegrable _ _)]
  field_simp
  ring

lemma integrable_tent (β t : ℝ) : Integrable (tent β t) := by
  unfold tent
  exact (ContinuousOn.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

/-- The mean of `tent` of a linear form whose density is at most `K`. -/
lemma integral_tent_lin_le (v : Fin (n + 1) → ℝ) (hv : ∀ j, v j ≠ 0) {K : ℝ}
    (hK : ∀ x, dens (fun j => |v j|) x ≤ K) (β : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ u, tent β t (lin v u) ∂cube (n + 1) ≤ K * (2 * t / 3) := by
  have hb : ∀ j, 0 < |v j| := fun j => abs_pos.2 (hv j)
  have h1 : ∫ u, tent β t (lin v u) ∂cube (n + 1)
      = ∫ u, tent β t (lin (fun j => |v j|) u) ∂cube (n + 1) := by
    have h2 := integral_map (μ := cube (n + 1)) (SmallEntries.mp_sign v).measurable.aemeasurable
      (f := fun u => tent β t (lin (fun j => |v j|) u))
      ((measurable_tent β t).comp (measurable_lin _)).aestronglyMeasurable
    rw [(SmallEntries.mp_sign v).map_eq] at h2
    rw [h2]
    simp only [SmallEntries.lin_abs_sign]
  rw [h1, Key.integral_lin hb (measurable_tent β t), ← integral_tent (β := β) ht,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (dens_nonneg hb x) (tent_nonneg ht x))
    ((integrable_tent β t).const_mul K) (ae_of_all _ fun x => ?_)
  exact mul_le_mul_of_nonneg_right (hK x) (tent_nonneg ht x)

/-- If `Y` lies in the interval, then `X` does too, or it is close by, or `X - Y` is large. -/
lemma tent_cover {α β t X Y : ℝ} (ht : 0 < t) (h1 : α ≤ Y) (h2 : Y ≤ β) (hX : ¬ (α ≤ X ∧ X ≤ β)) :
    1 ≤ tent β t X + tent (-α) t (-X) + (X - Y) ^ 2 / t ^ 2 := by
  have n1 := tent_nonneg (β := β) ht X
  have n2 := tent_nonneg (β := -α) ht (-X)
  have key : ∀ d : ℝ, 0 ≤ d → d ≤ |X - Y| → (d / t) ^ 2 ≤ (X - Y) ^ 2 / t ^ 2 := by
    intro d hd0 hd
    rw [div_pow, ← sq_abs (X - Y)]
    gcongr
  rcases not_and_or.1 hX with h | h
  · rw [not_le] at h
    have hd : α - X ≤ |X - Y| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    by_cases h3 : α - X ≤ t
    · have e : tent (-α) t (-X) = 1 - ((-X - -α) / t) ^ 2 := by
        unfold tent
        rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith, by linarith⟩)]
      have h4 := key (α - X) (by linarith) hd
      have e2 : -X - -α = α - X := by ring
      rw [e2] at e
      linarith
    · rw [not_le] at h3
      have h4 := key t ht.le (h3.le.trans hd)
      rw [div_self ht.ne', one_pow] at h4
      linarith
  · rw [not_le] at h
    have hd : X - β ≤ |X - Y| := le_trans (by linarith) (le_abs_self _)
    by_cases h3 : X - β ≤ t
    · have e : tent β t X = 1 - ((X - β) / t) ^ 2 := by
        unfold tent
        rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith, by linarith⟩)]
      have h4 := key (X - β) (by linarith) hd
      linarith
    · rw [not_le] at h3
      have h4 := key t ht.le (h3.le.trans hd)
      rw [div_self ht.ne', one_pow] at h4
      linarith

open Classical in
/-- Comparison on any interval, with the best constant this coupling gives. `D` bounds the density
of `∑ v j u j` for `∑ v j² = 1`. -/
theorem interval_le_sharp (v : Fin (n + 1) → ℝ) (hv : ∀ j, v j ≠ 0) {D q : ℝ}
    (hD : ∀ x, dens (fun j => |v j|) x * √(∑ j, v j ^ 2) ≤ D) (hq : 0 < q)
    (hκ : ∑ j, v j ^ 2 + (∑ j, v j) ^ 2 ≤ 2 * D * q ^ 3 * ((∑ j, v j ^ 2) * ((n : ℝ) + 2)))
    (α β : ℝ) :
    avgPerm (fun σ => if α ≤ lin v (wt σ) ∧ lin v (wt σ) ≤ β then 1 else 0)
      ≤ (cube (n + 1)).real {u | α ≤ lin v u ∧ lin v u ≤ β} + 2 * D * q := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_ranks_eq (m := n + 1) (by omega)
  have hS : 0 < ∑ j, v j ^ 2 := sum_pos (fun j _ => by have := hv j; positivity) univ_nonempty
  set S := ∑ j, v j ^ 2 with hSdef
  set d := √S with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hS
  have hd2 : d ^ 2 = S := Real.sq_sqrt hS.le
  set t := d * q with ht
  have ht0 : 0 < t := mul_pos hd0 hq
  set A : Set (Fin (n + 1) → ℝ) := {u | α ≤ lin v u ∧ lin v u ≤ β} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const (measurable_lin v)).inter
      (measurableSet_le (measurable_lin v) measurable_const)
  have hK : ∀ x, dens (fun j => |v j|) x ≤ D / d := fun x => by
    rw [le_div_iff₀ hd0]; exact hD x
  have i1 := integral_tent_lin_le v hv hK β ht0
  have i2 : ∫ u, tent (-α) t (-lin v u) ∂cube (n + 1) ≤ D / d * (2 * t / 3) := by
    have h := integral_tent_lin_le (fun j => -v j) (fun j => neg_ne_zero.2 (hv j)) (K := D / d)
      (by simpa only [abs_neg] using hK) (-α) ht0
    have e : ∀ u, lin (fun j => -v j) u = -lin v u := fun u => by simp [lin]
    simpa only [e] using h
  have i3 : ∫ u, (lin v u - lin v (wt (ρ u))) ^ 2 / t ^ 2 ∂cube (n + 1) ≤ 2 * D * q / 3 := by
    rw [integral_div, h3 v, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    refine hκ.trans (le_of_eq ?_)
    rw [ht, mul_pow, hd2]
    push_cast
    ring
  have I1 : Integrable (fun u => tent β t (lin v u)) (cube (n + 1)) :=
    integrable_of_bdd ((measurable_tent β t).comp (measurable_lin v)) 1 fun u _ => by
      rw [abs_of_nonneg (tent_nonneg ht0 _)]; exact tent_le_one _
  have I2 : Integrable (fun u => tent (-α) t (-lin v u)) (cube (n + 1)) :=
    integrable_of_bdd ((measurable_tent (-α) t).comp (measurable_lin v).neg) 1 fun u _ => by
      rw [abs_of_nonneg (tent_nonneg ht0 _)]; exact tent_le_one _
  have I3 : Integrable (fun u => (lin v u - lin v (wt (ρ u))) ^ 2 / t ^ 2) (cube (n + 1)) :=
    (integrable_diff_sq h1 v).div_const _
  have I0 : Integrable (A.indicator fun _ => (1 : ℝ)) (cube (n + 1)) :=
    (integrable_const 1).indicator hAm
  have hL := integral_comp_rank h1 h2
    fun σ => if α ≤ lin v (wt σ) ∧ lin v (wt σ) ≤ β then (1 : ℝ) else 0
  have IL : Integrable (fun u => if α ≤ lin v (wt (ρ u)) ∧ lin v (wt (ρ u)) ≤ β then (1 : ℝ) else 0)
      (cube (n + 1)) :=
    integrable_of_bdd (measurable_comp_rank h1
      fun σ => if α ≤ lin v (wt σ) ∧ lin v (wt σ) ≤ β then (1 : ℝ) else 0) 1 fun u _ => by
      split_ifs <;> norm_num
  have hpt : ∀ u, (if α ≤ lin v (wt (ρ u)) ∧ lin v (wt (ρ u)) ≤ β then (1 : ℝ) else 0)
      ≤ A.indicator (fun _ => (1 : ℝ)) u + (tent β t (lin v u) + tent (-α) t (-lin v u)
        + (lin v u - lin v (wt (ρ u))) ^ 2 / t ^ 2) := by
    intro u
    have n1 := tent_nonneg (β := β) ht0 (lin v u)
    have n2 := tent_nonneg (β := -α) ht0 (-lin v u)
    have n3 : 0 ≤ (lin v u - lin v (wt (ρ u))) ^ 2 / t ^ 2 := by positivity
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu]
      split_ifs <;> linarith
    · rw [Set.indicator_of_notMem hu]
      split_ifs with h
      · linarith [tent_cover ht0 h.1 h.2 hu]
      · linarith
  have hI := integral_mono IL (I0.add ((I1.add I2).add I3)) hpt
  rw [hL] at hI
  refine hI.trans ?_
  have e : ∫ u, (A.indicator (fun _ => (1 : ℝ)) u + (tent β t (lin v u) + tent (-α) t (-lin v u)
        + (lin v u - lin v (wt (ρ u))) ^ 2 / t ^ 2)) ∂cube (n + 1)
      = (cube (n + 1)).real A + (∫ u, tent β t (lin v u) ∂cube (n + 1)
        + ∫ u, tent (-α) t (-lin v u) ∂cube (n + 1)
        + ∫ u, (lin v u - lin v (wt (ρ u))) ^ 2 / t ^ 2 ∂cube (n + 1)) := by
    have I4 : Integrable (fun u => tent β t (lin v u) + tent (-α) t (-lin v u)) (cube (n + 1)) :=
      I1.add I2
    have I5 : Integrable (fun u => tent β t (lin v u) + tent (-α) t (-lin v u)
        + (lin v u - lin v (wt (ρ u))) ^ 2 / t ^ 2) (cube (n + 1)) := I4.add I3
    rw [integral_add I0 I5, integral_add I4 I3, integral_add I1 I2,
      integral_indicator_const _ hAm, smul_eq_mul, mul_one]
  have e2 : D / d * (2 * t / 3) = 2 * D * q / 3 := by rw [ht]; field_simp
  rw [e2] at i1 i2
  refine (le_of_eq e).trans ?_
  linarith

end Coupling

end Shepp
