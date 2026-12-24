import Shepp.Block

/-!
# The law

Block `k` is the set of `x` with `cut (k + 1) < |x| ≤ cut k`. On it
`|coeffFun x| = exp (height k - exp (slope k * |x|))`, where the heights increase so fast that a
coefficient from a lower block is negligible in degree `deg k`. The law is that of `coeffFun U` with
`U` uniform on `[-1, 1]`.
-/

open MeasureTheory Finset Filter
open scoped ENNReal

namespace Shepp

/-- `log 2` times this is `log (1 / cut k)`. -/
def expo : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * (k + 1) * expo k + 1

/-- The degree at which block `k` is used. -/
def deg (k : ℕ) : ℕ := 2 ^ ((k + 1) * expo k)

/-- The probability of the blocks `k, k + 1, …` together. -/
noncomputable def cut (k : ℕ) : ℝ := (1 / 2) ^ expo k

/-- The constant `M` of block `k`. -/
noncomputable def slope (k : ℕ) : ℝ := ((deg k : ℝ) + 2) ^ 5

/-- The height `H` of block `k`. -/
noncomputable def height : ℕ → ℝ
  | 0 => 0
  | k + 1 => height k + ((deg (k + 1) : ℝ) + 2) ^ 2 * Real.exp (slope (k + 1))

theorem expo_lt_succ (k : ℕ) : expo k < expo (k + 1) := by
  show expo k < 2 * (k + 1) * expo k + 1
  nlinarith [Nat.zero_le (k * expo k)]

theorem expo_strictMono : StrictMono expo := strictMono_nat_of_lt_succ expo_lt_succ

theorem le_expo (k : ℕ) : k ≤ expo k := expo_strictMono.le_apply

theorem cut_zero : cut 0 = 1 := by simp [cut, expo]

theorem cut_pos (k : ℕ) : 0 < cut k := by unfold cut; positivity

theorem cut_strictAnti : StrictAnti cut := fun _ _ h =>
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (expo_strictMono h)

theorem cut_le_one (k : ℕ) : cut k ≤ 1 := by
  rw [← cut_zero]; exact cut_strictAnti.antitone (Nat.zero_le k)

theorem tendsto_cut : Tendsto cut atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    expo_strictMono.tendsto_atTop

theorem cut_succ (k : ℕ) : cut (k + 1) = 1 / (2 * (deg k : ℝ) ^ 2) := by
  have : expo (k + 1) = ((k + 1) * expo k) * 2 + 1 := by
    show 2 * (k + 1) * expo k + 1 = _
    ring
  rw [cut, this, deg, pow_succ, pow_mul]
  push_cast
  rw [one_div_pow, one_div_pow]
  field_simp

theorem log_deg (k : ℕ) : Real.log (deg k) = (k + 1) * (expo k * Real.log 2) := by
  rw [deg]; push_cast; rw [Real.log_pow]; push_cast; ring

theorem log_cut (k : ℕ) : Real.log (cut k) = -(expo k * Real.log 2) := by
  rw [cut, Real.log_pow, one_div, Real.log_inv]; ring

theorem one_le_deg (k : ℕ) : 1 ≤ deg k := Nat.one_le_two_pow

theorem slope_pos (k : ℕ) : 0 < slope k := by unfold slope; positivity

theorem height_mono : Monotone height := monotone_nat_of_le_succ fun k => by
  show height k ≤ height k + _
  have : 0 < ((deg (k + 1) : ℝ) + 2) ^ 2 * Real.exp (slope (k + 1)) := by positivity
  linarith

/-- The block containing `x` (and `0` for `x = 0`). -/
noncomputable def block (x : ℝ) : ℕ := sInf {k | cut (k + 1) < |x|}

theorem block_eq {x : ℝ} {k : ℕ} (h1 : cut (k + 1) < |x|) (h2 : k = 0 ∨ |x| ≤ cut k) :
    block x = k := by
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨k, h1⟩ fun m hm => ?_)
  rcases h2 with rfl | h2
  · exact Nat.zero_le _
  · by_contra hlt
    have : cut k ≤ cut (m + 1) := cut_strictAnti.antitone (by omega)
    exact absurd hm (not_lt.2 (h2.trans this))

theorem block_spec {x : ℝ} (hx : x ≠ 0) :
    cut (block x + 1) < |x| ∧ (block x = 0 ∨ |x| ≤ cut (block x)) := by
  have hne : {k | cut (k + 1) < |x|}.Nonempty := by
    have h := (tendsto_cut.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (abs_pos.2 hx))
    exact h.exists
  refine ⟨Nat.sInf_mem hne, ?_⟩
  rcases Nat.eq_zero_or_pos (block x) with h | h
  · exact Or.inl h
  · right
    obtain ⟨m, hm⟩ : ∃ m, block x = m + 1 := ⟨block x - 1, by omega⟩
    rw [hm]
    have := Nat.notMem_of_lt_sInf (s := {k | cut (k + 1) < |x|}) (m := m)
      (by change m < block x; omega)
    exact not_lt.1 this

theorem block_neg (x : ℝ) : block (-x) = block x := by unfold block; rw [abs_neg]

theorem block_zero : block 0 = 0 := by
  have : {k | cut (k + 1) < |(0 : ℝ)|} = ∅ := by
    ext k; simp [(cut_pos (k + 1)).le]
  rw [block, this, Nat.sInf_empty]

theorem measurable_block : Measurable block := by
  refine measurable_to_countable' fun k => ?_
  have : block ⁻¹' {k} = ({x | cut (k + 1) < |x|} ∩ {x | k = 0 ∨ |x| ≤ cut k})
      ∪ {x | x = 0 ∧ k = 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      by_cases hx : x = 0
      · right; subst hx; exact ⟨rfl, block_zero⟩
      · left; exact block_spec hx
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact block_eq h1 h2
      · exact block_zero
  rw [this]
  refine ((measurableSet_lt measurable_const measurable_abs).inter ?_).union ?_
  · by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, false_or]; exact measurableSet_le measurable_abs measurable_const
  · by_cases hk : k = 0
    · simp [hk]
    · simp [hk]

/-- `± exp (H - exp (M |x|))` with the sign of `x`. -/
noncomputable def piece (H M x : ℝ) : ℝ := Real.sign x * Real.exp (H - Real.exp (M * |x|))

theorem piece_neg (H M x : ℝ) : piece H M (-x) = -piece H M x := by
  unfold piece; rw [Real.sign_neg, abs_neg]; ring

theorem piece_ne_zero (H M : ℝ) {x : ℝ} (hx : x ≠ 0) : piece H M x ≠ 0 :=
  mul_ne_zero (fun h => hx (Real.sign_eq_zero_iff.1 h)) (Real.exp_pos _).ne'

theorem abs_piece (H M : ℝ) {x : ℝ} (hx : x ≠ 0) :
    |piece H M x| = Real.exp (H - Real.exp (M * |x|)) := by
  rw [piece, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> simp

theorem measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem measurable_piece (H M : ℝ) : Measurable (piece H M) :=
  measurable_sign.mul (by fun_prop)

/-- A piece pulls null sets back to null sets: its inverse functions are differentiable. -/
theorem volume_piece_preimage (H : ℝ) {M : ℝ} (hM : M ≠ 0) {N : Set ℝ} (hN0 : volume N = 0) :
    volume {x | x ≠ 0 ∧ piece H M x ∈ N} = 0 := by
  set f : ℝ → ℝ := fun y => Real.log (H - Real.log y) / M with hf
  set g : ℝ → ℝ := fun y => -(Real.log (H - Real.log (-y)) / M) with hg
  set A : Set ℝ := N ∩ {y | 0 < y ∧ Real.log y < H} with hA
  set B : Set ℝ := N ∩ {y | y < 0 ∧ Real.log (-y) < H} with hB
  have hsub : {x | x ≠ 0 ∧ piece H M x ∈ N} ⊆ f '' A ∪ g '' B := by
    rintro x ⟨hx0, hx⟩
    set r := Real.exp (H - Real.exp (M * |x|)) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hlog : Real.log r = H - Real.exp (M * |x|) := Real.log_exp _
    have hinv : Real.log (H - Real.log r) / M = |x| := by
      rw [hlog, sub_sub_cancel, Real.log_exp, mul_div_cancel_left₀ _ hM]
    have hlt : Real.log r < H := by
      rw [hlog]; linarith [Real.exp_pos (M * |x|)]
    rcases lt_or_gt_of_ne hx0 with h | h
    · right
      have hc : piece H M x = -r := by rw [piece, Real.sign_of_neg h]; ring
      refine ⟨piece H M x, ⟨hx, ?_, ?_⟩, ?_⟩
      · rw [hc]; linarith
      · rw [hc, neg_neg]; exact hlt
      · simp only [hg]
        rw [hc, neg_neg, hinv, abs_of_neg h, neg_neg]
    · left
      have hc : piece H M x = r := by rw [piece, Real.sign_of_pos h, one_mul]
      refine ⟨piece H M x, ⟨hx, ?_, ?_⟩, ?_⟩
      · rw [hc]; exact hr0
      · rw [hc]; exact hlt
      · simp only [hf]
        rw [hc, hinv, abs_of_pos h]
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_
      (measure_mono_null Set.inter_subset_left hN0)
    intro y hy
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : y ≠ 0 := hy.2.1.ne'
    have h2 : H - Real.log y ≠ 0 := (sub_pos.2 hy.2.2).ne'
    simp only [hf]
    fun_prop (disch := assumption)
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_
      (measure_mono_null Set.inter_subset_left hN0)
    intro y hy
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : -y ≠ 0 := (neg_pos.2 hy.2.1).ne'
    have h2 : H - Real.log (-y) ≠ 0 := (sub_pos.2 hy.2.2).ne'
    simp only [hg]
    fun_prop (disch := assumption)

/-- The coefficient, as a function of the uniform variable. -/
noncomputable def coeffFun (x : ℝ) : ℝ := piece (height (block x)) (slope (block x)) x

theorem coeffFun_neg (x : ℝ) : coeffFun (-x) = -coeffFun x := by
  unfold coeffFun; rw [block_neg, piece_neg]

theorem measurable_coeffFun : Measurable coeffFun := by
  have h1 : Measurable fun x => height (block x) :=
    (measurable_from_top (f := height)).comp measurable_block
  have h2 : Measurable fun x => slope (block x) :=
    (measurable_from_top (f := slope)).comp measurable_block
  exact measurable_sign.mul (Real.measurable_exp.comp
    (h1.sub (Real.measurable_exp.comp (h2.mul measurable_abs))))

/-- The law of the coefficients. -/
noncomputable def law : Measure ℝ := unif.map coeffFun

instance : IsProbabilityMeasure law := by
  unfold law
  constructor
  rw [Measure.map_apply measurable_coeffFun MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem law_symmetric : law.map (fun x => -x) = law := by
  unfold law
  rw [Measure.map_map measurable_neg measurable_coeffFun]
  have : (fun x : ℝ => -x) ∘ coeffFun = coeffFun ∘ fun x => -x := by
    funext x; simp only [Function.comp, coeffFun_neg]
  rw [this, ← Measure.map_map measurable_coeffFun measurable_neg,
    show unif.map (fun x => -x) = unif from Measure.map_neg_eq_self unif]

/-- The law has a density. -/
theorem law_absolutelyContinuous : law ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [law, Measure.map_apply measurable_coeffFun hN]
  refine unif_absolutelyContinuous ?_
  refine measure_mono_null
    (t := {0} ∪ ⋃ k, {x | x ≠ 0 ∧ piece (height k) (slope k) x ∈ N}) ?_
    (measure_union_null (by simp) (measure_iUnion_null fun k =>
      volume_piece_preimage (height k) (slope_pos k).ne' hN0))
  intro x hx
  by_cases h : x = 0
  · left; exact h
  · right; exact Set.mem_iUnion.2 ⟨block x, h, hx⟩

theorem log_le_sum (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ s ∈ range n, 1 / ((s : ℝ) + 1) := by
  have h := log_add_one_le_harmonic n
  rw [harmonic] at h
  push_cast at h
  simpa only [one_div] using h

theorem sum_le_self (n : ℕ) : ∑ s ∈ range n, 1 / ((s : ℝ) + 1) ≤ n := by
  calc _ ≤ ∑ s ∈ range n, (1 : ℝ) := sum_le_sum fun s _ => by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    _ = n := by simp

/-- In degree `deg k` the mean number of zeros is at least
`2 * (1 - 1 / (k + 1)) * log (deg k) - 10`. -/
theorem expectedZeros_law_ge {k : ℕ} (hk : 1 ≤ k) :
    2 * (1 - 1 / ((k : ℝ) + 1)) * Real.log (deg k) - 10 ≤ expectedZeros law (deg k) := by
  have hn1 : (1 : ℝ) ≤ deg k := by exact_mod_cast one_le_deg k
  have h1 : ∀ x, cut (k + 1) < |x| → |x| ≤ cut k →
      |coeffFun x| = Real.exp (height k - Real.exp (slope k * |x|)) := by
    intro x hx1 hx2
    have hx0 : x ≠ 0 := abs_pos.1 ((cut_pos _).trans hx1)
    rw [coeffFun, abs_piece _ _ hx0, block_eq hx1 (Or.inr hx2)]
  have h2 : ∀ x, cut k < |x| → |x| ≤ 1 → coeffFun x ≠ 0 ∧
      |coeffFun x| ≤ Real.exp (height k - ((deg k : ℝ) + 2) ^ 2 * Real.exp (slope k)) := by
    intro x hx _
    have hx0 : x ≠ 0 := abs_pos.1 ((cut_pos _).trans hx)
    refine ⟨piece_ne_zero _ _ hx0, ?_⟩
    rw [coeffFun, abs_piece _ _ hx0]
    refine Real.exp_le_exp.2 ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hlt : block x ≤ m := by
      by_contra hcon
      rcases (block_spec hx0).2 with h | h
      · omega
      · exact absurd (h.trans (cut_strictAnti.antitone (by omega : m + 1 ≤ block x))) (not_le.2 hx)
    have hh : height (m + 1)
        = height m + ((deg (m + 1) : ℝ) + 2) ^ 2 * Real.exp (slope (m + 1)) := rfl
    have := height_mono hlt
    have := Real.exp_pos (slope (block x) * |x|)
    linarith
  have hb := block_bound (n := deg k) measurable_coeffFun coeffFun_neg (cut_pos k) (cut_le_one k)
    (cut_pos (k + 1)).le (cut_le_one (k + 1)) (δ := 1 / ((deg k : ℝ) + 2) ^ 3) (by positivity)
    (slope_pos k).le ?_ h1 h2
  · refine le_trans ?_ hb
    have hS1 := log_le_sum (deg k + 1)
    have hS2 := sum_le_self (deg k + 1)
    set S := ∑ s ∈ range (deg k + 1), 1 / ((s : ℝ) + 1)
    have hcut : Real.log (cut k) = -(1 / ((k : ℝ) + 1) * Real.log (deg k)) := by
      rw [log_cut, log_deg]; field_simp
    rw [cut_succ, hcut]
    push_cast at hS1 hS2
    generalize (deg k : ℝ) = n at *
    have hlog : Real.log n ≤ Real.log (n + 1 + 1) := Real.log_le_log (by linarith) (by linarith)
    have hS0 : 0 ≤ S := le_trans (Real.log_nonneg hn1) (hlog.trans hS1)
    have hε : (n + 1) * (1 / (2 * n ^ 2)) + 2 * (n + 1) ^ 2 * (1 / (n + 2) ^ 3) ≤ 4 / (n + 1) := by
      have e1 : (n + 1) * (1 / (2 * n ^ 2)) ≤ 2 / (n + 1) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e2 : 2 * (n + 1) ^ 2 * (1 / (n + 2) ^ 3) ≤ 2 / (n + 1) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := by gcongr; linarith
        nlinarith
      have e3 : 4 / (n + 1) = 2 / (n + 1) + 2 / (n + 1) := by ring
      linarith
    have hεS : ((n + 1) * (1 / (2 * n ^ 2)) + 2 * (n + 1) ^ 2 * (1 / (n + 2) ^ 3)) * S ≤ 4 := by
      calc _ ≤ 4 / (n + 1) * (n + 1) := mul_le_mul hε hS2 hS0 (by positivity)
        _ = 4 := by field_simp
    nlinarith
  · have : slope k * (1 / ((deg k : ℝ) + 2) ^ 3) = ((deg k : ℝ) + 2) ^ 2 := by
      rw [slope]; field_simp
    rw [this]
    linarith [Real.add_one_le_exp (((deg k : ℝ) + 2) ^ 2)]

theorem le_log_deg (k : ℕ) : k * Real.log 2 ≤ Real.log (deg k) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h : (k : ℝ) ≤ expo k := by exact_mod_cast le_expo k
  rw [log_deg]
  have : (0 : ℝ) ≤ k * (expo k * Real.log 2) := by positivity
  nlinarith

theorem tendsto_log_deg : Tendsto (fun k => Real.log (deg k)) atTop atTop :=
  tendsto_atTop_mono le_log_deg (tendsto_natCast_atTop_atTop.atTop_mul_const
    (Real.log_pos (by norm_num)))

theorem tendsto_deg : Tendsto deg atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  show k ≤ 2 ^ ((k + 1) * expo k)
  calc k ≤ (k + 1) * expo k := by nlinarith [le_expo k]
    _ ≤ _ := Nat.lt_two_pow_self.le

/-- For every `c < 2`, `E N_n ≥ c log n` for infinitely many `n`. -/
theorem frequently_law {c : ℝ} (hc : c < 2) :
    ∃ᶠ n : ℕ in atTop, c * Real.log n ≤ expectedZeros law n := by
  refine tendsto_deg.frequently (Eventually.frequently ?_)
  have h1 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < (2 - c) / 4 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, tendsto_log_deg.eventually_ge_atTop (20 / (2 - c)), eventually_ge_atTop 1]
    with k hk1 hk2 hk3
  refine le_trans ?_ (expectedZeros_law_ge hk3)
  have hd : 0 < 2 - c := by linarith
  rw [div_le_iff₀ hd] at hk2
  have hL : 0 ≤ Real.log (deg k) := Real.log_nonneg (by exact_mod_cast one_le_deg k)
  nlinarith [mul_le_mul_of_nonneg_right hk1.le hL]

end Shepp
