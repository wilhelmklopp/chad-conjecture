import Shepp.Ceiling.Basic

/-! # Descartes for `P(x) / (1 - x) ^ 2` -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace Descartes

/-- Rolle's theorem for a finite set of zeros in `(0, 1)`. -/
theorem rolle_card {h h' : ℝ → ℝ} (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' x) x)
    (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ h x = 0) :
    ∃ T' : Finset ℝ, (∀ x ∈ T', x ∈ Set.Ioo (0 : ℝ) 1 ∧ h' x = 0) ∧
      (∀ y ∈ T', ∃ z ∈ T, y < z) ∧ #T ≤ #T' + 1 := by
  induction T using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨T', h1, h2, h3⟩ := ih fun x hx => hT x (mem_insert_of_mem hx)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp, by simp⟩
    have hm := s.max'_mem hs
    obtain ⟨m0, m1⟩ := hT _ (mem_insert_of_mem hm)
    obtain ⟨a0, a1⟩ := hT a (mem_insert_self _ _)
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := h) (f' := h') (ha _ hm)
      (fun x hx => (hd x ⟨m0.1.trans_le hx.1, hx.2.trans_lt a0.2⟩).continuousAt.continuousWithinAt)
      (m1.trans a1.symm) (fun x hx => hd x ⟨m0.1.trans hx.1, hx.2.trans a0.2⟩)
    have hcT : c ∉ T' := fun hcT => by
      obtain ⟨z, hz, hcz⟩ := h2 c hcT
      exact absurd (hcz.trans_le (s.le_max' z hz)) (not_lt.2 hc.1.le)
    refine ⟨insert c T', ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨⟨m0.1.trans hc.1, hc.2.trans a0.2⟩, hc0⟩
      · exact h1 x hx
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact ⟨a, mem_insert_self _ _, hc.2⟩
      · obtain ⟨z, hz, hyz⟩ := h2 y hy
        exact ⟨z, mem_insert_of_mem hz, hyz⟩
    · rw [card_insert_of_notMem hcT]
      exact (card_insert_le _ _).trans (by omega)

/-- `∑ k ^ p * |c k| * ρ ^ k` converges for all `p` and all `ρ` in `(0, 1)`. -/
def Gr (c : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Summable fun k : ℕ => (k : ℝ) ^ p * (|c k| * ρ ^ k)

theorem Gr.mul {c : ℕ → ℝ} (h : Gr c) (t : ℝ) : Gr fun k => ((k : ℝ) - t) * c k := by
  intro p ρ h0 h1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((h (p + 1) ρ h0 h1).add ((h p ρ h0 h1).mul_left |t|))
  have hk : |(k : ℝ) - t| ≤ k + |t| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg k)]
  have h2 : (k : ℝ) ^ p * (|(k : ℝ) - t| * |c k| * ρ ^ k)
      ≤ (k : ℝ) ^ p * ((k + |t|) * |c k| * ρ ^ k) := by gcongr
  rw [abs_mul]
  exact h2.trans (le_of_eq (by ring))

theorem Gr.summable {c : ℕ → ℝ} (h : Gr c) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable fun k => c k * x ^ k := by
  refine Summable.of_norm ((h 0 x hx.1 hx.2).congr fun k => ?_)
  rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx.1 k)]

/-- The bound for the differentiated terms. -/
theorem term_bound (C : ℝ) (k : ℕ) {ρ y : ℝ} (hy0 : 0 < y) (hyρ : y ≤ ρ) :
    ‖C * ((k : ℝ) * y ^ (k - 1))‖ ≤ (k : ℝ) ^ 1 * (|C| * ρ ^ k) / ρ := by
  have hρ : 0 < ρ := hy0.trans_le hyρ
  rcases k with _ | k
  · simp
  have e : ((k + 1 : ℕ) : ℝ) ^ 1 * (|C| * ρ ^ (k + 1)) / ρ
      = |C| * (((k + 1 : ℕ) : ℝ) * ρ ^ k) := by
    rw [div_eq_iff hρ.ne', pow_succ]; ring
  have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [e, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg h2 (pow_nonneg hy0.le k))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hyρ k) h2) (abs_nonneg C)

theorem Gr.hasDerivAt {c : ℕ → ℝ} (h : Gr c) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => ∑' k, c k * z ^ k) (∑' k : ℕ, c k * (k * x ^ (k - 1))) x := by
  obtain ⟨ρ, hxρ, hρ1⟩ := exists_between hx.2
  have hρ : 0 < ρ := hx.1.trans hxρ
  have hu := (h 1 ρ hρ hρ1).div_const ρ
  have hxt : x ∈ Set.Ioo 0 ρ := ⟨hx.1, hxρ⟩
  have hd : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo 0 ρ →
      HasDerivAt (fun z : ℝ => c k * z ^ k) (c k * (k * y ^ (k - 1))) y :=
    fun k y _ => (hasDerivAt_pow k y).const_mul (c k)
  exact hasDerivAt_tsum_of_isPreconnected (g := fun k z => c k * z ^ k)
    (g' := fun k y => c k * (k * y ^ (k - 1))) hu isOpen_Ioo isPreconnected_Ioo hd
    (fun k y hy => term_bound (c k) k hy.1 hy.2.le) hxt (h.summable hx) hxt

/-- The derivative of `x ^ (-t) * ∑ c k * x ^ k`. -/
theorem Gr.hasDerivAt_rpow {c : ℕ → ℝ} (h : Gr c) (t : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => z ^ (-t) * ∑' k, c k * z ^ k)
      (x ^ (-t - 1) * ∑' k : ℕ, ((k : ℝ) - t) * c k * x ^ k) x := by
  have h1 := (Real.hasDerivAt_rpow_const (x := x) (p := -t) (Or.inl hx.1.ne')).mul
    (h.hasDerivAt hx)
  have e1 : ∑' k : ℕ, ((k : ℝ) - t) * c k * x ^ k
      = x * (∑' k : ℕ, c k * (k * x ^ (k - 1))) - t * ∑' k, c k * x ^ k := by
    have hs : Summable fun k : ℕ => (k : ℝ) * c k * x ^ k := by
      simpa using (h.mul 0).summable hx
    have e2 : x * (∑' k : ℕ, c k * (k * x ^ (k - 1))) = ∑' k : ℕ, (k : ℝ) * c k * x ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; ring
    rw [e2, ← tsum_mul_left, ← hs.tsum_sub ((h.summable hx).mul_left t)]
    exact tsum_congr fun k => by ring
  have e3 : x ^ (-t) = x ^ (-t - 1) * x := by
    rw [Real.rpow_sub_one hx.1.ne', div_mul_cancel₀ _ hx.1.ne']
  refine h1.congr_deriv ?_
  rw [e1, e3]
  ring

/-- A power series with coefficients of one weak sign has no zero in `(0, 1)`. -/
theorem tsum_ne_zero_of_sign {c : ℕ → ℝ} (h : Gr c) (hc : ∃ k, c k ≠ 0) {ε : ℝ} (hε : ε ≠ 0)
    (hs : ∀ k, 0 ≤ ε * c k) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : ∑' k, c k * x ^ k ≠ 0 := by
  obtain ⟨i, hi⟩ := hc
  have hpos : 0 < ∑' k, ε * (c k * x ^ k) := by
    refine ((h.summable hx).mul_left ε).tsum_pos (fun k => ?_) i ?_
    · rw [← mul_assoc]; exact mul_nonneg (hs k) (pow_pos hx.1 k).le
    · rw [← mul_assoc]
      exact mul_pos ((hs i).lt_of_ne (mul_ne_zero hε hi).symm) (pow_pos hx.1 i)
  intro h0
  rw [tsum_mul_left, h0, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- **Descartes' rule for power series** on `(0, 1)`: if the signs of the coefficients are given by
`(-1) ^ g k` for a monotone `g ≤ s`, there are at most `s` zeros. -/
theorem card_zeros_le (s : ℕ) : ∀ c : ℕ → ℝ, Gr c → (∃ k, c k ≠ 0) → ∀ ε : ℝ, ε ≠ 0 →
    ∀ g : ℕ → ℕ, Monotone g → (∀ k, g k ≤ s) → (∀ k, 0 ≤ ε * (-1) ^ g k * c k) →
    ∀ T : Finset ℝ, (∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∑' k, c k * x ^ k = 0) → #T ≤ s := by
  have base : ∀ c : ℕ → ℝ, Gr c → (∃ k, c k ≠ 0) → ∀ ε : ℝ, ε ≠ 0 →
      ∀ g : ℕ → ℕ, (∀ k, g k = 0) → (∀ k, 0 ≤ ε * (-1) ^ g k * c k) →
      ∀ T : Finset ℝ, (∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∑' k, c k * x ^ k = 0) → #T = 0 := by
    intro c hG hc ε hε g hg hs T hT
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    exact tsum_ne_zero_of_sign hG hc hε (fun k => by simpa [hg k] using hs k) (hT x hx).1
      (hT x hx).2
  induction s with
  | zero =>
    intro c hG hc ε hε g _ hg hs T hT
    exact (base c hG hc ε hε g (fun k => Nat.le_zero.1 (hg k)) hs T hT).le
  | succ s ih =>
    intro c hG hc ε hε g hmono hg hs T hT
    by_cases H : ∃ k, 1 ≤ g k
    swap
    · push Not at H
      exact (base c hG hc ε hε g (fun k => Nat.lt_one_iff.1 (H k)) hs T hT).le.trans (Nat.zero_le _)
    classical
    obtain ⟨r, hr, hlt⟩ : ∃ r, 1 ≤ g r ∧ ∀ k < r, g k = 0 :=
      ⟨Nat.find H, Nat.find_spec H, fun k hk => Nat.lt_one_iff.1 (not_le.1 (Nat.find_min H hk))⟩
    set t : ℝ := r - 1 / 2 with ht
    have hle : ∀ k, r ≤ k → 0 < (k : ℝ) - t := fun k hk => by
      have : (r : ℝ) ≤ k := by exact_mod_cast hk
      rw [ht]; linarith
    have hgt : ∀ k, k < r → (k : ℝ) - t < 0 := fun k hk => by
      have : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
      rw [ht]; linarith
    obtain ⟨T', h1, -, h3⟩ := rolle_card (fun x hx => hG.hasDerivAt_rpow t hx) T fun x hx =>
      ⟨(hT x hx).1, by simp only [(hT x hx).2, mul_zero]⟩
    refine h3.trans (Nat.succ_le_succ (ih _ (hG.mul t) ?_ (-ε) (neg_ne_zero.2 hε) (fun k => g k - 1)
      (fun i j hij => Nat.sub_le_sub_right (hmono hij) 1) (fun k => ?_) (fun k => ?_) T' ?_))
    · obtain ⟨k, hk⟩ := hc
      refine ⟨k, mul_ne_zero ?_ hk⟩
      rcases lt_or_ge k r with hkr | hkr
      · exact (hgt k hkr).ne
      · exact (hle k hkr).ne'
    · have := hg k
      show g k - 1 ≤ s
      omega
    · have hsk := hs k
      show 0 ≤ -ε * (-1) ^ (g k - 1) * (((k : ℝ) - t) * c k)
      rcases lt_or_ge k r with hkr | hkr
      · rw [hlt k hkr] at hsk ⊢
        have := mul_nonneg hsk (neg_nonneg.2 (hgt k hkr).le)
        refine this.trans_eq ?_
        simp only [Nat.zero_sub]
        ring
      · obtain ⟨j, hj⟩ : ∃ j, g k = j + 1 := ⟨g k - 1, by have := hmono hkr; omega⟩
        rw [hj] at hsk ⊢
        refine (mul_nonneg hsk (hle k hkr).le).trans_eq ?_
        rw [Nat.add_sub_cancel]
        ring
    · intro x hx
      obtain ⟨hx1, hx2⟩ := h1 x hx
      exact ⟨hx1, (mul_eq_zero.1 hx2).resolve_left (Real.rpow_pos_of_pos hx1.1 _).ne'⟩

/-- `∑ (k + 1 - j)₊ x ^ k = x ^ j / (1 - x) ^ 2`. -/
theorem hasSum_shift (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => ((k + 1 - j : ℕ) : ℝ) * x ^ k) (x ^ j / (1 - x) ^ 2) := by
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have A := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left (x ^ j)
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ range j, ((i + 1 - j : ℕ) : ℝ) * x ^ i = 0 :=
    sum_eq_zero fun i hi => by
      have := mem_range.1 hi
      rw [show i + 1 - j = 0 by omega]; simp
  rw [h0, sub_zero]
  convert A using 1
  · funext k
    rw [show k + j + 1 - j = k + 1 by omega, Nat.choose_one_right, pow_add]
    ring
  · ring

/-- `P(x) / (1 - x) ^ 2` is the generating function of the positions. -/
theorem hasSum_pos {n : ℕ} (a : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => pos a (k + 1) * x ^ k)
      ((∑ l : Fin (n + 1), a l * x ^ (l : ℕ)) / (1 - x) ^ 2) := by
  have h := hasSum_sum (s := univ) fun (j : Fin (n + 1)) _ => (hasSum_shift j hx).mul_left (a j)
  convert h using 1
  · funext k
    rw [pos, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · rw [sum_div]
    exact sum_congr rfl fun j _ => by ring

theorem gr_pos {n : ℕ} (a : Fin (n + 1) → ℝ) : Gr fun k => pos a (k + 1) := by
  intro p ρ h0 h1
  have hn : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h0]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one (p + 1) hn).add
      (summable_pow_mul_geometric_of_norm_lt_one p hn)).mul_left (∑ j, |a j|))
  have hk : |pos a (k + 1)| ≤ (∑ j, |a j|) * (k + 1) := by
    rw [pos, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, Nat.abs_cast]
    have : ((k + 1 - (j : ℕ) : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.sub_le _ _
    gcongr
  have h2 : (k : ℝ) ^ p * (|pos a (k + 1)| * ρ ^ k)
      ≤ (k : ℝ) ^ p * ((∑ j, |a j|) * (k + 1) * ρ ^ k) := by gcongr
  exact h2.trans (le_of_eq (by ring))

/-- After the last kick the particle moves with constant velocity. -/
theorem pos_tail {n : ℕ} (a : Fin (n + 1) → ℝ) {k : ℕ} (hk : n ≤ k) :
    pos a (k + 1) = pos a (n + 1) + ((k : ℝ) - n) * ∑ j, a j := by
  rw [pos, pos, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := j.is_lt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

theorem sign_neg {A u v : ℝ} (h : 0 < A * u) (h' : u * v < 0) : A * v < 0 := by
  by_contra hc
  nlinarith [mul_neg_of_pos_of_neg h h', mul_nonneg (not_lt.1 hc) (sq_nonneg u)]

theorem sign_nonneg {A u v : ℝ} (h : 0 < A * u) (h' : 0 ≤ u * v) : 0 ≤ A * v := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have : 0 < u ^ 2 := by positivity
  by_contra hc
  nlinarith [mul_nonneg h.le h', mul_neg_of_neg_of_pos (not_le.1 hc) this]

/-- The number of sign changes among `c 0, …, c k`. -/
noncomputable def chg (c : ℕ → ℝ) (k : ℕ) : ℕ := #{j ∈ range k | c j * c (j + 1) < 0}

theorem chg_mono (c : ℕ → ℝ) : Monotone (chg c) := fun _ _ h =>
  card_le_card (filter_subset_filter _ (range_mono h))

theorem chg_succ (c : ℕ → ℝ) (k : ℕ) :
    chg c (k + 1) = chg c k + if c k * c (k + 1) < 0 then 1 else 0 := by
  unfold chg
  rw [range_add_one, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem chg_sign {c : ℕ → ℝ} {n : ℕ} (hc : ∀ k ≤ n, c k ≠ 0) :
    ∀ k ≤ n, 0 < c 0 * (-1) ^ chg c k * c k := by
  intro k
  induction k with
  | zero =>
    intro _
    have := hc 0 (Nat.zero_le _)
    simpa [chg] using this
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    rw [chg_succ]
    split_ifs with h1
    · have := sign_neg h h1
      rw [pow_succ]
      linarith
    · rw [add_zero]
      refine (sign_nonneg h (not_lt.1 h1)).lt_of_ne (Ne.symm ?_)
      exact mul_ne_zero (mul_ne_zero (hc 0 (Nat.zero_le _)) (pow_ne_zero _ (by norm_num))) (hc _ hk)

theorem card_le_passages {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hpos : ∀ k, 1 ≤ k → k ≤ n + 1 → pos a k ≠ 0) (T : Finset ℝ)
    (hT : ∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∈ realZeros a) : #T ≤ passages a := by
  set c : ℕ → ℝ := fun k => pos a (k + 1) with hcdef
  have hc : ∀ k ≤ n, c k ≠ 0 := fun k hk => hpos (k + 1) (by omega) (by omega)
  have htail : ∀ k, n ≤ k → c n * c k = c n ^ 2 + ((k : ℝ) - n) * (c n * ∑ j, a j) := by
    intro k hk
    have : c k = c n + ((k : ℝ) - n) * ∑ j, a j := pos_tail a hk
    rw [this]; ring
  have hS : ∀ k, n ≤ k → c n * c k < 0 → c n * ∑ j, a j < 0 := by
    intro k hk h
    rw [htail k hk] at h
    have hk' : (0 : ℝ) ≤ (k : ℝ) - n := sub_nonneg.2 (by exact_mod_cast hk)
    by_contra h0
    nlinarith [mul_nonneg hk' (not_lt.1 h0), sq_nonneg (c n)]
  refine card_zeros_le (passages a) c (gr_pos a) ⟨0, hc 0 (Nat.zero_le _)⟩ (c 0)
    (hc 0 (Nat.zero_le _))
    (fun k => chg c (min k n) + if n ≤ k ∧ c n * c k < 0 then 1 else 0) ?_ ?_ ?_ T ?_
  · intro i j hij
    refine Nat.add_le_add (chg_mono c (min_le_min_right n hij)) ?_
    by_cases hi : n ≤ i ∧ c n * c i < 0
    · have hj : n ≤ j ∧ c n * c j < 0 := by
        refine ⟨hi.1.trans hij, ?_⟩
        have h1 := hS i hi.1 hi.2
        have h2 := hi.2
        rw [htail i hi.1] at h2
        rw [htail j (hi.1.trans hij)]
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        nlinarith [mul_nonneg (sub_nonneg.2 this) (neg_nonneg.2 h1.le)]
      simp [hi, hj]
    · simp [hi]
  · intro k
    unfold passages
    refine Nat.add_le_add ?_ ?_
    · refine (chg_mono c (min_le_right k n)).trans ?_
      refine card_le_card_of_injOn (fun j => j + 1) (fun j hj => ?_)
        (fun i _ j _ hij => Nat.succ_injective hij)
      have hj' := mem_filter.1 hj
      exact mem_filter.2 ⟨mem_range.2 (Nat.succ_lt_succ (mem_range.1 hj'.1)), hj'.2⟩
    · by_cases h : n ≤ k ∧ c n * c k < 0
      · have h1 : pos a (n + 1) * ∑ j, a j < 0 := hS k h.1 h.2
        simp [h1, h.1, h.2]
      · simp [h]
  · intro k
    show 0 ≤ c 0 * (-1) ^ (chg c (min k n) + if n ≤ k ∧ c n * c k < 0 then 1 else 0) * c k
    rcases le_total k n with hk | hk
    · have h0 : ¬ (n ≤ k ∧ c n * c k < 0) := by
        rintro ⟨h1, h2⟩
        obtain rfl := le_antisymm hk h1
        exact absurd h2 (not_lt.2 (mul_self_nonneg _))
      simp only [h0, ite_false, add_zero, min_eq_left hk]
      exact (chg_sign hc k hk).le
    · rw [min_eq_right hk]
      have h := chg_sign hc n le_rfl
      by_cases h1 : c n * c k < 0
      · have := sign_neg h h1
        simp only [hk, h1, and_self, ite_true, pow_succ]
        linarith
      · simp only [h1, and_false, ite_false, add_zero]
        exact sign_nonneg h (not_lt.1 h1)
  · intro x hx
    obtain ⟨h1, h2⟩ := hT x hx
    refine ⟨h1, ?_⟩
    have h3 : ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 := h2
    rw [(hasSum_pos a h1).tsum_eq, h3, zero_div]

end Descartes

/-- The zeros of a polynomial in `(0, 1)` are at most the passages of its kicks. -/
theorem zeros_le_passages {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hpos : ∀ k, 1 ≤ k → k ≤ n + 1 → pos a k ≠ 0) (hsum : ∑ j, a j ≠ 0) :
    (realZeros a ∩ Set.Ioo 0 1).ncard ≤ passages a := by
  have _ := hsum
  by_cases hf : (realZeros a ∩ Set.Ioo 0 1).Finite
  · rw [Set.ncard_eq_toFinset_card _ hf]
    exact Descartes.card_le_passages a hpos _ fun x hx =>
      ⟨((Set.Finite.mem_toFinset hf).1 hx).2, ((Set.Finite.mem_toFinset hf).1 hx).1⟩
  · rw [Set.Infinite.ncard hf]
    exact Nat.zero_le _

end Shepp
