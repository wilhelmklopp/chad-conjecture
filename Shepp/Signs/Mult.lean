import Shepp.Signs.Main
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Random signs: real zeros counted with multiplicity

`signs_mean_roots_le`: the mean number of real zeros, counted with multiplicity, of a polynomial with
independent fair signs as coefficients is at most `2 (H_{n+1} - 1)`, for every degree `n`.

* Descartes' rule for power series with multiplicities. A zero `x` of order `m` is described by
  `∑ k ^ i * c k * x ^ k = 0` for all `i < m`.
* With it the moves of `Perturb.lean` bound the zeros different from `1` and `-1`, with multiplicity.
* The zero `1` has at most half of the length as multiplicity (Newton's identities), and it is seldom a
  multiple zero (`cntZero_mul_le`). This is paid by the slack `D` in the sum of the increments.
-/

open MeasureTheory Finset Filter Topology

namespace Shepp.Signs.Mult

open Reduction Descartes

variable {n N : ℕ}

/-! ### Descartes' rule with multiplicities -/

/-- Rolle's theorem for a finite set of zeros in `(0, 1)`; the new zeros are different from the old ones. -/
theorem rolle_new {h h' : ℝ → ℝ} (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' x) x)
    (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ h x = 0) :
    ∃ T' : Finset ℝ, (∀ x ∈ T', x ∈ Set.Ioo (0 : ℝ) 1 ∧ h' x = 0 ∧ x ∉ T) ∧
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
      · refine ⟨⟨m0.1.trans hc.1, hc.2.trans a0.2⟩, hc0, fun hh => ?_⟩
        rcases mem_insert.1 hh with h4 | h4
        · exact absurd hc.2 (h4 ▸ lt_irrefl _)
        · exact absurd (s.le_max' _ h4) (not_le.2 hc.1)
      · obtain ⟨p1, p2, p3⟩ := h1 x hx
        refine ⟨p1, p2, fun hh => ?_⟩
        rcases mem_insert.1 hh with h4 | h4
        · obtain ⟨z, hz, hxz⟩ := h2 x hx
          exact absurd (hxz.trans (ha z hz)) (h4 ▸ lt_irrefl _)
        · exact p3 h4
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact ⟨a, mem_insert_self _ _, hc.2⟩
      · obtain ⟨z, hz, hyz⟩ := h2 y hy
        exact ⟨z, mem_insert_of_mem hz, hyz⟩
    · rw [card_insert_of_notMem hcT]
      exact (card_insert_le _ _).trans (by omega)

theorem gr_pow {c : ℕ → ℝ} (h : Gr c) (i : ℕ) : Gr fun k => (k : ℝ) ^ i * c k := by
  intro p ρ h0 h1
  refine (h (p + i) ρ h0 h1).congr fun k => ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ i), pow_add]
  ring

/-- **Descartes' rule for power series with multiplicities** on `(0, 1)`: if the signs of the coefficients
are given by `(-1) ^ g k` for a monotone `g ≤ s`, the orders of different zeros have a sum of at most `s`. -/
theorem mult_zeros_le (s : ℕ) : ∀ c : ℕ → ℝ, Gr c → (∃ k, c k ≠ 0) → ∀ ε : ℝ, ε ≠ 0 →
    ∀ g : ℕ → ℕ, Monotone g → (∀ k, g k ≤ s) → (∀ k, 0 ≤ ε * (-1) ^ g k * c k) →
    ∀ (T : Finset ℝ) (μ : ℝ → ℕ),
      (∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i < μ x, ∑' k : ℕ, (k : ℝ) ^ i * c k * x ^ k = 0) →
      ∑ x ∈ T, μ x ≤ s := by
  have base : ∀ c : ℕ → ℝ, Gr c → (∃ k, c k ≠ 0) → ∀ ε : ℝ, ε ≠ 0 →
      ∀ g : ℕ → ℕ, (∀ k, g k = 0) → (∀ k, 0 ≤ ε * (-1) ^ g k * c k) →
      ∀ (T : Finset ℝ) (μ : ℝ → ℕ),
        (∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i < μ x, ∑' k : ℕ, (k : ℝ) ^ i * c k * x ^ k = 0) →
        ∑ x ∈ T, μ x = 0 := by
    intro c hG hc ε hε g hg hs T μ hT
    refine sum_eq_zero fun x hx => ?_
    by_contra h0
    refine tsum_ne_zero_of_sign hG hc hε (fun k => by simpa [hg k] using hs k) (hT x hx).1 ?_
    simpa using (hT x hx).2 0 (Nat.pos_of_ne_zero h0)
  induction s with
  | zero =>
    intro c hG hc ε hε g _ hg hs T μ hT
    exact (base c hG hc ε hε g (fun k => Nat.le_zero.1 (hg k)) hs T μ hT).le
  | succ s ih =>
    intro c hG hc ε hε g hmono hg hs T μ hT
    by_cases H : ∃ k, 1 ≤ g k
    swap
    · push Not at H
      exact (base c hG hc ε hε g (fun k => Nat.lt_one_iff.1 (H k)) hs T μ hT).le.trans (Nat.zero_le _)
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
    set T1 := T.filter fun x => 0 < μ x with hT1
    have m1 : ∀ x ∈ T1, x ∈ T ∧ 0 < μ x := fun x hx => mem_filter.1 hx
    have hsum : ∑ x ∈ T, μ x = ∑ x ∈ T1, μ x := by
      rw [hT1, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> omega
    obtain ⟨T', h1, -, h3⟩ := rolle_new (fun x hx => hG.hasDerivAt_rpow t hx) T1 fun x hx => by
      obtain ⟨p1, p2⟩ := m1 x hx
      refine ⟨(hT x p1).1, ?_⟩
      have := (hT x p1).2 0 p2
      simp only [pow_zero, one_mul] at this
      simp only [this, mul_zero]
    have hdis : Disjoint T1 T' := by
      rw [disjoint_left]
      exact fun x hx hx' => (h1 x hx').2.2 hx
    have key := ih _ (hG.mul t) ?_ (-ε) (neg_ne_zero.2 hε) (fun k => g k - 1)
      (fun i j hij => Nat.sub_le_sub_right (hmono hij) 1) (fun k => ?_) (fun k => ?_) (T1 ∪ T')
      (fun x => if x ∈ T1 then μ x - 1 else 1) ?_
    · rw [sum_union hdis, sum_congr rfl fun x hx => ite_eq_left hx,
        sum_congr rfl fun x hx => ite_eq_right (disjoint_right.1 hdis hx), sum_const, smul_eq_mul,
        mul_one] at key
      have h4 : ∑ x ∈ T1, μ x = ∑ x ∈ T1, (μ x - 1) + #T1 := by
        rw [card_eq_sum_ones, ← sum_add_distrib]
        exact sum_congr rfl fun x hx => by have := (m1 x hx).2; omega
      omega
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
      by_cases hx1 : x ∈ T1
      · obtain ⟨p1, p2⟩ := m1 x hx1
        obtain ⟨q1, q2⟩ := hT x p1
        refine ⟨q1, fun i hi => ?_⟩
        rw [ite_eq_left hx1] at hi
        have e1 := q2 (i + 1) (by omega)
        have e2 := q2 i (by omega)
        have s1 := (gr_pow hG (i + 1)).summable q1
        have s2 := ((gr_pow hG i).summable q1).mul_left t
        calc ∑' k : ℕ, (k : ℝ) ^ i * (((k : ℝ) - t) * c k) * x ^ k
            = ∑' k : ℕ, ((k : ℝ) ^ (i + 1) * c k * x ^ k - t * ((k : ℝ) ^ i * c k * x ^ k)) :=
              tsum_congr fun k => by ring
          _ = 0 := by rw [s1.tsum_sub s2, e1, tsum_mul_left, e2, mul_zero, sub_zero]
      · have hx2 := (mem_union.1 hx).resolve_left hx1
        obtain ⟨q1, q2, -⟩ := h1 x hx2
        refine ⟨q1, fun i hi => ?_⟩
        rw [ite_eq_right hx1] at hi
        obtain rfl : i = 0 := by omega
        simp only [pow_zero, one_mul]
        exact (mul_eq_zero.1 q2).resolve_left (Real.rpow_pos_of_pos q1.1 _).ne'

/-! ### The polynomial with given coefficients -/

/-- The polynomial with the coefficients `a`. -/
noncomputable def poly (a : Fin N → ℝ) : Polynomial ℝ :=
  ∑ l : Fin N, Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)

theorem eval_poly (a : Fin N → ℝ) (x : ℝ) : (poly a).eval x = ∑ l : Fin N, a l * x ^ (l : ℕ) := by
  simp [poly, Polynomial.eval_finsetSum]

theorem coeff_poly (a : Fin N → ℝ) (k : ℕ) :
    (poly a).coeff k = if h : k < N then a ⟨k, h⟩ else 0 := by
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  split_ifs with h
  · rw [sum_eq_single ⟨k, h⟩]
    · simp
    · exact fun b _ hb => ite_eq_right fun e => hb (Fin.ext e.symm)
    · simp
  · exact sum_eq_zero fun l _ => ite_eq_right fun e => h (by have := l.2; omega)

theorem poly_ne_zero {a : Fin N → ℝ} (j : Fin N) (h : a j ≠ 0) : poly a ≠ 0 := by
  intro h0
  have h1 := coeff_poly a j
  rw [h0, Polynomial.coeff_zero, dite_eq_left j.2] at h1
  exact h h1.symm

theorem natDegree_poly {a : Fin (n + 1) → ℝ} (h : a (Fin.last n) ≠ 0) : (poly a).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_poly, dite_eq_right (by omega)]
  · rw [coeff_poly, dite_eq_left (Nat.lt_succ_self n)]
    exact h

theorem poly_rev {a : Fin (n + 1) → ℝ} (h : a (Fin.last n) ≠ 0) :
    poly (fun l => a (Fin.rev l)) = (poly a).reverse := by
  ext k
  rw [Polynomial.coeff_reverse, natDegree_poly h, coeff_poly, coeff_poly]
  by_cases hk : k ≤ n
  · rw [Polynomial.revAt_le hk, dite_eq_left (by omega), dite_eq_left (by omega)]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  · have h1 : Polynomial.revAt n k = k := by
      rw [← Polynomial.revAtFun_eq, Polynomial.revAtFun, ite_eq_right hk]
    rw [h1, dite_eq_right (by omega), dite_eq_right (by omega)]

theorem poly_alt (a : Fin (n + 1) → ℝ) : poly (alt a) = (poly a).comp (-Polynomial.X) := by
  simp only [poly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  refine sum_congr rfl fun l _ => ?_
  rw [neg_pow, alt, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
  ring

/-! ### Zeros in `(0, 1)` -/

/-- The number of zeros in `(0, 1)`, with multiplicity. -/
noncomputable def Zm (a : Fin N → ℝ) : ℕ := (poly a).roots.countP (· ∈ Set.Ioo (0 : ℝ) 1)

/-- Multiplying the coefficients of `p / (1 - x) ^ 2` by `k ^ i` lowers the order of a zero by at most `i`. -/
theorem series_poly {c : ℕ → ℝ} (hc : Gr c) {p : Polynomial ℝ}
    (hp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∑' k, c k * x ^ k = p.eval x / (1 - x) ^ 2) {r : ℝ} {m : ℕ}
    (hd : (Polynomial.X - Polynomial.C r) ^ m ∣ p) (i : ℕ) :
    ∃ R : Polynomial ℝ, (Polynomial.X - Polynomial.C r) ^ (m - i) ∣ R ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, (k : ℝ) ^ i * c k * x ^ k = R.eval x / (1 - x) ^ (i + 2) := by
  induction i with
  | zero => exact ⟨p, by simpa using hd, by simpa using hp⟩
  | succ i ih =>
    obtain ⟨R, h1, h2⟩ := ih
    refine ⟨Polynomial.X * (Polynomial.derivative R * (1 - Polynomial.X)
      + Polynomial.C ((i : ℝ) + 2) * R), ?_, fun x hx => ?_⟩
    · have h3 := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd h1
      rw [Nat.sub_sub] at h3
      exact (dvd_add (h3.mul_right _)
        (((pow_dvd_pow _ (by omega)).trans h1).mul_left _)).mul_left _
    · have hx0 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
      have d1 := (gr_pow hc i).hasDerivAt hx
      have d2 := (R.hasDerivAt x).fun_div (((hasDerivAt_id x).const_sub 1).fun_pow (i + 2))
        (pow_ne_zero _ hx0)
      have e := d1.unique (d2.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) h2))
      have e1 : ∑' k : ℕ, (k : ℝ) ^ (i + 1) * c k * x ^ k
          = x * ∑' k : ℕ, (k : ℝ) ^ i * c k * (k * x ^ (k - 1)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rcases k with _ | k
        · simp
        · rw [Nat.add_sub_cancel]; ring
      rw [e1, e]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, id_eq]
      rw [show i + 2 - 1 = i + 1 by omega]
      push_cast
      field_simp
      ring

/-- Descartes' rule with multiplicities, with the signs taken from another sequence `c` without zeros. -/
theorem Zm_le {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) {c : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) {φ : ℕ → ℕ}
    (hφ : Monotone φ) {s : ℕ} (hs : ∀ k, chg c (φ k) ≤ s) (hsg : ∀ k, 0 ≤ c (φ k) * X a k) :
    Zm a ≤ s := by
  classical
  rw [Zm, Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq]
  refine mult_zeros_le s (X a) (gr_pos a) ⟨0, by rwa [X_zero]⟩ (c 0) (hc 0) (fun k => chg c (φ k))
    ((chg_mono c).comp hφ) hs (fun k => ?_) _ _ fun x hx => ?_
  · exact sign_nonneg (chg_sign (n := φ k) (fun i _ => hc i) (φ k) le_rfl) (hsg k)
  · obtain ⟨-, h1⟩ := Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hx)
    refine ⟨h1, fun i hi => ?_⟩
    have hd := (pow_dvd_pow (Polynomial.X - Polynomial.C x)
      ((Multiset.count_le_of_le x (Multiset.filter_le (· ∈ Set.Ioo (0 : ℝ) 1) (poly a).roots)).trans_eq
        (Polynomial.count_roots _))).trans (Polynomial.pow_rootMultiplicity_dvd (poly a) x)
    obtain ⟨R, h2, h3⟩ := series_poly (gr_pos a)
      (fun y hy => (hasSum_pos a hy).tsum_eq.trans (by rw [eval_poly])) hd i
    have h4 : R.eval x = 0 :=
      Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ (Nat.sub_ne_zero_of_lt hi)).trans h2)
    have h5 := h3 x h1
    rw [h4, zero_div] at h5
    exact h5

/-! ### Small moves (as in `Perturb.lean`) -/

/-- Final velocity not `0`. -/
theorem ev_ne {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) (hV : ∑ j, a j ≠ 0) (d : Fin (n + 1) → ℝ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), NoRel (fun j => a j + δ * d j) → Zm a ≤ passages fun j => a j + δ * d j := by
  have hVV := mul_self_pos.2 hV
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < X a (n + m) * ∑ j, a j := by
    obtain ⟨m, hm⟩ := exists_nat_gt (-(X a n * ∑ j, a j) / ((∑ j, a j) * ∑ j, a j))
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hVV] at hm
    rw [X_tail a le_rfl (Nat.le_add_right n m)]
    push_cast
    linarith
  have hK : Tendsto (fun δ : ℝ => (X a (n + m) + δ * X d (n + m)) * ∑ j, a j) (𝓝 0)
      (𝓝 (X a (n + m) * ∑ j, a j)) := Continuous.tendsto' (by fun_prop) 0 _ (by simp)
  filter_upwards [ev_signs a d (n + m), hK.eventually_const_lt hm, ev_pos hV (∑ j, d j)]
    with δ h1 h2 h3 hN
  refine Zm_le h0 (c := X fun j => a j + δ * d j) (fun k => hN.pos_ne_zero (k + 1) (by omega))
    (φ := id) monotone_id (fun k => chg_le _ k) fun k => ?_
  rcases le_total k (n + m) with hk | hk
  · exact h1 k (mem_range.2 (by omega))
  rw [← X_add] at h2
  rw [← sum_move] at h3
  have hk' : (0 : ℝ) ≤ (k : ℝ) - (n + m : ℕ) := sub_nonneg.2 (by exact_mod_cast hk)
  have p1 : 0 < X a k * ∑ j, a j := by
    rw [X_tail a (Nat.le_add_right n m) hk]
    linarith [mul_nonneg hk' hVV.le]
  have p2 : 0 < X (fun j => a j + δ * d j) k * ∑ j, a j := by
    rw [X_tail _ (Nat.le_add_right n m) hk]
    linarith [mul_nonneg hk' h3.le]
  by_contra! h
  have h : X (fun j => a j + δ * d j) k * X a k < 0 := h
  linarith [mul_pos p2 p1, mul_neg_of_neg_of_pos h hVV]

/-- Final velocity `0`: moves to one side give an additional passage. -/
theorem ev_zero {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) (hV : ∑ j, a j = 0) {d : Fin (n + 1) → ℝ}
    (hd : NoRel d) : ∃ q : ℝ, q ≠ 0 ∧ ∀ᶠ δ in 𝓝 (0 : ℝ), NoRel (fun j => a j + δ * d j) →
      Zm a + (if δ * q < 0 then 1 else 0) ≤ passages fun j => a j + δ * d j := by
  classical
  obtain ⟨l, hln, hl0, hl1⟩ : ∃ l ≤ n, X a l ≠ 0 ∧ ∀ k, l < k → k ≤ n → X a k = 0 :=
    ⟨Nat.findGreatest (fun k => X a k ≠ 0) n, Nat.findGreatest_le n,
      Nat.findGreatest_spec (P := fun k => X a k ≠ 0) (Nat.zero_le n) (by rwa [X_zero]),
      fun k h1 h2 => not_not.1 (Nat.findGreatest_is_greatest (P := fun k => X a k ≠ 0) h1 h2)⟩
  have htail : ∀ k, n ≤ k → X a k = X a n := fun k hk => by
    rw [X_tail a le_rfl hk, hV, mul_zero, add_zero]
  have key : ∀ᶠ δ in 𝓝 (0 : ℝ), NoRel (fun j => a j + δ * d j) →
      Zm a ≤ chg (X fun j => a j + δ * d j) l := by
    filter_upwards [ev_signs a d l] with δ h1 hN
    refine Zm_le h0 (c := X fun j => a j + δ * d j) (fun k => hN.pos_ne_zero (k + 1) (by omega))
      (φ := fun k => min k l) (fun i j h => min_le_min_right l h)
      (fun k => chg_mono _ (min_le_right k l)) fun k => ?_
    rcases le_or_gt k l with hk | hk
    · simp only [min_eq_left hk]
      exact h1 k (mem_range.2 (by omega))
    · simp only [min_eq_right hk.le]
      rcases hln.eq_or_lt with h | h
      · have e : X a k = X a l := by rw [htail k (by omega), h]
        rw [e]
        exact h1 l (mem_range.2 (by omega))
      · have e : X a k = 0 := by
          rcases le_total k n with h' | h'
          · exact hl1 k hk h'
          · rw [htail k h']
            exact hl1 n h le_rfl
        rw [e, mul_zero]
  rcases hln.eq_or_lt with h | h
  · have hn0 : X a n ≠ 0 := by rwa [h] at hl0
    refine ⟨X a n * ∑ j, d j, mul_ne_zero hn0 hd.sum_ne_zero, ?_⟩
    filter_upwards [key, ev_pos hn0 (X d n)] with δ h1 h2 hN
    have h3 := h1 hN
    rw [h] at h3
    refine (Nat.add_le_add h3 ?_).trans (chg_add_le _ n le_rfl)
    by_cases h4 : δ * (X a n * ∑ j, d j) < 0
    · have h5 : X (fun j => a j + δ * d j) n * ∑ j, (a j + δ * d j) < 0 := by
        rw [sum_move, hV, zero_add, X_add]
        exact sign_neg h2 (by linarith)
      rw [ite_eq_left h4, ite_eq_left h5]
    · rw [ite_eq_right h4]
      exact Nat.zero_le _
  · have e0 := hl1 (l + 1) (by omega) h
    refine ⟨X a l * X d (l + 1), mul_ne_zero hl0 (hd.pos_ne_zero _ (by omega)), ?_⟩
    filter_upwards [key, ev_pos hl0 (X d l)] with δ h1 h2 hN
    refine le_trans ?_ (chg_le _ (l + 1))
    rw [chg_succ]
    refine Nat.add_le_add (h1 hN) ?_
    by_cases h4 : δ * (X a l * X d (l + 1)) < 0
    · have h5 : X (fun j => a j + δ * d j) l * X (fun j => a j + δ * d j) (l + 1) < 0 := by
        rw [X_add, X_add, e0, zero_add]
        exact sign_neg h2 (by linarith)
      rw [ite_eq_left h4, ite_eq_left h5]
    · rw [ite_eq_right h4]
      exact Nat.zero_le _

/-- A small move and its opposite. -/
theorem ev_two {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) {d : Fin (n + 1) → ℝ} (hd : NoRel d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), NoRel (fun j => a j + δ * d j) → NoRel (fun j => a j + -δ * d j) →
      2 * Zm a + (if ∑ j, a j = 0 then 1 else 0)
        ≤ passages (fun j => a j + δ * d j) + passages fun j => a j + -δ * d j := by
  have hn : Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  by_cases hV : ∑ j, a j = 0
  · obtain ⟨q, hq, hE⟩ := ev_zero h0 hV hd
    have a1 := hE.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have a2 := (hn.eventually hE).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [a1, a2, self_mem_nhdsWithin] with δ c1 c2 hδ n1 n2
    have hδ : 0 < δ := hδ
    have c1 := c1 n1
    have c2 := c2 n2
    rw [ite_eq_left hV]
    rcases lt_or_gt_of_ne hq with h | h
    · rw [ite_eq_left (mul_neg_of_pos_of_neg hδ h)] at c1
      have := (Nat.le_add_right _ _).trans c2
      omega
    · rw [ite_eq_left (mul_neg_of_neg_of_pos (neg_lt_zero.2 hδ) h)] at c2
      have := (Nat.le_add_right _ _).trans c1
      omega
  · have hE := ev_ne h0 hV d
    have a1 := hE.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have a2 := (hn.eventually hE).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [a1, a2] with δ c1 c2 n1 n2
    have c1 := c1 n1
    have c2 := c2 n2
    rw [ite_eq_right hV]
    omega

/-- A bound for the mean number of passages for generic magnitudes near `1` bounds the zeros in `(0, 1)`
with multiplicity, together with half of the probability that `1` is a zero. -/
theorem sum_Zm_le (n : ℕ) {C η : ℝ} (hη : 0 < η)
    (h : ∀ b : Fin (n + 1) → ℝ, Generic b → (∀ j, |b j - 1| < η) → meanPass b ≤ C) :
    ((∑ e : Fin (n + 1) → Bool, (2 * Zm (fun j => sg (e j)) + if ∑ j, sg (e j) = 0 then 1 else 0) : ℕ) : ℝ)
      ≤ 2 ^ (n + 1) * (2 * C) := by
  obtain ⟨g, hg⟩ := exists_direction (n + 1)
  have hg' : NoRel g := hg
  obtain ⟨δ, hδ, hgen⟩ := exists_moves (b := fun _ => (1 : ℝ)) (fun _ => one_pos) hg
  have hev := eventually_all.2 fun π : Equiv.Perm (Fin (n + 1)) =>
    eventually_all.2 fun e : Fin (n + 1) → Bool =>
      ev_two (a := fun j => sg (e j)) (sg_ne _) (noRel_sg hg' e π)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, |t * g j| < η := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.2 fun j => ?_)
    have ht : Tendsto (fun t : ℝ => |t * g j|) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    exact ht.eventually_lt_const hη
  obtain ⟨m, h1, h2⟩ := (hδ.eventually (hev.and hnear)).exists
  obtain ⟨g1, g2⟩ := hgen m
  generalize δ m = t at *
  have c1 := h _ g1 fun j => by rw [add_sub_cancel_left]; exact h2 j
  have c2 := h _ g2 fun j => by rw [add_sub_cancel_left, neg_mul, abs_neg]; exact h2 j
  have key : ∀ (π : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → Bool),
      2 * Zm (fun j => sg (e j)) + (if ∑ j, sg (e j) = 0 then 1 else 0)
        ≤ passages (fun j => sg (e j) * (1 + t * g (π j)))
          + passages (fun j => sg (e j) * (1 + -t * g (π j))) := by
    intro π e
    have e1 : ∀ s : ℝ, (fun j => sg (e j) * (1 + s * g (π j)))
        = fun j => sg (e j) + s * (sg (e j) * g (π j)) := fun s => funext fun j => by ring
    have n1 := noRel_sg (b := fun j => 1 + t * g j) g1.2 e π
    have n2 := noRel_sg (b := fun j => 1 + -t * g j) g2.2 e π
    simp only [e1] at n1 n2 ⊢
    exact h1 π e n1 n2
  set S : ℕ := ∑ e : Fin (n + 1) → Bool,
    (2 * Zm (fun j => sg (e j)) + if ∑ j, sg (e j) = 0 then 1 else 0) with hS
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
  have h6 : ((n + 1).factorial : ℝ) * S ≤ (n + 1).factorial * (2 ^ (n + 1) *
      (meanPass (fun j => 1 + t * g j) + meanPass fun j => 1 + -t * g j)) := by
    rw [← mul_assoc, mul_add, Increment.meanPass_eq, Increment.meanPass_eq, ← sum_add_distrib]
    calc ((n + 1).factorial : ℝ) * S = ∑ _π : Equiv.Perm (Fin (n + 1)), (S : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun π _ => by
          rw [← sum_add_distrib]
          exact_mod_cast sum_le_sum fun e _ => key π e
  exact (le_of_mul_le_mul_left h6 hf).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-! ### All real zeros -/

theorem dvd_reverse {x : ℝ} (hx : x ≠ 0) (m : ℕ) : (Polynomial.X - Polynomial.C x⁻¹) ^ m ∣
    ((Polynomial.X - Polynomial.C x) ^ m).reverse := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Polynomial.reverse_mul_of_domain]
    refine mul_dvd_mul ih (Polynomial.dvd_iff_isRoot.2 ?_)
    let _ := invertibleOfNonzero hx
    have h := (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id ℝ) x
      (Polynomial.X - Polynomial.C x)).2 (by simp)
    rwa [invOf_eq_inv] at h

theorem count_le_reverse {p : Polynomial ℝ} (hp : p ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    p.roots.count x ≤ p.reverse.roots.count x⁻¹ := by
  rw [Polynomial.count_roots, Polynomial.count_roots,
    Polynomial.le_rootMultiplicity_iff (by simpa using hp)]
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p x
  have h := congrArg Polynomial.reverse hq
  rw [Polynomial.reverse_mul_of_domain] at h
  exact (dvd_reverse hx _).trans (Dvd.intro _ h.symm)

theorem countP_Ioi_le {a : Fin (n + 1) → ℝ} (h1 : a (Fin.last n) ≠ 0) :
    (poly a).roots.countP (· ∈ Set.Ioi (1 : ℝ)) ≤ Zm fun l => a (Fin.rev l) := by
  classical
  rw [Zm, poly_rev h1, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
    ← Multiset.card_map (fun x : ℝ => x⁻¹)]
  refine Multiset.card_le_card (Multiset.le_iff_count.2 fun y => ?_)
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, y = x⁻¹ := ⟨y⁻¹, (inv_inv y).symm⟩
  rw [Multiset.count_map_eq_count' (fun x : ℝ => x⁻¹) _ inv_injective]
  by_cases hx : x ∈ Set.Ioi (1 : ℝ)
  · have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := one_pos.trans hx1
    rw [Multiset.count_filter_of_pos hx,
      Multiset.count_filter_of_pos ⟨inv_pos.mpr hx0, inv_lt_one_of_one_lt₀ hx1⟩]
    exact count_le_reverse (poly_ne_zero _ h1) hx0.ne'
  · rw [Multiset.count_eq_zero_of_notMem fun hh => hx (Multiset.mem_filter.1 hh).2]
    exact Nat.zero_le _

theorem card_split (R : Multiset ℝ) (h : ∀ x ∈ R, x ≠ 0) :
    R.card ≤ R.countP (· ∈ Set.Ioo (0 : ℝ) 1) + R.countP (· ∈ Set.Ioi (1 : ℝ))
      + (R.map fun x => -x).countP (· ∈ Set.Ioo (0 : ℝ) 1)
      + (R.map fun x => -x).countP (· ∈ Set.Ioi (1 : ℝ))
      + R.countP (· = 1) + (R.map fun x => -x).countP (· = 1) := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    have h1 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have h2 := h x (Multiset.mem_cons_self x R)
    have h3 : 1 ≤ (if x ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0) + (if x ∈ Set.Ioi (1 : ℝ) then 1 else 0)
        + (if -x ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0) + (if -x ∈ Set.Ioi (1 : ℝ) then 1 else 0)
        + (if x = 1 then 1 else 0) + (if -x = 1 then 1 else 0) := by
      rcases lt_or_gt_of_ne h2 with h | h
      · rcases lt_trichotomy (-x) 1 with h' | h' | h'
        · rw [ite_eq_left (show -x ∈ Set.Ioo (0 : ℝ) 1 from ⟨neg_pos.2 h, h'⟩)]; omega
        · rw [ite_eq_left h']; omega
        · rw [ite_eq_left (show -x ∈ Set.Ioi (1 : ℝ) from h')]; omega
      · rcases lt_trichotomy x 1 with h' | h' | h'
        · rw [ite_eq_left (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨h, h'⟩)]; omega
        · rw [ite_eq_left h']; omega
        · rw [ite_eq_left (show x ∈ Set.Ioi (1 : ℝ) from h')]; omega
    simp only [Multiset.map_cons, Multiset.countP_cons, Multiset.card_cons]
    omega

/-- The multiplicity of the zero `1`. -/
noncomputable def mu (a : Fin N → ℝ) : ℕ := (poly a).roots.countP (· = 1)

theorem mu_dvd (a : Fin N → ℝ) : (Polynomial.X - Polynomial.C 1) ^ mu a ∣ poly a := by
  classical
  have h : mu a = (poly a).rootMultiplicity 1 := by
    rw [← Polynomial.count_roots, mu, Multiset.count]
    exact Multiset.countP_congr rfl fun x _ => by simp [eq_comm]
  rw [h]
  exact Polynomial.pow_rootMultiplicity_dvd _ _

theorem card_roots_le {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) (hl : a (Fin.last n) ≠ 0) :
    (poly a).roots.card ≤ Zm a + Zm (fun l => a (Fin.rev l)) + Zm (alt a)
      + Zm (fun l => alt a (Fin.rev l)) + mu a + mu (alt a) := by
  have h2 := countP_Ioi_le hl
  have h4 := countP_Ioi_le (a := alt a) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hl)
  have h := card_split (poly a).roots fun x hx hx0 => by
    have h5 := Polynomial.isRoot_of_mem_roots hx
    rw [hx0, Polynomial.IsRoot.def, eval_poly, Fin.sum_univ_succ] at h5
    exact h0 (by simpa using h5)
  rw [← Polynomial.roots_comp_neg_X, ← poly_alt] at h
  unfold Zm mu at *
  omega

/-! ### The multiplicity of the zero `1` -/

theorem moment_dvd {a : Fin N → ℝ} {m : ℕ} (hd : (Polynomial.X - Polynomial.C 1) ^ m ∣ poly a) (i : ℕ) :
    (Polynomial.X - Polynomial.C 1) ^ (m - i) ∣ poly fun j => a j * ((j : ℕ) : ℝ) ^ i := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    have e : poly (fun j : Fin N => a j * ((j : ℕ) : ℝ) ^ (i + 1))
        = Polynomial.X * Polynomial.derivative (poly fun j => a j * ((j : ℕ) : ℝ) ^ i) := by
      simp only [poly, Polynomial.derivative_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Polynomial.derivative_C_mul_X_pow]
      generalize a j = u
      generalize (j : ℕ) = k
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ _ i, ← mul_assoc]
        ring
    rw [e, ← Nat.sub_sub]
    exact (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd ih).mul_left _

/-- A zero of order `m` at `1` makes the moments of the coefficients below `m` vanish. -/
theorem moment_zero {a : Fin N → ℝ} {m : ℕ} (hd : (Polynomial.X - Polynomial.C 1) ^ m ∣ poly a) {i : ℕ}
    (hi : i < m) : ∑ j, a j * ((j : ℕ) : ℝ) ^ i = 0 := by
  have h := Polynomial.dvd_iff_isRoot.1
    ((dvd_pow_self _ (Nat.sub_ne_zero_of_lt hi)).trans (moment_dvd hd i))
  rw [Polynomial.IsRoot.def, eval_poly] at h
  simpa using h

theorem newton {σ : Type*} [Fintype σ] (f : σ → ℝ) (k : ℕ) :
    (k : ℝ) * (univ.val.map f).esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * (univ.val.map f).esymm a.1 * ∑ i, f i ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum σ ℝ k)
  simpa only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, MvPolynomial.psum,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] using h

/-- Equal power sums determine a multiset. -/
theorem eq_of_pow_sums {σ τ : Type*} [Fintype σ] [Fintype τ] (f : σ → ℝ) (g : τ → ℝ) {h : ℕ}
    (hσ : Fintype.card σ = h) (hτ : Fintype.card τ = h) (hp : ∀ i ≤ h, ∑ s, f s ^ i = ∑ t, g t ^ i) :
    univ.val.map f = univ.val.map g := by
  have key : ∀ k ≤ h, (univ.val.map f).esymm k = (univ.val.map g).esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · have hk1 : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
        refine mul_left_cancel₀ hk1 ?_
        rw [newton f, newton g]
        congr 1
        refine sum_congr rfl fun a ha => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 ha
        have h3 := mem_antidiagonal.1 h1
        rw [ih a.1 h2 (by omega), hp a.2 (by omega)]
  have cf : Multiset.card (univ.val.map f) = h := by simpa using hσ
  have cg : Multiset.card (univ.val.map g) = h := by simpa using hτ
  rw [← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map f),
    ← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map g),
    Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, cf, cg]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [key j (by have := mem_range.1 hj; omega)]

/-- With `2 h` signs the zero `1` has at most the multiplicity `h`. -/
theorem mu_le {h : ℕ} (hh : 1 ≤ h) (e : Fin (2 * h) → Bool) : mu (fun j => sg (e j)) ≤ h := by
  by_contra! hc
  have hd := mu_dvd fun j => sg (e j)
  set A := univ.filter fun j => e j = true with hA
  set B := univ.filter fun j => ¬ e j = true with hB
  have h1 : ∀ i ≤ h, ∑ j ∈ A, ((j : ℕ) : ℝ) ^ i = ∑ j ∈ B, ((j : ℕ) : ℝ) ^ i := by
    intro i hi
    rw [← sub_eq_zero, ← moment_zero hd (lt_of_le_of_lt hi hc), hA, hB, sum_filter, sum_filter,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases e j <;> simp [sg]
  have h2 : #A = #B := by
    have := h1 0 (Nat.zero_le _)
    simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have h3 : #A + #B = 2 * h := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * h)))) fun j => e j = true
    rwa [card_univ, Fintype.card_fin] at this
  have h4 := eq_of_pow_sums (fun j : A => (((j : Fin (2 * h)) : ℕ) : ℝ))
    (fun j : B => (((j : Fin (2 * h)) : ℕ) : ℝ)) (h := h) (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega) fun i hi => by
      have := h1 i hi
      rwa [← sum_coe_sort A, ← sum_coe_sort B] at this
  obtain ⟨j, hj⟩ : A.Nonempty := card_pos.1 (by omega)
  have h5 : ((j : ℕ) : ℝ) ∈ univ.val.map (fun j : A => (((j : Fin (2 * h)) : ℕ) : ℝ)) :=
    Multiset.mem_map.2 ⟨⟨j, hj⟩, mem_univ_val _, rfl⟩
  rw [h4] at h5
  obtain ⟨⟨k, hk⟩, -, h6⟩ := Multiset.mem_map.1 h5
  have h7 : k = j := Fin.ext (by exact_mod_cast h6)
  rw [h7] at hk
  exact (mem_filter.1 hk).2 (mem_filter.1 hj).2

theorem sz_cast (e : Bool) : ((sz e : ℤ) : ℝ) = sg e := by cases e <;> simp [sz, sg]

theorem tot_eq_zero {e : Fin N → Bool} (h : 1 ≤ mu fun j => sg (e j)) : tot e = 0 := by
  have h1 := moment_zero (mu_dvd fun j => sg (e j)) h
  simp only [pow_zero, mul_one, ← sz_cast] at h1
  exact_mod_cast h1

theorem mom_eq_zero {e : Fin N → Bool} (h : 2 ≤ mu fun j => sg (e j)) : mom e = 0 := by
  have h0 := tot_eq_zero (e := e) (by omega)
  have h1 := moment_zero (mu_dvd fun j => sg (e j)) h
  simp only [pow_one, ← sz_cast] at h1
  have h2 : ∑ j, sz (e j) * ((j : ℕ) : ℤ) = 0 := by exact_mod_cast h1
  have h3 : mom e = 2 * ∑ j, sz (e j) * ((j : ℕ) : ℤ) + (1 - N) * tot e := by
    unfold mom tot
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h3, h2, h0]
  simp

theorem mu_odd {h : ℕ} (e : Fin (2 * h + 1) → Bool) : mu (fun j => sg (e j)) = 0 := by
  by_contra h0
  have h1 := tot_eq_zero (e := e) (Nat.pos_of_ne_zero h0)
  unfold tot at h1
  rw [sum_sz, card_univ, Fintype.card_fin] at h1
  push_cast at h1
  omega

theorem sum_mu_le {h : ℕ} (hh : 1 ≤ h) :
    ∑ e : Fin (2 * h) → Bool, (mu (fun j => sg (e j)) - 1) ≤ (h - 1) * cntZero (2 * h) := by
  unfold cntZero
  rw [card_filter, mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases h2 : 2 ≤ mu fun j => sg (e j)
  · rw [ite_eq_left ⟨tot_eq_zero (by omega), mom_eq_zero h2⟩, mul_one]
    exact Nat.sub_le_sub_right (mu_le hh e) 1
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact Nat.zero_le _

/-! ### The slack in the sum of the increments -/

/-- Upper bounds for `1000 * U m`, exact for `m = 3` and `m = 5`. -/
def tab2 (m : ℕ) : ℕ := if m = 3 then 1500 else if m = 5 then 1125 else tab m

lemma cntOne_three : cntOne 3 ≤ 3 := by decide +kernel

lemma cntOne_five : cntOne 5 ≤ 6 := by decide +kernel

lemma U_le_tab2 {m : ℕ} (h1 : 1 ≤ m) (h2 : m < 160) : U m ≤ tab2 m / 1000 := by
  unfold tab2
  split_ifs with h3 h5
  · subst h3
    have : (cntOne 3 : ℝ) ≤ 3 := by exact_mod_cast cntOne_three
    unfold U
    rw [ite_eq_right (by decide)]
    norm_num
    linarith
  · subst h5
    have : (cntOne 5 : ℝ) ≤ 6 := by exact_mod_cast cntOne_five
    unfold U
    rw [ite_eq_right (by decide)]
    norm_num
    linarith
  · exact U_le_tab h1 h2

/-- Lower bounds for the partial sums `D`, times `10 ^ 9`. -/
def T2 (n : ℕ) : ℤ := sumTo (fun i => (1000 - (tab2 (i + 1) : ℤ)) * 1000000 / ((i : ℤ) + 2)) n

lemma T2_ge : ∀ q < 40, q ≠ 0 →
    ((2 * q - 1 : ℕ) : ℤ) * ch (4 * q) (2 * q) * 1000000000 ≤ T2 (4 * q - 1) * (2 * q * 2 ^ (4 * q)) := by
  decide +kernel

lemma T2_end : 100000000 ≤ T2 159 := by decide +kernel

lemma T2_le {n : ℕ} (hn : n < 160) : (T2 n : ℝ) / 1000000000 ≤ D n := by
  rw [T2, sumTo_eq, D, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h1 := U_le_tab2 (show 1 ≤ i + 1 by omega) (by omega)
  have h2 : ((((1000 - (tab2 (i + 1) : ℤ)) * 1000000 / ((i : ℤ) + 2) : ℤ)) : ℝ) * ((i : ℝ) + 2) ≤
      (1000 - (tab2 (i + 1) : ℝ)) * 1000000 := by
    exact_mod_cast Int.ediv_mul_le ((1000 - (tab2 (i + 1) : ℤ)) * 1000000) (show (i : ℤ) + 2 ≠ 0 by omega)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- One block of four does not lower the partial sums. -/
lemma block_mono {q : ℕ} (hq : 40 ≤ q) : D (4 * q - 1) ≤ D (4 * q + 3) := by
  have hq' : (40 : ℝ) ≤ q := by exact_mod_cast hq
  have u0 := U_four_le hq
  have u1 : U (4 * q + 1) ≤ 192 / 100 := by
    have := U_odd_le (show 80 ≤ 2 * q by omega)
    rwa [show 2 * (2 * q) + 1 = 4 * q + 1 by ring] at this
  have u2 := U_two q
  have u3 : U (4 * q + 3) ≤ 192 / 100 := by
    have := U_odd_le (show 80 ≤ 2 * q + 1 by omega)
    rwa [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring] at this
  have d0 := D_succ (4 * q - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ 4 * q by omega), Nat.cast_sub (show 1 ≤ 4 * q by omega)] at d0
  have d1 := D_succ (4 * q)
  have d2 := D_succ (4 * q + 1)
  have d3 := D_succ (4 * q + 2)
  simp only [add_assoc, Nat.reduceAdd] at d1 d2 d3
  push_cast at d0 d1 d2 d3
  rw [u2] at d2
  set K : ℝ := 4 * q + 1 with hK
  have hK' : 161 ≤ K := by linarith
  rw [show (4 * (q : ℝ) - 1 + 2) = K by ring] at d0
  rw [show (4 * (q : ℝ) + 2) = K + 1 by ring] at d1
  rw [show (4 * (q : ℝ) + 2 + 2) = K + 3 by ring] at d3
  have a0 : 87 / 100 / K ≤ (1 - U (4 * q)) / K := by gcongr; linarith
  have a1 : -(92 / 100) / (K + 1) ≤ (1 - U (4 * q + 1)) / (K + 1) := by gcongr; linarith
  have a3 : -(92 / 100) / (K + 3) ≤ (1 - U (4 * q + 3)) / (K + 3) := by gcongr; linarith
  have b0 : 87 / 100 / (K + 1) ≤ 87 / 100 / K := by gcongr; linarith
  have b1 : -(5 / 100) / (K + 1) = 87 / 100 / (K + 1) + -(92 / 100) / (K + 1) := by ring
  have b2 : 1 / (K + 3) ≤ (1 - 0) / (K + 2) := by rw [sub_zero]; gcongr; linarith
  have b3 : 8 / 100 / (K + 3) = 1 / (K + 3) + -(92 / 100) / (K + 3) := by ring
  have b4 : 5 / 100 / (K + 1) ≤ 8 / 100 / (K + 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have b6 : -(5 / 100) / (K + 1) = -(5 / 100 / (K + 1)) := neg_div _ _
  linarith

lemma D_big (r : ℕ) : 1 / 10 ≤ D (4 * (40 + r) - 1) := by
  induction r with
  | zero =>
    have h1 := T2_le (show 159 < 160 by norm_num)
    have h2 : (100000000 : ℝ) ≤ T2 159 := by exact_mod_cast T2_end
    have h3 : 4 * (40 + 0) - 1 = 159 := rfl
    rw [h3]
    linarith
  | succ r ih =>
    have := block_mono (show 40 ≤ 40 + r by omega)
    rw [show 4 * (40 + (r + 1)) - 1 = 4 * (40 + r) + 3 by omega]
    exact ih.trans this

/-- The slack pays for the multiplicity of the zero `1`. -/
lemma D_ge {q : ℕ} (hq : 1 ≤ q) :
    ((2 * q - 1 : ℕ) : ℝ) / (2 * q) * c (2 * (2 * q)) ≤ D (4 * q - 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rcases lt_or_ge q 40 with h | h
  · have h1 := T2_ge q h (by omega)
    rw [ch_eq] at h1
    have h2 : (((2 * q - 1 : ℕ) : ℕ) : ℝ) * (4 * q).choose (2 * q) * 1000000000
        ≤ T2 (4 * q - 1) * (2 * q * 2 ^ (4 * q)) := by exact_mod_cast h1
    refine le_trans ?_ (T2_le (show 4 * q - 1 < 160 by omega))
    rw [c, show 2 * (2 * q) = 4 * q by ring, show 4 * q / 2 = 2 * q by omega, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    exact h2
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    refine le_trans ?_ (D_big r)
    have h1 : c (2 * (2 * (40 + r))) ≤ 1 / 10 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      refine (c_even_sq _).trans ?_
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      push_cast
      rw [div_le_iff₀ (by positivity)]
      norm_num
      linarith
    have h2 : ((2 * (40 + r) - 1 : ℕ) : ℝ) / (2 * ((40 + r : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 2 * (40 + r) - 1 ≤ 2 * (40 + r) := Nat.sub_le _ _
      exact_mod_cast this
    exact (mul_le_of_le_one_left (c_nonneg _) h2).trans h1

/-- The mean of `(μ - 1)⁺` for the multiplicity `μ` of the zero `1`. -/
theorem mean_mu_le (hN : 1 ≤ N) :
    ((∑ e : Fin N → Bool, (mu (fun j => sg (e j)) - 1) : ℕ) : ℝ) ≤ 2 ^ N * D (N - 1) := by
  rcases Nat.even_or_odd' N with ⟨h, rfl | rfl⟩
  · have hh : 1 ≤ h := by omega
    have h1 := sum_mu_le hh
    rcases Nat.even_or_odd' h with ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by omega
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have h2 := D_ge hq
      have h3 : ((2 * q : ℕ) : ℝ) * cntZero (2 * (2 * q)) ≤ (2 * (2 * q)).choose (2 * q) := by
        exact_mod_cast cntZero_mul_le (2 * q)
      rw [show 2 * (2 * q) - 1 = 4 * q - 1 by omega]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 : ((∑ e : Fin (2 * (2 * q)) → Bool, (mu (fun j => sg (e j)) - 1) : ℕ) : ℝ)
          ≤ ((2 * q - 1 : ℕ) : ℝ) * cntZero (2 * (2 * q)) := by exact_mod_cast h1
      refine h4.trans ?_
      have h5 : (2 : ℝ) ^ (2 * (2 * q)) * (((2 * q - 1 : ℕ) : ℝ) / (2 * q) * c (2 * (2 * q)))
          = ((2 * q - 1 : ℕ) : ℝ) * (((2 * (2 * q)).choose (2 * q) : ℝ) / (2 * q)) := by
        rw [c, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        field_simp
      rw [h5]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      push_cast at h3
      linarith
    · rw [cntZero_odd (by simp), mul_zero] at h1
      rw [Nat.le_zero.1 h1, Nat.cast_zero]
      exact mul_nonneg (by positivity) (D_nonneg _)
  · rw [sum_eq_zero fun e _ => by rw [mu_odd e, Nat.zero_sub], Nat.cast_zero]
    exact mul_nonneg (by positivity) (D_nonneg _)

lemma D_eq (n : ℕ) : ∑ s ∈ range n, 1 / ((s : ℝ) + 2) - ∑ m ∈ Icc 1 n, U m / (m + 1) = D n := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), D_succ, ← ih]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    ring

/-! ### Averaging -/

theorem mu_le_add (a : Fin N → ℝ) : mu a ≤ (if ∑ j, a j = 0 then 1 else 0) + (mu a - 1) := by
  by_cases h : 1 ≤ mu a
  · have h1 := moment_zero (mu_dvd a) h
    simp only [pow_zero, mul_one] at h1
    rw [ite_eq_left h1]
    omega
  · omega

theorem roots_sum_le (n : ℕ) :
    ∑ e : Fin (n + 1) → Bool, (poly fun j => sg (e j)).roots.card
      ≤ 2 * ∑ e : Fin (n + 1) → Bool,
          (2 * Zm (fun j => sg (e j)) + if ∑ j, sg (e j) = 0 then 1 else 0)
        + 2 * ∑ e : Fin (n + 1) → Bool, (mu (fun j => sg (e j)) - 1) := by
  have h := sum_le_sum fun (e : Fin (n + 1) → Bool) (_ : e ∈ univ) =>
    card_roots_le (a := fun j => sg (e j)) (sg_ne _) (sg_ne _)
  have h' := sum_le_sum fun (e : Fin (n + 1) → Bool) (_ : e ∈ univ) => mu_le_add fun j => sg (e j)
  have r1 := sum_rev (n := n) Zm
  have r2 := sum_alt (n := n) Zm
  have r3 : ∑ e : Fin (n + 1) → Bool, Zm (fun l => alt (fun j => sg (e j)) (Fin.rev l))
      = ∑ e : Fin (n + 1) → Bool, Zm (fun l => sg (e (Fin.rev l))) :=
    sum_alt (fun a => Zm fun l => a (Fin.rev l))
  have r4 := sum_alt (n := n) mu
  simp only [sum_add_distrib] at h h'
  rw [r4, r3, r2, r1] at h
  simp only [sum_add_distrib, ← mul_sum]
  omega

end Shepp.Signs.Mult

namespace Shepp

open Signs Signs.Mult

/-- **Random signs, with multiplicity.** For coefficients `±1`, independent and fair, the mean number of real
zeros of a polynomial of degree `n`, counted with multiplicity, is at most `2 (1/2 + 1/3 + … + 1/(n+1))`. -/
theorem signs_mean_roots_le (n : ℕ) :
    (∑ e : Fin (n + 1) → Bool, ((∑ l : Fin (n + 1),
        Polynomial.C (sg (e l)) * Polynomial.X ^ (l : ℕ)).roots.card : ℝ)) / 2 ^ (n + 1)
      ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) := by
  have h0 : ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1 = ∑ s ∈ range n, 1 / ((s : ℝ) + 2) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
    refine sum_congr rfl fun s _ => ?_
    push_cast
    ring
  rw [h0]
  have h1 := sum_Zm_le n (η := 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) (by positivity)
    (C := (∑ m ∈ Icc 1 n, U m / (m + 1)) / 2) fun b hb hnear => by
      have h1 := meanPass_near le_rfl hb hnear
      linarith
  have h2 := mean_mu_le (N := n + 1) (by omega)
  rw [Nat.add_sub_cancel, ← D_eq] at h2
  have h3 := (Nat.cast_le (α := ℝ)).2 (roots_sum_le n)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h3
  rw [div_le_iff₀ (by positivity)]
  refine h3.trans ?_
  linarith

end Shepp

