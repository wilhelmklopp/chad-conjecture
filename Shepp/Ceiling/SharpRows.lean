import Shepp.Ceiling.SharpSmall
import Shepp.Ceiling.SharpLevels

/-!
# Rows of the table: what a row claims, and why a checked row is true

All conditions are inequalities between rational numbers.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

/-! ### The induction, one more kick at a time -/

/-- The bound for `k` magnitudes with the constant `C`. -/
def Bd (k : ℕ) (C : ℝ) : Prop := ∀ b : Fin k → ℝ, Generic b →
  2 * meanPass b ≤ ∑ s ∈ range k, 1 / ((s : ℝ) + 1) - 1 + 2 * exceed b + C

/-- The same without the passages after time one. -/
def Bd0 (k : ℕ) (C : ℝ) : Prop := ∀ b : Fin k → ℝ, Generic b →
  2 * meanPass b ≤ ∑ s ∈ range k, 1 / ((s : ℝ) + 1) - 1 + C

theorem Bd0.bd {k : ℕ} {C : ℝ} (h : Bd0 k C) : Bd k C := fun b hb => by
  have := h b hb; have := exceed_nonneg b; linarith

theorem Bd.mono {k : ℕ} {C C' : ℝ} (h : Bd k C) (hC : C ≤ C') : Bd k C' := fun b hb =>
  (h b hb).trans (by linarith)

theorem Bd.step (hm : 1 ≤ m) {C E : ℝ} (h : Bd m C)
    (hE : ∀ b : Fin (m + 1) → ℝ, Generic b → Fd b ≤ Fc b + E) : Bd (m + 1) (C + E / ((m : ℝ) + 1)) := by
  intro b hb
  have h1 := meanPass_step hm b hb (A := ∑ s ∈ range m, 1 / ((s : ℝ) + 1) - 1 + C) (G := E)
    (fun i => (h (others b i) (generic_others hb i)).trans (le_of_eq (by ring))) (hE b hb)
  rw [sum_range_succ]
  linarith

theorem Bd0.step (hm : 1 ≤ m) {C f : ℝ} (h : Bd0 m C)
    (hf : ∀ b : Fin (m + 1) → ℝ, Generic b → Fd b ≤ 1 + f) : Bd0 (m + 1) (C + f / ((m : ℝ) + 1)) := by
  intro b hb
  have h1 := meanPass_succ hm b hb
  have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) =>
    h (others b i) (generic_others hb i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h5
  push_cast at h5
  have h6 := hf b hb
  rw [sum_range_succ]
  set P := meanPass b
  set Q := ∑ i, meanPass (others b i)
  set H := ∑ s ∈ range m, 1 / ((s : ℝ) + 1)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (m : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hk] at h1 h5 ⊢
  have hk2 : 0 < k := by rw [hk]; positivity
  have hP : 2 * P * k = 2 * Q + Fd b := by rw [h1]; field_simp
  refine le_of_mul_le_mul_right (a := k) ?_ hk2
  have e : (H + 1 / k - 1 + (C + f / k)) * k = k * (H - 1 + C) + 1 + f := by field_simp; ring
  rw [e, hP]
  linarith

theorem harmonic_piece {a : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    ∑ s ∈ range j, 1 / (((a + s : ℕ) : ℝ) + 1) ≤ Real.log (((a + j : ℕ) : ℝ) / a) := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  induction j with
  | zero => simp [hA.ne']
  | succ j ih =>
    rw [sum_range_succ]
    have hB : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by push_cast; positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (x := (((a + j : ℕ) : ℝ) + 1) / ((a + j : ℕ) : ℝ))
      (by positivity)
    have e1 : 1 - ((((a + j : ℕ) : ℝ) + 1) / ((a + j : ℕ) : ℝ))⁻¹ = 1 / (((a + j : ℕ) : ℝ) + 1) := by
      field_simp; ring
    have e2 : ((a + (j + 1) : ℕ) : ℝ) / a
        = ((a + j : ℕ) : ℝ) / a * ((((a + j : ℕ) : ℝ) + 1) / ((a + j : ℕ) : ℝ)) := by
      field_simp; push_cast; ring
    rw [e2, Real.log_mul (by positivity) (by positivity)]
    rw [e1] at h1
    linarith

theorem harmonic_block {a c j : ℕ} (ha : 1 ≤ a) (hj : a + j ≤ c) :
    ∑ s ∈ range j, 1 / (((a + s : ℕ) : ℝ) + 1) ≤ ((c : ℝ) / a - a / c) / 2 := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hC : (a : ℝ) ≤ c := by exact_mod_cast (by omega : a ≤ c)
  have hC0 : (0 : ℝ) < c := by linarith
  refine (harmonic_piece ha j).trans ?_
  have h1 : Real.log (((a + j : ℕ) : ℝ) / a) ≤ Real.log ((c : ℝ) / a) := by
    refine Real.log_le_log (by push_cast; positivity) ?_
    gcongr
  refine h1.trans ?_
  have h2 : 0 ≤ Real.log ((c : ℝ) / a) := Real.log_nonneg (by rw [le_div_iff₀ hA]; linarith)
  have h3 := Real.self_le_sinh_iff.2 h2
  rw [Real.sinh_log (by positivity), inv_div] at h3
  exact h3

/-- A block of steps with the same error. -/
theorem Bd.block {a c : ℕ} (ha : 1 ≤ a) {C E : ℝ} (hE0 : 0 ≤ E) (h : Bd a C)
    (hE : ∀ m, a ≤ m → m < c → ∀ b : Fin (m + 1) → ℝ, Generic b → Fd b ≤ Fc b + E) (k : ℕ)
    (hk : a ≤ k) (hkc : k ≤ c) : Bd k (C + E * (((c : ℝ) / a - a / c) / 2)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = a + j := ⟨k - a, by omega⟩
  have key : ∀ j, a + j ≤ c → Bd (a + j) (C + E * ∑ s ∈ range j, 1 / (((a + s : ℕ) : ℝ) + 1)) := by
    intro j
    induction j with
    | zero => intro _; simpa using h
    | succ j ih =>
      intro hj
      have h1 := (ih (by omega)).step (by omega) (hE (a + j) (by omega) (by omega))
      refine Bd.mono h1 (le_of_eq ?_)
      rw [sum_range_succ]; ring
  refine Bd.mono (key j hkc) ?_
  have := mul_le_mul_of_nonneg_left (harmonic_block ha hkc) hE0
  linarith

/-! ### Rows for a comparison with `Fc` -/

/-- The parameters of a row for `m₀ ≤ m ≤ m₁`. -/
structure Row where
  m0 : ℕ
  m1 : ℕ
  weighted : Bool
  t : ℚ
  s0 : ℚ
  s1 : ℚ
  j : ℚ
  r : ℚ
  K : ℚ
  d : ℚ
  s : ℚ
  A : ℚ
  η : ℚ
  w : ℚ
  e0 : ℚ
  T : ℚ
  G : ℚ
  Z : ℚ
  E : ℚ

/-- The conditions for a large magnitude. -/
def Row.okL (ρ : Row) : Prop :=
  64 ≤ ρ.m0 ∧ 0 < ρ.t ∧ 1 ≤ ρ.t ^ 3 * ρ.m0 ∧ 0 < ρ.s0 ∧ ρ.s0 ^ 2 ≤ ρ.m0 ∧ 0 < ρ.s1 ∧ (ρ.m1 : ℚ) ≤ ρ.s1 ^ 2 ∧
    0 < ρ.r ∧ ρ.r ≤ 1 / 2 ∧ 527 / 100 ≤ ρ.K ∧ 12516 / 10000 * (1 / ρ.r + 2 * ρ.r) ≤ ρ.K ∧
    ρ.t * ρ.K + 1 / (ρ.m0 * ρ.r) + 81 / 100 * (2 / ρ.r + 1) / ρ.s0 ≤ ρ.E

/-- The conditions for the geometry of small magnitudes. -/
def Row.okG (ρ : Row) : Prop :=
  0 < ρ.d ∧ ρ.d ^ 2 + (1 + 1 / ρ.m0) * ρ.r ^ 2 ≤ 1 ∧ 0 < ρ.s ∧ ρ.s ^ 2 + 2 * ρ.r ^ 2 ≤ 1 ∧
    ρ.r ≤ 45 / 100 * ρ.s ∧ 0 < ρ.A ∧ (1 + 1 / ρ.m0) * ρ.r ≤ ρ.A * ρ.d ∧ 0 < ρ.η ∧ ρ.η < 1 ∧
    0 < ρ.j ∧ 3 ≤ ρ.j ^ 2 * (ρ.m0 + 1) ∧ 0 ≤ ρ.T ∧ 0 ≤ ρ.Z ∧
    2 * (1 + ρ.r ^ 2 / (ρ.m0 * ρ.d ^ 2))
      * ((69099 / 100000 + 14 / 100 * (ρ.r / ρ.s) ^ 2) / ρ.s) + ρ.j / ρ.d ^ 2 ≤ ρ.G ∧
    ((1 + 1 / ρ.m0) * ρ.G + ρ.T / ρ.d) / (1 - ρ.η) - 2 * (69098 / 100000 - 14 / 100 * ρ.r ^ 2) ≤ ρ.Z

/-- The conditions with the plain swap bound. -/
def Row.okP (ρ : Row) : Prop :=
  ρ.Z + ((1 + 1 / ρ.m0) * ρ.G * (2 * ρ.A) / ρ.s0
    + (11 / 50 * ρ.A ^ 2 * ρ.s1 + 29 / 5 / ρ.s0) / (4 * ρ.η)) / (1 - ρ.η) * (81 / 100) ≤ ρ.E

/-- The conditions with the weighted swap bound. -/
def Row.okW (ρ : Row) : Prop :=
  ρ.A ^ 2 ≤ 1 / 2 ∧ 0 ≤ ρ.w ∧ 1 + 16 / 5 * ρ.A ^ 2 ≤ ρ.w ^ 2 ∧ 0 < ρ.e0 ∧
    1 ≤ ρ.e0 * (1 + 2 / (9 * ρ.A ^ 2) / 128) ^ 128 ∧
    4607 / 10000 * (6 / 5 * (1 + 2 / ρ.m0) * ρ.A ^ 2 + 23 / 5 * (ρ.A / ρ.s0) + 3 / 2 * (ρ.A / ρ.m0))
      + 36 * ρ.A / ρ.m0 + 2 * (2152 / 1000 * ρ.A ^ 2 * ρ.w + 288 * ρ.A ^ 3 / ρ.m0) ≤ ρ.T ∧
    ρ.Z + (((1 + 1 / ρ.m0) * ρ.G + ρ.T) * (4 * ρ.A) / ρ.s0 + (5 / (4 * ρ.η * ρ.s0) + ρ.s1 * ρ.e0))
      / (1 - ρ.η) * (81 / 100) ≤ ρ.E

/-- All conditions of a row. -/
def Row.ok (ρ : Row) : Prop :=
  ρ.okL ∧ ρ.okG ∧ ((ρ.weighted = false ∧ ρ.T = 0 ∧ ρ.okP) ∨ (ρ.weighted = true ∧ ρ.okW))

instance (ρ : Row) : Decidable ρ.okL := by unfold Row.okL; infer_instance
instance (ρ : Row) : Decidable ρ.okG := by unfold Row.okG; infer_instance
instance (ρ : Row) : Decidable ρ.okP := by unfold Row.okP; infer_instance
instance (ρ : Row) : Decidable ρ.okW := by unfold Row.okW; infer_instance
instance (ρ : Row) : Decidable ρ.ok := by unfold Row.ok; infer_instance

namespace Comparison

theorem SwapBound.mono {A η T T' δ R R' : ℝ} (h : SwapBound m A η T δ R) (hT : T ≤ T') (hR : R ≤ R')
    (hδ : 0 ≤ δ) : SwapBound m A η T' δ R' := fun x h0 h2 hA ℓ hℓ => by
  refine (h x h0 h2 hA ℓ hℓ).trans ?_
  have := mul_le_mul_of_nonneg_right hT (add_nonneg hℓ hδ)
  linarith

theorem exp_neg_le {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) (h : 1 ≤ e * (1 + x / 128) ^ 128) :
    Real.exp (-x) ≤ e := by
  have h1 : (1 + x / 128) ^ 128 ≤ Real.exp x := by
    have h2 := Real.add_one_le_exp (x / 128)
    calc (1 + x / 128) ^ 128 ≤ Real.exp (x / 128) ^ 128 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 128
      _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.exp_neg]
  refine inv_le_of_inv_le₀ he ?_
  rw [inv_eq_one_div, div_le_iff₀ he]
  have := mul_le_mul_of_nonneg_left h1 he.le
  linarith

theorem lossT_le {M0 A s0 w : ℝ} (hM0 : 0 < M0) (hM : M0 ≤ (m : ℝ)) (hA : 0 ≤ A) (hs0 : 0 < s0)
    (hs : s0 ≤ √(m : ℝ)) : Swap.lossT m A w
      ≤ 4607 / 10000 * (6 / 5 * (1 + 2 / M0) * A ^ 2 + 23 / 5 * (A / s0) + 3 / 2 * (A / M0))
        + 36 * A / M0 + 2 * (2152 / 1000 * A ^ 2 * w + 288 * A ^ 3 / M0) := by
  unfold Swap.lossT
  have h1 : M0 ≤ (m : ℝ) + 1 := by linarith
  gcongr

set_option maxHeartbeats 1600000 in
theorem Row.sound_norm {ρ : Row} (h : ρ.ok) (h0 : ρ.m0 ≤ n + 1 + 1) (h1 : n + 1 + 1 ≤ ρ.m1)
    {b : Fin (n + 1 + 1 + 1) → ℝ} (hb' : Generic b) (hnorm : ∑ j, b j ^ 2 = 1) :
    ∑ i, part b i ≤ (ρ.E : ℝ) := by
  obtain ⟨hL, hG, hk⟩ := h
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hL
  have hm : 64 ≤ n + 1 + 1 := by omega
  have eN : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have q0 : (ρ.m0 : ℝ) ≤ (n : ℝ) + 2 := by rw [← eN]; exact_mod_cast h0
  have q1 : (n : ℝ) + 2 ≤ ρ.m1 := by rw [← eN]; exact_mod_cast h1
  have q2 : (64 : ℝ) ≤ ρ.m0 := by exact_mod_cast l1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (n : ℝ) + 2 := ⟨_, rfl⟩
  have hM3 : (n : ℝ) + 3 = M + 1 := by rw [hM]; ring
  rw [← hM] at q0 q1
  have hMp : 0 < M := by linarith
  have hm0 : (0 : ℝ) < ρ.m0 := by linarith
  have r2 : (0 : ℝ) < ρ.t := by exact_mod_cast l2
  have r3 : (1 : ℝ) ≤ (ρ.t : ℝ) ^ 3 * ρ.m0 := by exact_mod_cast l3
  have r4 : (0 : ℝ) < ρ.s0 := by exact_mod_cast l4
  have r5 : (ρ.s0 : ℝ) ^ 2 ≤ ρ.m0 := by exact_mod_cast l5
  have r6 : (0 : ℝ) < ρ.s1 := by exact_mod_cast l6
  have r7 : (ρ.m1 : ℝ) ≤ (ρ.s1 : ℝ) ^ 2 := by exact_mod_cast l7
  have r8 : (0 : ℝ) < ρ.r := by exact_mod_cast l8
  have hs0 : (ρ.s0 : ℝ) ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
  have hs1 : √M ≤ ρ.s1 := Real.sqrt_le_iff.2 ⟨r6.le, by linarith⟩
  have hsM : √M ^ 2 = M := Real.sq_sqrt hMp.le
  have hsp : 0 < √M := by linarith
  have hinv : √M / M ≤ 1 / ρ.s0 := by
    have : √M / M = 1 / √M := by rw [div_eq_div_iff hMp.ne' hsp.ne', one_mul, ← pow_two, hsM]
    rw [this]; gcongr
  have hinv0 : 0 ≤ √M / M := by positivity
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (Fin (n + 1 + 1 + 1))) b ⟨0, mem_univ 0⟩
  rcases le_or_gt (ρ.r : ℝ) (b p) with h' | h'
  · -- a large magnitude
    have r9 : (ρ.r : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).2 l9; push_cast at this; exact this
    have r10 : (527 / 100 : ℝ) ≤ ρ.K := by
      have := (Rat.cast_le (K := ℝ)).2 l10; push_cast at this; exact this
    have r11 : 12516 / 10000 * (1 / (ρ.r : ℝ) + 2 * ρ.r) ≤ ρ.K := by
      have := (Rat.cast_le (K := ℝ)).2 l11; push_cast at this; exact this
    have r12 : (ρ.t : ℝ) * ρ.K + 1 / (ρ.m0 * ρ.r) + 81 / 100 * (2 / (ρ.r : ℝ) + 1) / ρ.s0 ≤ ρ.E := by
      have := (Rat.cast_le (K := ℝ)).2 l12; push_cast at this; exact this
    have h2 := large_bound_one hm hb' hnorm (t := ρ.t) (r := ρ.r) (K := ρ.K) r2 (by
      rw [← hM]
      have : 0 < (ρ.t : ℝ) ^ 3 := by positivity
      nlinarith) (fun i => hp i (mem_univ i)) r8 r9 h' r10 r11
    rw [← hM] at h2
    have h3 : 1 / (M * ρ.r) ≤ 1 / (ρ.m0 * ρ.r) := by gcongr
    have h4 : (2 / (M * ρ.r) + 1 / M) * (81 / 100 * √M) ≤ 81 / 100 * (2 / (ρ.r : ℝ) + 1) / ρ.s0 := by
      have e : (2 / (M * ρ.r) + 1 / M) * (81 / 100 * √M)
          = 81 / 100 * (2 / (ρ.r : ℝ) + 1) * (√M / M) := by field_simp
      rw [e, div_eq_mul_one_div (81 / 100 * (2 / (ρ.r : ℝ) + 1))]
      gcongr
    linarith
  · -- only small magnitudes
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := hG
    have u1 : (0 : ℝ) < ρ.d := by exact_mod_cast g1
    have u2 : (ρ.d : ℝ) ^ 2 + (1 + 1 / ρ.m0) * (ρ.r : ℝ) ^ 2 ≤ 1 := by
      have := (Rat.cast_le (K := ℝ)).2 g2; push_cast at this; exact this
    have u3 : (0 : ℝ) < ρ.s := by exact_mod_cast g3
    have u4 : (ρ.s : ℝ) ^ 2 + 2 * (ρ.r : ℝ) ^ 2 ≤ 1 := by exact_mod_cast g4
    have u5 : (ρ.r : ℝ) ≤ 45 / 100 * ρ.s := by
      have := (Rat.cast_le (K := ℝ)).2 g5; push_cast at this; exact this
    have u6 : (0 : ℝ) < ρ.A := by exact_mod_cast g6
    have u7 : (1 + 1 / (ρ.m0 : ℝ)) * ρ.r ≤ ρ.A * ρ.d := by
      have := (Rat.cast_le (K := ℝ)).2 g7; push_cast at this; exact this
    have u8 : (0 : ℝ) < ρ.η := by exact_mod_cast g8
    have u9 : (ρ.η : ℝ) < 1 := by exact_mod_cast g9
    have u10 : (0 : ℝ) < ρ.j := by exact_mod_cast g10
    have u11 : (3 : ℝ) ≤ (ρ.j : ℝ) ^ 2 * (ρ.m0 + 1) := by exact_mod_cast g11
    have u12 : (0 : ℝ) ≤ ρ.T := by exact_mod_cast g12
    have u13 : (0 : ℝ) ≤ ρ.Z := by exact_mod_cast g13
    have u14 : 2 * (1 + (ρ.r : ℝ) ^ 2 / (ρ.m0 * (ρ.d : ℝ) ^ 2))
        * ((69099 / 100000 + 14 / 100 * ((ρ.r : ℝ) / ρ.s) ^ 2) / ρ.s) + ρ.j / (ρ.d : ℝ) ^ 2 ≤ ρ.G := by
      have := (Rat.cast_le (K := ℝ)).2 g14; push_cast at this; exact this
    have u15 : ((1 + 1 / (ρ.m0 : ℝ)) * ρ.G + ρ.T / ρ.d) / (1 - ρ.η)
        - 2 * (69098 / 100000 - 14 / 100 * (ρ.r : ℝ) ^ 2) ≤ ρ.Z := by
      have := (Rat.cast_le (K := ℝ)).2 g15; push_cast at this; exact this
    have hg := Sharp.gauss_zero_bounds
    have hg0 : 0 ≤ gauss 0 := by linarith [hg.1]
    have hcm : 1 + 1 / M ≤ 1 + 1 / (ρ.m0 : ℝ) := by gcongr
    have hη1 : 0 < 1 - (ρ.η : ℝ) := by linarith
    have hG0 : (0 : ℝ) ≤ ρ.G := le_trans (by positivity) u14
    have hjs : √(3 / (M + 1)) ≤ ρ.j := by
      refine Real.sqrt_le_iff.2 ⟨u10.le, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have : 0 < (ρ.j : ℝ) ^ 2 := by positivity
      nlinarith
    have base : ∀ δ R : ℝ, 0 ≤ δ → 0 ≤ R → SwapBound (n + 1 + 1) ρ.A ρ.η ρ.T δ R →
        ∑ i, part b i ≤ ρ.Z + (((1 + 1 / M) * ρ.G + ρ.T) * δ + R) / (1 - ρ.η) * (81 / 100 * √M) := by
      intro δ R hδ hR hsw
      have := small_gen hm hb' hnorm (r := ρ.r) (d := ρ.d) (s := ρ.s) (A := ρ.A) (η := ρ.η) (T := ρ.T)
        (δ := δ) (R := R) (G := ρ.G) (Z := ρ.Z) r8 (fun i => (hp i (mem_univ i)).trans h'.le) u1 (by
          rw [← hM]
          have : (1 + 1 / M) * (ρ.r : ℝ) ^ 2 ≤ (1 + 1 / ρ.m0) * (ρ.r : ℝ) ^ 2 := by gcongr
          linarith) u3 (by linarith) u5 (by
          rw [← hM]
          have : (1 + 1 / M) * (ρ.r : ℝ) ≤ (1 + 1 / ρ.m0) * (ρ.r : ℝ) := by gcongr
          linarith) u8 u9 u12 hδ hR hsw (by
          rw [← hM, hM3]
          refine le_trans ?_ u14
          gcongr
          exact hg.2) (by
          rw [← hM]
          refine le_trans ?_ u15
          have : ((1 + 1 / M) * ρ.G + ρ.T / ρ.d) / (1 - ρ.η)
              ≤ ((1 + 1 / (ρ.m0 : ℝ)) * ρ.G + ρ.T / ρ.d) / (1 - ρ.η) := by gcongr
          linarith [hg.1]) u13
      rw [← hM] at this
      exact this
    have hM1 : √M / (M + 1) ≤ 1 / ρ.s0 := by
      refine le_trans ?_ hinv
      gcongr; linarith
    rcases hk with ⟨-, hT, hP⟩ | ⟨-, hW⟩
    · -- the plain swap bound
      have hP' : (ρ.Z : ℝ) + ((1 + 1 / ρ.m0) * ρ.G * (2 * ρ.A) / ρ.s0
          + (11 / 50 * (ρ.A : ℝ) ^ 2 * ρ.s1 + 29 / 5 / ρ.s0) / (4 * ρ.η)) / (1 - ρ.η) * (81 / 100)
          ≤ ρ.E := by
        have := (Rat.cast_le (K := ℝ)).2 hP; push_cast at this; exact this
      have hT' : (ρ.T : ℝ) = 0 := by rw [hT]; norm_num
      have h2 := base (2 * ρ.A / (M + 1)) ((11 / 50 * (ρ.A : ℝ) ^ 2 + 29 / 5 / M) / (4 * ρ.η))
        (by positivity) (by positivity) (by
          rw [hT']
          have := swapBound_plain hm (A := ρ.A) u8
          rw [eN, ← hM] at this
          exact this)
      refine h2.trans (le_trans ?_ hP')
      have e : (((1 + 1 / M) * ρ.G + ρ.T) * (2 * ρ.A / (M + 1))
            + (11 / 50 * (ρ.A : ℝ) ^ 2 + 29 / 5 / M) / (4 * ρ.η)) / (1 - ρ.η) * (81 / 100 * √M)
          = ((1 + 1 / M) * ρ.G * (2 * ρ.A) * (√M / (M + 1))
            + (11 / 50 * (ρ.A : ℝ) ^ 2 * √M + 29 / 5 * (√M / M)) / (4 * ρ.η)) / (1 - ρ.η) * (81 / 100) := by
        rw [hT']; ring
      rw [e, div_eq_mul_one_div ((1 + 1 / (ρ.m0 : ℝ)) * ρ.G * (2 * ρ.A)),
        div_eq_mul_one_div (29 / 5 : ℝ) (ρ.s0 : ℝ)]
      gcongr
    · -- the weighted swap bound
      obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hW
      have v1 : (ρ.A : ℝ) ^ 2 ≤ 1 / 2 := by
        have := (Rat.cast_le (K := ℝ)).2 w1; push_cast at this; exact this
      have v2 : (0 : ℝ) ≤ ρ.w := by exact_mod_cast w2
      have v3 : 1 + 16 / 5 * (ρ.A : ℝ) ^ 2 ≤ (ρ.w : ℝ) ^ 2 := by
        have := (Rat.cast_le (K := ℝ)).2 w3; push_cast at this; exact this
      have v4 : (0 : ℝ) < ρ.e0 := by exact_mod_cast w4
      have v5 : 1 ≤ (ρ.e0 : ℝ) * (1 + 2 / (9 * (ρ.A : ℝ) ^ 2) / 128) ^ 128 := by
        have := (Rat.cast_le (K := ℝ)).2 w5
        rw [Rat.cast_mul, Rat.cast_pow] at this
        push_cast at this
        exact this
      have v6 : 4607 / 10000 * (6 / 5 * (1 + 2 / (ρ.m0 : ℝ)) * (ρ.A : ℝ) ^ 2 + 23 / 5 * ((ρ.A : ℝ) / ρ.s0)
          + 3 / 2 * ((ρ.A : ℝ) / ρ.m0)) + 36 * (ρ.A : ℝ) / ρ.m0
          + 2 * (2152 / 1000 * (ρ.A : ℝ) ^ 2 * ρ.w + 288 * (ρ.A : ℝ) ^ 3 / ρ.m0) ≤ ρ.T := by
        have := (Rat.cast_le (K := ℝ)).2 w6; push_cast at this; exact this
      have v7 : (ρ.Z : ℝ) + (((1 + 1 / ρ.m0) * ρ.G + ρ.T) * (4 * ρ.A) / ρ.s0
          + (5 / (4 * ρ.η * ρ.s0) + ρ.s1 * ρ.e0)) / (1 - ρ.η) * (81 / 100) ≤ ρ.E := by
        have := (Rat.cast_le (K := ℝ)).2 w7; push_cast at this; exact this
      have hsm : (ρ.s0 : ℝ) ≤ √((n + 1 + 1 : ℕ) : ℝ) := by rw [eN, ← hM]; exact hs0
      have h2 := base (4 * ρ.A / (M + 1)) (5 / (4 * M * ρ.η) + ρ.e0)
        (by positivity) (by positivity) (by
          have h3 := swapBound_weighted hm (A := ρ.A) u6 v1 u8 u9.le v2 v3
          rw [eN, ← hM] at h3
          refine h3.mono ((lossT_le (m := n + 1 + 1) hm0 (by rw [eN, ← hM]; exact q0) u6.le r4 hsm).trans
            v6) ?_ (by positivity)
          have := exp_neg_le (by positivity) v4 v5
          linarith)
      refine h2.trans (le_trans ?_ v7)
      have e : (((1 + 1 / M) * ρ.G + ρ.T) * (4 * ρ.A / (M + 1)) + (5 / (4 * M * ρ.η) + ρ.e0))
            / (1 - ρ.η) * (81 / 100 * √M)
          = (((1 + 1 / M) * ρ.G + ρ.T) * (4 * ρ.A) * (√M / (M + 1))
            + (5 / (4 * ρ.η) * (√M / M) + √M * ρ.e0)) / (1 - ρ.η) * (81 / 100) := by
        field_simp
      have e2 : 5 / (4 * (ρ.η : ℝ) * ρ.s0) = 5 / (4 * ρ.η) * (1 / ρ.s0) := by field_simp
      rw [e, e2, div_eq_mul_one_div (((1 + 1 / (ρ.m0 : ℝ)) * ρ.G + ρ.T) * (4 * ρ.A))]
      gcongr

theorem Row.sound {ρ : Row} (h : ρ.ok) (h0 : ρ.m0 ≤ n + 1 + 1) (h1 : n + 1 + 1 ≤ ρ.m1)
    {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b) : Fd b ≤ Fc b + ρ.E := by
  obtain ⟨c, hc, hb', hnorm⟩ := exists_norm hb
  have H := Row.sound_norm h h0 h1 hb' hnorm
  rw [← sub_eq_sum_part, sub_smul hc b] at H
  linarith

end Comparison

/-- The weight of a row in the sum. -/
def Row.wt (ρ : Row) : ℚ := ρ.E * (((ρ.m1 : ℚ) / ρ.m0 - ρ.m0 / ρ.m1) / 2)

/-- The rows follow each other from `a` to `c`. -/
def chain : ℕ → List Row → ℕ → Prop
  | a, [], c => a = c
  | a, ρ :: l, c => ρ.m0 = a ∧ ρ.m0 ≤ ρ.m1 ∧ 0 ≤ ρ.E ∧ ρ.ok ∧ chain ρ.m1 l c

instance chainDec : (a : ℕ) → (l : List Row) → (c : ℕ) → Decidable (chain a l c)
  | a, [], c => by unfold chain; infer_instance
  | a, ρ :: l, c => by unfold chain; have := chainDec ρ.m1 l c; infer_instance

/-- The induction through a table. -/
theorem Bd.table {c : ℕ} (l : List Row) : ∀ (a : ℕ) {C : ℝ}, 64 ≤ a → chain a l c → Bd a C →
    ∀ k, a ≤ k → k ≤ c → Bd k (C + ((l.map Row.wt).sum : ℚ)) := by
  induction l with
  | nil =>
    intro a C _ hl h k hk hkc
    obtain rfl : a = c := hl
    obtain rfl : k = a := by omega
    simpa using h
  | cons ρ l ih =>
    intro a C ha hl h k hk hkc
    obtain ⟨rfl, h1, h2, h3, h4⟩ := hl
    have hE : (0 : ℝ) ≤ ρ.E := by exact_mod_cast h2
    have hW : ((((ρ :: l).map Row.wt).sum : ℚ) : ℝ)
        = ρ.E * (((ρ.m1 : ℝ) / ρ.m0 - ρ.m0 / ρ.m1) / 2) + ((l.map Row.wt).sum : ℚ) := by
      rw [List.map_cons, List.sum_cons]; unfold Row.wt; push_cast; ring
    have hb := Bd.block (a := ρ.m0) (c := ρ.m1) (by omega) hE h (fun m hm1 hm2 b hb => by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 := ⟨m - 2, by omega⟩
      exact Comparison.Row.sound h3 hm1 hm2.le hb)
    rw [hW]
    have nn : ∀ (l : List Row) (a : ℕ), chain a l c → 0 ≤ (l.map Row.wt).sum := by
      intro l
      induction l with
      | nil => intro a _; simp
      | cons ρ l ih =>
        intro a hl
        obtain ⟨h0, h1, h2, h3, h4⟩ := hl
        rw [List.map_cons, List.sum_cons]
        refine add_nonneg (mul_nonneg h2 ?_) (ih _ h4)
        have hp : (0 : ℚ) < ρ.m0 := by
          have := h3.1.1; exact_mod_cast (by omega : 0 < ρ.m0)
        have hq : (ρ.m0 : ℚ) ≤ ρ.m1 := by exact_mod_cast h1
        have a1 : (ρ.m0 : ℚ) / ρ.m1 ≤ 1 := (div_le_one (by linarith)).2 hq
        have a2 : 1 ≤ (ρ.m1 : ℚ) / ρ.m0 := (one_le_div hp).2 hq
        linarith
    have hnn : (0 : ℝ) ≤ ((l.map Row.wt).sum : ℚ) := by exact_mod_cast nn l _ h4
    rcases le_or_gt k ρ.m1 with hk2 | hk2
    · exact (hb k hk hk2).mono (by linarith)
    · refine (ih ρ.m1 (by omega) h4 (hb ρ.m1 h1 le_rfl) k hk2.le hkc).mono (by linarith)

/-! ### Rows for at most 64 magnitudes -/

/-- The mean of the absolute value of a sum of `k ≥ 1` signs, as a rational number. -/
def walkQ (k : ℕ) : ℚ := (2 * ((k - 1) / 2 : ℕ) + 1) * (Nat.centralBinom ((k - 1) / 2) : ℚ) / 4 ^ ((k - 1) / 2)

theorem walk_eq (k : ℕ) (hk : 1 ≤ k) : Sharp.walk k = walkQ k := by
  unfold walkQ
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (2 * (i + 1) - 1) / 2 = i := by omega
    rw [e, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Sharp.walk_odd_succ, Sharp.walk_odd]
    push_cast; ring
  · have e : (2 * j + 1 - 1) / 2 = j := by omega
    rw [e, Sharp.walk_odd]
    push_cast; ring

/-- The conditions for `m + 1` magnitudes: `Fd ≤ 1 + f`. -/
def lvOk (m : ℕ) (β u f : ℚ) : Prop :=
  walkQ (m + 1) ≤ 1 + f ∨ (0 < β ∧ β ≤ 1 ∧ (77 / 50) ^ 2 ≤ β ^ 3 * (m + 1) ∧ 0 ≤ u ∧
    (77 / 50) ^ 2 + (1 + 1 / m) * (1 - β) ^ 2 ≤ u ^ 2 ∧ u + β * walkQ (m + 1) ≤ 1 + f)

instance (m : ℕ) (β u f : ℚ) : Decidable (lvOk m β u f) := by unfold lvOk; infer_instance

theorem lv_sound {β u f : ℚ} (h : lvOk (n + 1 + 1) β u f) {b : Fin (n + 1 + 1 + 1) → ℝ}
    (hb : Generic b) : Fd b ≤ 1 + f := by
  have hw := walk_eq (n + 1 + 1 + 1) (by omega)
  rcases h with h | ⟨h1, h2, h3, h4, h5, h6⟩
  · refine (Comparison.Fd_le_walk hb).trans ?_
    rw [hw]
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this ⊢; exact this
  · have k1 : (0 : ℝ) < β := by exact_mod_cast h1
    have k2 : (β : ℝ) ≤ 1 := by exact_mod_cast h2
    have k3 : (77 / 50 : ℝ) ^ 2 ≤ (β : ℝ) ^ 3 * ((n : ℝ) + 3) := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this
      refine this.trans (le_of_eq (by ring))
    have k4 : (0 : ℝ) ≤ u := by exact_mod_cast h4
    have k5 : (77 / 50 : ℝ) ^ 2 + (1 + 1 / ((n : ℝ) + 2)) * (1 - (β : ℝ)) ^ 2 ≤ (u : ℝ) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this
      have e : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [e] at this; exact this
    refine (Comparison.Fd_le_level hb k1 k2 k3 k4 k5).trans ?_
    rw [hw]
    have := (Rat.cast_le (K := ℝ)).2 h6
    rw [Rat.cast_add, Rat.cast_mul] at this
    refine this.trans (le_of_eq (by push_cast; ring))

/-- The rows for `m = a, a + 1, …`. -/
def lvChain : ℕ → List (ℚ × ℚ × ℚ) → Prop
  | _, [] => True
  | m, (β, u, f) :: l => lvOk m β u f ∧ lvChain (m + 1) l

instance lvDec : (a : ℕ) → (l : List (ℚ × ℚ × ℚ)) → Decidable (lvChain a l)
  | _, [] => by unfold lvChain; infer_instance
  | a, (β, u, f) :: l => by unfold lvChain; have := lvDec (a + 1) l; infer_instance

/-- The sum over the rows. -/
def lvSum : ℕ → List (ℚ × ℚ × ℚ) → ℚ
  | _, [] => 0
  | m, (_, _, f) :: l => f / (m + 1) + lvSum (m + 1) l

theorem Bd0.levels (l : List (ℚ × ℚ × ℚ)) : ∀ (a : ℕ) {C : ℝ}, 2 ≤ a → lvChain a l → Bd0 a C →
    Bd0 (a + l.length) (C + lvSum a l) := by
  induction l with
  | nil => intro a C _ _ h; simpa [lvSum] using h
  | cons ρ l ih =>
    obtain ⟨β, u, f⟩ := ρ
    intro a C ha hl h
    obtain ⟨h1, h2⟩ := hl
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 + 1 := ⟨a - 2, by omega⟩
    have h3 := h.step (by omega) fun b hb => lv_sound h1 hb
    have h4 := ih _ (by omega) h2 h3
    have e : n + 1 + 1 + ((β, u, f) :: l).length = n + 1 + 1 + 1 + l.length := by
      rw [List.length_cons]; ring
    rw [e]
    intro b hb
    refine (h4 b hb).trans (le_of_eq ?_)
    simp only [lvSum]
    push_cast
    ring

end Shepp
