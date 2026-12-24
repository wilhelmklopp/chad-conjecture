import Shepp.Exponents.CellSound
import Shepp.Exponents.Rows
import Shepp.Exponents.Assemble
import Shepp.Exponents.Sharper

/-!
# From a checked cell to the main inequality

`Fits kind p q b` says which magnitudes `b` a cell of the given kind speaks about; `p`, `q` are the two
coordinates of the cell.
-/

open MeasureTheory Finset

namespace Shepp

namespace Eval

variable {m : ℕ}

/-- The norm of the magnitudes from `b 2` on. -/
noncomputable def nS (b : Fin (m + 3) → ℝ) : ℝ := √(∑ j, small b j ^ 2)

theorem one_le_two' : (1 : Fin (m + 3)) ≤ 2 := by
  rw [Fin.le_def, Fin.val_one, Fin.val_two]; norm_num

/-! ### Large values of `x` -/

theorem mul_dens_le {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {y : ℝ} (hy : 0 ≤ y) :
    y * dens b y ≤ 1 / 2 := by
  have h1 := prob_eq_integral_dens hb (A := Set.Icc (-y) y) measurableSet_Icc
  have h2 : (cube (m + 1)).real {u | lin b u ∈ Set.Icc (-y) y} ≤ 1 := measureReal_le_one
  have h3 : ∫ x in Set.Icc (-y) y, dens b y ≤ ∫ x in Set.Icc (-y) y, dens b x := by
    refine setIntegral_mono_on (by simp) (integrable_dens hb).integrableOn measurableSet_Icc fun x hx => ?_
    refine (Key.su_dens hb).le_of_abs_le ?_
    rw [abs_of_nonneg hy]
    exact abs_le.2 hx
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, Real.volume_real_Icc,
    smul_eq_mul] at h3
  rw [max_eq_left (by linarith)] at h3
  rw [← h1] at h3
  nlinarith

theorem tail_real {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (h : b 1 ≤ b 0) {M c d S2 s2 X x ω : ℝ}
    (hM : dens b 0 ≤ M) (hq : 0 ≤ qq b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : s2 ≤ S2) (hv : b 0 + b 1 ≤ X)
    (hX : 2 * (M * X) + 0.8 + d + c * S2 ≤ c * (X * X)) (hX' : M ≤ c * X) (hx : X ≤ x) :
    dens b 0 * (max x (b 0 - b 1) + max x (b 0 + b 1)) - 1 + 9 / 10 * (jj b x - qq b) + d * Real.cos (ω * x)
      - c * (x ^ 2 - s2) ≤ 0 := by
  have h1 := hb 1
  have h0 := hb 0
  have hx0 : 0 ≤ x := by linarith
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  have e1 : jj b x ≤ 2 := by
    unfold jj
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    have := mul_dens_le hb (y := x - (b 0 - b 1)) (by linarith)
    have := mul_dens_le hb (y := x - (b 0 + b 1)) (by linarith)
    linarith
  have e2 := mul_le_mul_of_nonneg_left (Real.cos_le_one (ω * x)) hd
  have e3 := mul_le_mul_of_nonneg_left hs hc
  have e4 := mul_le_mul_of_nonneg_right hM hx0
  have e5 : 2 * (M * x) - c * x ^ 2 ≤ 2 * (M * X) - c * (X * X) := by
    have g1 := mul_le_mul_of_nonneg_right hX' (sub_nonneg.2 hx)
    have g2 := mul_nonneg hc (sq_nonneg (x - X))
    nlinarith
  linarith

theorem tailOK_sound {M c d q v X : ℕ} (h : tailOK M c d q v X = true) :
    2 * (re M * re X) + 0.8 + re d + re c * re q ≤ re c * (re X * re X) ∧ re M ≤ re c * re X ∧ re v ≤ re X := by
  rw [tailOK, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq, ← re_mono_iff,
    ← re_mono_iff, ← re_mono_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hc := re_nonneg c
  refine ⟨?_, h2.trans (re_mulL _ _), h3⟩
  simp only [re_add, re_two_mul] at h1
  have g1 := re_mulU M X
  have g2 := re_mulU c q
  have g3 := (re_mulL c (mulL X X)).trans (mul_le_mul_of_nonneg_left (re_mulL X X) hc)
  have g4 : (0.8 : ℝ) ≤ re 838861 := by norm_num [re]
  linarith

theorem qq_nonneg {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) : 0 ≤ qq b := by
  unfold qq
  exact integral_nonneg fun u => le_min (div_nonneg (abs_nonneg _) (hb 1).le) zero_le_one

/-! ### Magnitudes of comparable size -/

/-- The run of a cell with `b 1 = 1`. -/
def runA (hi lo : ℕ → ℕ → ℕ → ℕ) (e1 e2 H1 : ℕ → ℕ → ℕ) (K c d w s0 s1 a0 a1 x0 x1 : ℕ) : Bool :=
  Nat.ble 131072 s0 && (Nat.ble 1048576 a0 &&
    leaf (hi s0 s1) (lo s0 s1) (e1 s0 s1) (e2 s0 s1) (H1 s0 s1) K c d (cosC w x0 x1) s0 s1 a0 a1 x0 x1)

theorem cellA_sound {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) (h1 : b 1 = 1)
    {hi lo : ℕ → ℕ → ℕ → ℕ} {e1 e2 H1 : ℕ → ℕ → ℕ} {K c d w fuel s0 s1 a0 a1 X tree : ℕ}
    (hrun : Nat.ble 1 (run (runA hi lo e1 e2 H1 K c d w) fuel s0 s1 a0 a1 0 X tree) = true)
    (htail : tailOK 524288 c d (mulU s1 s1) (Nat.add a1 1048576) X = true) (hw : w ≤ 1646264)
    (hs : re s0 ≤ nS b) (hs' : nS b ≤ re s1) (ha : re a0 ≤ b 0) (ha' : b 0 ≤ re a1)
    {h : ℝ → ℝ} (hh : Antitone h) (hq1 : 1 - re K / nS b ≤ qq b)
    (H : ∀ t0 t1, 131072 ≤ t0 → re t0 ≤ nS b → nS b ≤ re t1 →
      (∀ n, h (re n) ≤ re (hi t0 t1 n)) ∧ (∀ n, re (lo t0 t1 n) ≤ h (re n)) ∧
      (∀ t, 0 ≤ t → GG (others b 0) t ≤ min 1 (t / 1) - (h |1 - t| - h (1 + t)) / (2 * 1) + re (e1 t0 t1)) ∧
      (∀ t, 0 ≤ t → GG (others b 1) t
        ≤ min 1 (t / b 0) - (h |b 0 - t| - h (b 0 + t)) / (2 * b 0) + re (e1 t0 t1)) ∧
      (∀ t, 0 ≤ t → dens b t ≤ (2 * min 2 (max (b 0 + 1 - t) 0) + h |b 0 + 1 - t| + h (b 0 + 1 + t)
        - h |b 0 - 1 - t| - h (b 0 - 1 + t)) / (8 * b 0) + re (e2 t0 t1)) ∧
      0.45 * nS b - re (H1 t0 t1) ≤ qq b) : MainIneq b := by
  have hq0 := qq_nonneg hb.1
  have hS2 : nS b ^ 2 = ∑ j, small b j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hw' : re w ≤ 1.57 := (re_le hw).trans (by norm_num [re])
  have hsn : 0 ≤ nS b := Real.sqrt_nonneg _
  obtain ⟨t1, t2, t3⟩ := tailOK_sound htail
  rw [re_add, show re 1048576 = 1 from re_SC] at t3
  refine main_of_pointwise hb hanti (c := re c) (d := re d) (ω := re w) (re_nonneg _) (re_nonneg _) ?_ ?_
  · have h2 : b 2 ≤ 1 := h1 ▸ hanti one_le_two'
    have h3 := mul_le_mul hw' h2 (hb.1 2).le (by norm_num)
    linarith [Real.pi_gt_d2]
  intro x hx
  rcases le_total x (re X) with hxX | hxX
  · have key := run_sound (leaf := runA hi lo e1 e2 H1 K c d w) (F := fun p q x => p = nS b → q = b 0 →
      RR b x - 1 + 9 / 10 * (jj b x - qq b) + re d * Real.cos (re w * x)
        - re c * (x ^ 2 - ∑ j, small b j ^ 2) ≤ 0) (fun p0 p1 q0 q1 x0 x1 hl p q x hp hp' hq hq' hx hx' hpe hqe => by
      subst hpe hqe
      rw [runA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hl
      obtain ⟨l1, l2, l3⟩ := hl
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H p0 p1 l1 hp hp'
      have := leaf_sound hh g1 g2 (by omega) l2 l3 hp hp' hq hq' hx hx' (GG_mono' _) (GG_mono' _)
        (dens_antitone hb.1) (dens_nonneg hb.1) g3 g4 g5 hq1 g6 hq0 (cosC_sound hx hx')
      rw [← hS2]
      unfold RR jj
      rw [h1]
      exact this) fuel s0 s1 a0 a1 0 X tree (by rw [Nat.ble_eq] at hrun; omega) (nS b) (b 0) x hs hs' ha ha'
      (by simpa [re] using hx) hxX rfl rfl
    exact key
  · have h01 : b 1 ≤ b 0 := hanti (Fin.zero_le _)
    have hM : dens b 0 ≤ re 524288 := by
      have h2 := Rows.dens_zero_mul hb.1
      have h3 := mul_le_mul_of_nonneg_left (h1 ▸ h01) (dens_nonneg hb.1 0)
      have : re 524288 = 1 / 2 := by norm_num [re]
      rw [this]; linarith
    have h2 : ∑ j, small b j ^ 2 ≤ re (mulU s1 s1) := by
      rw [← hS2, sq]
      exact (mul_le_mul hs' hs' hsn (re_nonneg _)).trans (re_mulU _ _)
    have h3 := tail_real (ω := re w) hb.1 h01 hM hq0 (re_nonneg c) (re_nonneg d) h2 (by rw [h1]; linarith) t1 t2 hxX
    have h4 := RR_le hb.1 h01 hx
    linarith
where
  GG_mono' {N : ℕ} (c : Fin N → ℝ) : Monotone (GG c) := fun _ _ h => Rows.GG_mono c h

/-- The run of a cell for many small magnitudes. -/
theorem cellB_run {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b)
    {F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {rU rL : ℕ → ℕ → ℕ → ℕ → ℕ} {leaf' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    {c d w fuel b0 b1 a0 a1 X tree M : ℕ} {r : ℝ}
    (hrun : Nat.ble 1 (run leaf' fuel b0 b1 a0 a1 0 X tree) = true)
    (htail : tailOK M c d 1048576 (Nat.add a1 b1) X = true) (hw : mulU w b1 ≤ 1646264)
    (hb0 : re b0 ≤ b 1) (hb1 : b 1 ≤ re b1) (ha : re a0 ≤ b 0) (ha' : b 0 ≤ re a1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs2 : ∑ j, small b j ^ 2 = 1 - r) (hM : dens b 0 ≤ re M)
    (hq : 1 - 0.7 * (b 1 * (1 + r)) ≤ qq b)
    (H : ∀ p0 p1 q0 q1 x0 x1, leaf' p0 p1 q0 q1 x0 x1 = true → re p0 ≤ b 1 → b 1 ≤ re p1 → re q0 ≤ b 0 →
      b 0 ≤ re q1 →
      leafS (F p0 p1 q0 q1) (rU p0 p1 q0 q1) (rL p0 p1 q0 q1) c d (cosC w x0 x1) p0 p1 q0 q1 x0 x1 = true ∧
      (∀ t, dens b (re t) ≤ re (F p0 p1 q0 q1 t)) ∧ re (rL p0 p1 q0 q1) ≤ r ∧ r ≤ re (rU p0 p1 q0 q1)) :
    MainIneq b := by
  have hq0 := qq_nonneg hb.1
  have h01 : b 1 ≤ b 0 := hanti (Fin.zero_le _)
  obtain ⟨t1, t2, t3⟩ := tailOK_sound htail
  rw [re_add] at t3
  rw [show re 1048576 = 1 from re_SC] at t1
  refine main_of_pointwise' hb hanti (c := re c) (d := re d) (ω := re w) (re_nonneg _) (re_nonneg _) ?_ ?_
  · have h2 : b 2 ≤ b 1 := hanti one_le_two'
    have h3 := mul_le_mul_of_nonneg_left (h2.trans hb1) (re_nonneg w)
    have h4 := (re_mulU w b1).trans ((re_le hw).trans (by norm_num [re] : re 1646264 ≤ 1.57))
    linarith [Real.pi_gt_d2]
  intro x hx
  rcases le_total x (re X) with hxX | hxX
  · have key := run_sound (leaf := leaf') (F := fun p q x => p = b 1 → q = b 0 →
      dens b 0 * (max x (b 0 - b 1) + max x (b 0 + b 1)) - 1 + 9 / 10 * (jj b x - qq b)
        + re d * Real.cos (re w * x) - re c * (x ^ 2 - ∑ j, small b j ^ 2) ≤ 0)
      (fun p0 p1 q0 q1 x0 x1 hl p q x hp hp' hq' hq'' hx hx' hpe hqe => by
      subst hpe hqe
      obtain ⟨g1, g2, g3, g4⟩ := H p0 p1 q0 q1 x0 x1 hl hp hp' hq' hq''
      have := leafS_sound g1 hp hp' hq' hq'' h01 hx hx' (dens_antitone hb.1) (dens_nonneg hb.1) g2 g3 g4 hr1
        hs2 hq hq0 (cosC_sound hx hx')
      unfold jj
      exact this) fuel b0 b1 a0 a1 0 X tree (by rw [Nat.ble_eq] at hrun; omega) (b 1) (b 0) x hb0 hb1 ha ha'
      (by simpa [re] using hx) hxX rfl rfl
    exact key
  · exact tail_real (ω := re w) hb.1 h01 hM hq0 (re_nonneg c) (re_nonneg d) (by linarith) (by linarith) t1 t2 hxX

/-! ### The six kinds -/

/-- The magnitudes that a cell with coordinates `p`, `q` of a given kind speaks about. Kinds `1` to `4`:
`b 1 = 1`, `p` the norm from `b 2` on, `q = b 0`, with a condition on `b 2` for the kinds `3` and `4`. Kinds
`5` and `6`: `p = b 1`, `q = b 0`, and the norm of all magnitudes or of all but the largest is `1`. -/
def Fits : ℕ → (Fin (m + 3) → ℝ) → ℝ → ℝ → Prop
  | 1, b, p, q => b 1 = 1 ∧ nS b = p ∧ b 0 = q
  | 2, b, p, q => b 1 = 1 ∧ nS b = p ∧ b 0 = q
  | 3, b, p, q => b 1 = 1 ∧ nS b = p ∧ b 0 = q ∧ 2 * b 2 ≤ p
  | 4, b, p, q => b 1 = 1 ∧ nS b = p ∧ b 0 = q ∧ p ≤ 2 * b 2
  | 5, b, p, q => ∑ j, b j ^ 2 = 1 ∧ b 1 = p ∧ b 0 = q
  | _, b, p, q => ∑ j, others b 0 j ^ 2 = 1 ∧ b 1 = p ∧ b 0 = q

theorem small_le {b : Fin (m + 3) → ℝ} (hanti : Antitone b) (j : Fin (m + 1)) : small b j ≤ b 2 := by
  rw [Rows.small_apply]
  refine hanti ?_
  rw [Fin.le_def, Fin.val_two]
  simp only [Fin.val_succ]
  omega

theorem small_pos' {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) (j : Fin (m + 1)) : 0 < small b j := small_pos hb j

theorem nS_pos {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) : 0 < nS b := Exact.norm_pos (small_pos' hb)

/-- The facts that the kinds with exact functions need. -/
theorem exact_facts {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) (hanti : Antitone b) (h1 : b 1 = 1) :
    (∀ t, 0 ≤ t → GG (others b 0) t ≤ min 1 (t / 1) - (hh (small b) |1 - t| - hh (small b) (1 + t)) / (2 * 1) + re 0) ∧
    (∀ t, 0 ≤ t → GG (others b 1) t
      ≤ min 1 (t / b 0) - (hh (small b) |b 0 - t| - hh (small b) (b 0 + t)) / (2 * b 0) + re 0) ∧
    (∀ t, 0 ≤ t → dens b t ≤ (2 * min 2 (max (b 0 + 1 - t) 0) + hh (small b) |b 0 + 1 - t|
      + hh (small b) (b 0 + 1 + t) - hh (small b) |b 0 - 1 - t| - hh (small b) (b 0 - 1 + t)) / (8 * b 0) + re 0) := by
  have h00 : re 0 = 0 := by simp [re]
  rw [h00]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have := Shepp.GG_eq (c := others b 0) (Rows.others_pos hb 0) ht
    rw [Rows.others_zero_zero, h1] at this
    rw [add_zero]
    exact le_of_eq this
  · have := Shepp.GG_eq (c := others b 1) (Rows.others_pos hb 1) ht
    rw [Rows.others_one_zero, Rows.others_one_small] at this
    rw [add_zero]
    exact le_of_eq this
  · have := dens_eq_hh hb (hanti (Fin.zero_le _)) ht
    rw [h1, mul_one, mul_one] at this
    rw [add_zero]
    exact le_of_eq this

/-- The facts that the kinds with the normal law need. -/
theorem normal_facts {b : Fin (m + 3) → ℝ} (h1 : b 1 = 1) {e1 e2 : ℝ}
    (g : ∀ c : Fin (m + 2) → ℝ, (∀ j, 0 < c j) → others c 0 = small b → ∀ t, 0 ≤ t → GG c t ≤ min 1 (t / c 0)
      - (hN (nS b) |c 0 - t| - hN (nS b) (c 0 + t)) / (2 * c 0) + e1)
    (f : ∀ t, 0 ≤ t → dens b t ≤ (2 * min (2 * b 1) (max (b 0 + b 1 - t) 0)
      + hN (nS b) |b 0 + b 1 - t| + hN (nS b) (b 0 + b 1 + t) - hN (nS b) |b 0 - b 1 - t| - hN (nS b) (b 0 - b 1 + t))
        / (8 * b 0 * b 1) + e2) (hb : ∀ j, 0 < b j) :
    (∀ t, 0 ≤ t → GG (others b 0) t ≤ min 1 (t / 1) - (hN (nS b) |1 - t| - hN (nS b) (1 + t)) / (2 * 1) + e1) ∧
    (∀ t, 0 ≤ t → GG (others b 1) t
      ≤ min 1 (t / b 0) - (hN (nS b) |b 0 - t| - hN (nS b) (b 0 + t)) / (2 * b 0) + e1) ∧
    (∀ t, 0 ≤ t → dens b t ≤ (2 * min 2 (max (b 0 + 1 - t) 0) + hN (nS b) |b 0 + 1 - t|
      + hN (nS b) (b 0 + 1 + t) - hN (nS b) |b 0 - 1 - t| - hN (nS b) (b 0 - 1 + t)) / (8 * b 0) + e2) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have := g (others b 0) (Rows.others_pos hb 0) rfl t ht
    rwa [Rows.others_zero_zero, h1] at this
  · have := g (others b 1) (Rows.others_pos hb 1) (Rows.others_one_small b) t ht
    rwa [Rows.others_one_zero] at this
  · have := f t ht
    rwa [h1, mul_one, mul_one] at this

/-- **Kinds `1` to `4`.** -/
theorem cellK_sound {kind s0 s1 a0 : ℕ} {z : Cell} (hk : 1 ≤ kind ∧ kind ≤ 4) (hz : cellK kind s0 s1 a0 z = true)
    {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) {p q : ℝ} (hf : Fits kind b p q)
    (hs : re s0 ≤ p) (hs' : p ≤ re s1) (ha : re a0 ≤ q) (ha' : q ≤ re z.a1) : MainIneq b := by
  rw [cellK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hz
  obtain ⟨hp, -, htail, hrun⟩ := hz
  have hpos := small_pos' hb.1
  have hS := nS_pos hb.1
  have h1 : b 1 = 1 := by
    obtain ⟨k1, k2⟩ := hk
    interval_cases kind <;> exact hf.1
  have hle : ∀ j, small b j ≤ 1 := fun j => (small_le hanti j).trans (h1 ▸ hanti one_le_two')
  -- a bound of the density gives a bound of `q`
  have hq : ∀ {K₀ : ℝ}, K₀ ≤ re z.K → (∀ x, dens (small b) x * nS b ≤ K₀) → 1 - re z.K / nS b ≤ qq b := by
    intro K₀ hK hd
    refine le_trans ?_ (Rows.qq_ge_dens hb.1 h1 hd hS)
    have : K₀ / nS b ≤ re z.K / nS b := by gcongr
    unfold nS at this ⊢
    linarith
  have hexact : ∀ U t0 t1 : ℕ, (∀ n, hh (small b) (re n) ≤ re (hiC U z.K t0 t1 n)) →
      0.45 * nS b - re (hiC U z.K t0 t1 1048576) ≤ qq b := by
    intro U t0 t1 h
    have h2 := qq_ge hb.1 h1
    have h3 := h 1048576
    rw [show re 1048576 = 1 from re_SC] at h3
    unfold nS
    linarith
  obtain ⟨k1, k2⟩ := hk
  obtain ⟨x1, x2, x3⟩ := exact_facts hb.1 hanti h1
  have hw : z.w ≤ 1646264 := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.1 hp).1
  replace hp := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hp).2).2
  interval_cases kind
  · -- kind 1
    obtain ⟨-, rfl, rfl⟩ := hf
    replace hp : Nat.ble 806670 z.K = true := hp
    rw [Nat.ble_eq] at hp
    have hK : (0.7693 : ℝ) ≤ re z.K := le_trans (by norm_num [re]) (re_le hp)
    have hd : ∀ x, dens (small b) x * nS b ≤ 0.7693 := dens_mul_norm_le hpos
    refine cellA_sound (hi := hiC 606077 z.K) (lo := fun t0 _ => loC t0) (e1 := fun _ _ => 0) (e2 := fun _ _ => 0)
      (H1 := fun t0 t1 => hiC 606077 z.K t0 t1 1048576) hb hanti h1 hrun htail hw hs hs' ha ha' (hh_antitone (small b)) (hq hK hd)
      fun t0 t1 h0 g0 g1 => ?_
    have hhi := hiC_sound (h := hh (small b)) (U := 606077) (K := z.K) (V := 0.578) (s0 := t0) (by omega) g0 g1
      (by norm_num) (by norm_num [re]) (fun t ht => hh_le_const hpos ht)
      (fun t ht => hh_le_quad hpos (fun x => (hd x).trans hK) ht) (fun t ht => hh_le_two _ ht) (fun t ht => hh_le_four _ ht)
    exact ⟨hhi, loC_sound g0 (hh_nonneg _) fun t _ => hh_ge hpos t, x1, x2, x3, hexact _ t0 t1 hhi⟩
  · -- kind 2
    obtain ⟨-, rfl, rfl⟩ := hf
    replace hp : (Nat.ble 734004 z.K && Nat.ble 2330169 s0) = true := hp
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hp
    have hK : (0.7 : ℝ) ≤ re z.K := le_trans (by norm_num [re]) (re_le hp.1)
    have hs2 : (1 / 0.45 : ℝ) ≤ nS b := le_trans (by norm_num [re]) ((re_le hp.2).trans hs)
    have hβ : ∀ j, small b j ≤ 1 / nS b * nS b := fun j => by rw [one_div_mul_cancel hS.ne']; exact hle j
    have hβ' : 1 / nS b ≤ 0.45 := by rw [div_le_iff₀ hS]; norm_num at hs2 ⊢; linarith
    have hd : ∀ x, dens (small b) x * nS b ≤ 0.7 := fun x => by
      have := dens_mul_norm_le_half hpos (fun j => by have := hle j; unfold nS at hs2; norm_num at hs2; linarith) x
      norm_num at this ⊢
      exact this
    refine cellA_sound (hi := fun _ t1 => hiN t1) (lo := fun t0 _ => loN t0)
      (e1 := fun t0 _ => Nat.add (divU 94372 (mulL t0 t0)) 1)
      (e2 := fun t0 _ => Nat.add (divU 146801 (mulL t0 (mulL t0 t0))) 1)
      (H1 := fun _ t1 => t1) hb hanti h1 hrun htail hw hs hs' ha ha' (hN_antitone hS) (hq hK hd)
      fun t0 t1 h0 g0 g1 => ?_
    have m1 : 16384 ≤ mulL t0 t0 := by
      unfold mulL; rw [ndiv_eq, Nat.le_div_iff_mul_le (by norm_num)]
      exact le_trans (by norm_num) (Nat.mul_le_mul h0 h0)
    have m2 : 0 < mulL t0 (mulL t0 t0) := by
      unfold mulL at m1 ⊢; rw [ndiv_eq]
      exact Nat.div_pos (le_trans (by norm_num) (Nat.mul_le_mul h0 m1)) (by norm_num)
    have t0p := re_pos (show 0 < t0 by omega)
    have n1 : re (mulL t0 t0) ≤ nS b ^ 2 := by
      refine (re_mulL _ _).trans ?_
      rw [sq]; exact mul_le_mul g0 g0 t0p.le hS.le
    have n2 : re (mulL t0 (mulL t0 t0)) ≤ nS b ^ 3 := by
      refine (re_mulL _ _).trans ?_
      rw [show nS b ^ 3 = nS b * nS b ^ 2 by ring]
      exact mul_le_mul g0 n1 (re_nonneg _) hS.le
    have E1 : 0.09 * (1 / nS b) ^ 2 ≤ re (Nat.add (divU 94372 (mulL t0 t0)) 1) := by
      have g3 := re_divU 94372 (b := mulL t0 t0) (by omega)
      have g4 : 0.09 / nS b ^ 2 ≤ re 94372 / re (mulL t0 t0) :=
        div_le_div₀ (re_nonneg _) (by norm_num [re]) (re_pos (by omega)) n1
      rw [re_add]
      have := re_nonneg 1
      have g5 : 0.09 * (1 / nS b) ^ 2 = 0.09 / nS b ^ 2 := by rw [one_div, inv_pow, div_eq_mul_inv]
      linarith
    have E2 : 0.14 * (1 / nS b) ^ 2 / nS b ≤ re (Nat.add (divU 146801 (mulL t0 (mulL t0 t0))) 1) := by
      have g3 := re_divU 146801 (b := mulL t0 (mulL t0 t0)) m2
      have g4 : 0.14 / nS b ^ 3 ≤ re 146801 / re (mulL t0 (mulL t0 t0)) :=
        div_le_div₀ (re_nonneg _) re_146801 (re_pos m2) n2
      rw [re_add]
      have := re_nonneg 1
      have g5 : 0.14 * (1 / nS b) ^ 2 / nS b = 0.14 / nS b ^ 3 := by field_simp
      linarith
    obtain ⟨y1, y2, y3⟩ := normal_facts h1 (e1 := re (Nat.add (divU 94372 (mulL t0 t0)) 1))
      (e2 := re (Nat.add (divU 146801 (mulL t0 (mulL t0 t0))) 1)) (fun c hc hcs t ht => by
        have := GG_le_normal hc (β := 1 / nS b) (by rw [hcs]; exact hβ) hβ' ht
        rw [hcs] at this
        exact this.trans (add_le_add le_rfl E1)) (fun t ht =>
          (dens_le_normal hb.1 (hanti (Fin.zero_le _)) hβ hβ' ht).trans (add_le_add le_rfl E2)) hb.1
    exact ⟨hiN_sound hS g1, loN_sound (by omega) g0, y1, y2, y3, by linarith [qq_nonneg hb.1]⟩
  · -- kind 3
    obtain ⟨-, rfl, rfl, h2⟩ := hf
    replace hp : Nat.ble 734004 z.K = true := hp
    rw [Nat.ble_eq] at hp
    have hK : (0.7 : ℝ) ≤ re z.K := le_trans (by norm_num [re]) (re_le hp)
    have hβ : ∀ j, small b j ≤ 1 / 2 * nS b := fun j => by linarith [small_le hanti j]
    have hd : ∀ x, dens (small b) x * nS b ≤ 0.7 := fun x => by
      have := dens_mul_norm_le_half hpos (fun j => by have := hβ j; unfold nS at this; linarith) x
      norm_num at this ⊢
      exact this
    refine cellA_sound (hi := fun _ t1 => hiN t1) (lo := fun t0 _ => loN t0)
      (e1 := fun _ _ => 26215) (e2 := fun t0 _ => Nat.add (divU 39322 t0) 1)
      (H1 := fun _ t1 => t1) hb hanti h1 hrun htail hw hs hs' ha ha' (hN_antitone hS) (hq hK hd)
      fun t0 t1 h0 g0 g1 => ?_
    have E1 : 0.10 * (1 / 2 : ℝ) ^ 2 ≤ re 26215 := by norm_num [re]
    have E2 : 0.15 * (1 / 2) ^ 2 / nS b ≤ re (Nat.add (divU 39322 t0) 1) := by
      have g3 := re_divU 39322 (b := t0) (by omega)
      have g4 : 0.15 * (1 / 2) ^ 2 / nS b ≤ re 39322 / re t0 :=
        div_le_div₀ (re_nonneg _) (by norm_num [re]) (re_pos (by omega)) g0
      rw [re_add]
      have := re_nonneg 1
      linarith
    obtain ⟨y1, y2, y3⟩ := normal_facts h1 (e1 := re 26215)
      (e2 := re (Nat.add (divU 39322 t0) 1)) (fun c hc hcs t ht => by
        have := GG_le_normal' hc (β := 1 / 2) (by rw [hcs]; exact hβ) (by norm_num) ht
        rw [hcs] at this
        exact this.trans (add_le_add le_rfl E1)) (fun t ht =>
          (dens_le_normal' hb.1 (hanti (Fin.zero_le _)) hβ (by norm_num) ht).trans (add_le_add le_rfl E2)) hb.1
    exact ⟨hiN_sound hS g1, loN_sound (by omega) g0, y1, y2, y3, by linarith [qq_nonneg hb.1]⟩
  · -- kind 4
    obtain ⟨-, rfl, rfl, h2⟩ := hf
    replace hp : ((Nat.ble 766510 z.K && Nat.ble 1747627 s0) || (Nat.ble 744489 z.K && Nat.ble 1906502 s0)) = true := hp
    have hlarge : ∃ j, √(∑ j, small b j ^ 2) / 2 ≤ small b j := ⟨0, by
      rw [Rows.small_apply]
      change nS b / 2 ≤ b 2
      linarith⟩
    obtain ⟨K₀, hK, hd⟩ : ∃ K₀ ≤ re z.K, ∀ x, dens (small b) x * nS b ≤ K₀ := by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hp
      rcases hp with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · have hs2 : (1 / 0.6 : ℝ) ≤ nS b := le_trans (by norm_num [re]) ((re_le p2).trans hs)
        refine ⟨0.731, le_trans (by norm_num [re]) (re_le p1), dens_mul_norm_le_of_60 hpos fun j => ?_⟩
        have := hle j
        unfold nS at hs2; norm_num at hs2 ⊢; linarith
      · have hs2 : (1 / 0.55 : ℝ) ≤ nS b := le_trans (by norm_num [re]) ((re_le p2).trans hs)
        refine ⟨0.71, le_trans (by norm_num [re]) (re_le p1), dens_mul_norm_le_of_55 hpos fun j => ?_⟩
        have := hle j
        unfold nS at hs2; norm_num at hs2 ⊢; linarith
    have hKp : 0 < z.K := by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hp
      omega
    refine cellA_sound (hi := hiC 524288 z.K) (lo := fun t0 _ => loD z.K t0) (e1 := fun _ _ => 0) (e2 := fun _ _ => 0)
      (H1 := fun t0 t1 => hiC 524288 z.K t0 t1 1048576) hb hanti h1 hrun htail hw hs hs' ha ha' (hh_antitone (small b)) (hq hK hd)
      fun t0 t1 h0 g0 g1 => ?_
    have hhi := hiC_sound (h := hh (small b)) (U := 524288) (K := z.K) (V := 1 / 2) (s0 := t0) (by omega) g0 g1
      (by norm_num) (by norm_num [re]) (fun t ht => by
        have := hh_le_const' hpos hlarge ht
        unfold nS; linarith)
      (fun t ht => by
        have := hh_le_quad' hpos hlarge (fun x => (hd x).trans hK) ht
        unfold nS; linarith) (fun t ht => hh_le_two _ ht) (fun t ht => hh_le_four _ ht)
    exact ⟨hhi, loD_sound hKp (by omega) g0 (hh_nonneg _) (fun t _ => hh_ge' hpos hlarge t)
      (fun t ht ht' => hh_ge_quad hpos (fun x => (hd x).trans hK) (re_pos hKp) ht ht'), x1, x2, x3,
      hexact _ t0 t1 hhi⟩

/-! ### Kinds 5 and 6 -/

theorem qq_ge_small {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 0.6) (hS : nS b ^ 2 = 1 - r) (h2 : 2 * b 1 ≤ nS b) : 1 - 0.7 * (b 1 * (1 + r)) ≤ qq b := by
  have h1 := hb.1 1
  have hSp := nS_pos hb.1
  set ρ := (b 1)⁻¹ with hρ
  have hρp : 0 < ρ := inv_pos.2 h1
  have hc := hb.scale hρp
  have hsm : small (fun j => ρ * b j) = fun j => ρ * small b j := Rows.small_scale ρ b
  have hnorm : √(∑ j, small (fun j => ρ * b j) j ^ 2) = ρ * nS b := by
    rw [hsm]
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρp.le, nS]
  have hd : ∀ x, dens (small fun j => ρ * b j) x * √(∑ j, small (fun j => ρ * b j) j ^ 2) ≤ 0.7 := fun x => by
    have := dens_mul_norm_le_half (small_pos' hc.1) (fun j => by
      rw [hnorm, hsm]
      have h3 := (small_le hanti j).trans (hanti one_le_two')
      have h4 : small b j ≤ nS b / 2 := by linarith
      have := mul_le_mul_of_nonneg_left h4 hρp.le
      linarith) x
    norm_num at this ⊢
    exact this
  have h3 := Rows.qq_ge_dens hc.1 (inv_mul_cancel₀ h1.ne') hd (by rw [hnorm]; positivity)
  rw [qq_scale hρp, hnorm] at h3
  have h4 : 0.7 / (ρ * nS b) = 0.7 * (b 1 * (1 / nS b)) := by rw [hρ]; field_simp
  have h5 : 1 / nS b ≤ 1 + r := by
    rw [div_le_iff₀ hSp]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, hS]
    have g1 : r ^ 2 ≤ 0.36 := by nlinarith
    have g2 := mul_nonneg hr0 (by linarith : 0 ≤ 1 - r - r ^ 2)
    have g3 : (1 + r) ^ 2 * (1 - r) = 1 + r * (1 - r - r ^ 2) := by ring
    rw [g3]; linarith
  have h6 := mul_le_mul_of_nonneg_left h5 h1.le
  rw [h4] at h3
  linarith

theorem sum_others {b : Fin (m + 3) → ℝ} : ∑ j, others b 0 j ^ 2 = b 1 ^ 2 + nS b ^ 2 := by
  have h : nS b ^ 2 = ∑ j, small b j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [Fin.sum_univ_succ, h, Rows.others_zero_zero]
  simp only [Rows.small_apply]
  rfl

theorem sum_all {b : Fin (m + 3) → ℝ} : ∑ j, b j ^ 2 = b 0 ^ 2 + b 1 ^ 2 + nS b ^ 2 := by
  rw [add_assoc, ← sum_others]
  exact Fin.sum_univ_succ fun j => b j ^ 2

/-- **Kind `5`.** -/
theorem cell5_sound {b0 b1 a0 : ℕ} {z : Cell} (hz : cellB true b0 b1 a0 z = true) {b : Fin (m + 3) → ℝ}
    (hb : Generic b) (hanti : Antitone b) {p q : ℝ} (hf : Fits 5 b p q) (hs : re b0 ≤ p) (hs' : p ≤ re b1)
    (ha : re a0 ≤ q) (ha' : q ≤ re z.a1) : MainIneq b := by
  obtain ⟨h1, rfl, rfl⟩ := hf
  rw [cellB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.cond_true, Bool.cond_true,
    Nat.ble_eq] at hz
  obtain ⟨⟨hw, ha1⟩, htail, hrun⟩ := hz
  have ha3 : b 0 ≤ 0.3 := ha'.trans ((re_le ha1).trans (by norm_num [re]))
  have h01 : b 1 ≤ b 0 := hanti (Fin.zero_le _)
  have hp0 := hb.1 0
  have hp1 := hb.1 1
  have hsum := h1
  rw [sum_all] at hsum
  have hr : b 0 ^ 2 + b 1 ^ 2 ≤ 0.18 := by nlinarith
  have hnorm : √(∑ j, b j ^ 2) = 1 := by rw [h1, Real.sqrt_one]
  have hdens : ∀ t, dens b t ≤ gauss t + 0.14 * b 0 ^ 2 := fun t => by
    have := dens_le_gauss (β := b 0) hb.1 (fun j => by rw [hnorm, mul_one]; exact hanti (Fin.zero_le _))
      (by linarith) t
    rwa [hnorm, div_one, div_one] at this
  have hS2 : nS b ^ 2 = ∑ j, small b j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  refine cellB_run (r := b 0 ^ 2 + b 1 ^ 2) hb hanti (F := fun _ _ _ q1 => dA q1)
    (rU := fun _ p1 _ q1 => Nat.add (mulU p1 p1) (mulU q1 q1)) (rL := fun p0 _ q0 _ => Nat.add (mulL p0 p0) (mulL q0 q0))
    hrun htail hw hs hs' ha ha' (by positivity) (by linarith) (by linarith) ?_
    (qq_ge_small hb hanti (by positivity) (by linarith) (by linarith) ?_) ?_
  · have := (hdens 0).trans (by simpa [re] using dA_sound hp0.le ha' 0)
    exact this
  · refine (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _)).2
    change (2 * b 1) ^ 2 ≤ nS b ^ 2
    nlinarith
  · intro p0 p1 q0 q1 x0 x1 hl g0 g1 g2 g3
    have hle : Nat.ble p0 q1 = true := by rw [Nat.ble_eq, ← re_mono_iff]; linarith
    rw [leafB, hle, Bool.cond_true, Bool.cond_true] at hl
    have e0 := (re_mulL p0 p0).trans (mul_le_mul g0 g0 (re_nonneg _) hp1.le)
    have e1 := (mul_le_mul g1 g1 hp1.le (re_nonneg _)).trans (re_mulU p1 p1)
    have e2 := (re_mulL q0 q0).trans (mul_le_mul g2 g2 (re_nonneg _) hp0.le)
    have e3 := (mul_le_mul g3 g3 hp0.le (re_nonneg _)).trans (re_mulU q1 q1)
    refine ⟨hl, fun t => (hdens _).trans (dA_sound hp0.le g3 t), ?_, ?_⟩ <;> rw [re_add] <;> linarith [sq (b 0), sq (b 1)]

/-- **Kind `6`.** -/
theorem cell6_sound {b0 b1 a0 : ℕ} {z : Cell} (hz : cellB false b0 b1 a0 z = true) {b : Fin (m + 3) → ℝ}
    (hb : Generic b) (hanti : Antitone b) {p q : ℝ} (hf : Fits 6 b p q) (hs : re b0 ≤ p) (hs' : p ≤ re b1)
    (ha : re a0 ≤ q) (ha' : q ≤ re z.a1) : MainIneq b := by
  obtain ⟨h1, rfl, rfl⟩ := hf
  rw [cellB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.cond_false, Bool.cond_false,
    Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hz
  obtain ⟨⟨hw, ha0, hb1⟩, htail, hrun⟩ := hz
  have hb3 : b 1 ≤ 0.3 := hs'.trans ((re_le hb1).trans (by norm_num [re]))
  have h01 : b 1 ≤ b 0 := hanti (Fin.zero_le _)
  have hp0 := hb.1 0
  have hp1 := hb.1 1
  have hsum := h1
  rw [sum_others] at hsum
  have hr : b 1 ^ 2 ≤ 0.09 := by nlinarith
  have hnorm : √(∑ j, others b 0 j ^ 2) = 1 := by rw [h1, Real.sqrt_one]
  have hdens : ∀ t, dens b t ≤ (Φ0 (t + b 0) - Φ0 (t - b 0)) / (2 * b 0) + 0.14 * b 1 ^ 2 := fun t => by
    have := dens_le_Phi (β := b 1) hb.1 (fun j => by
      rw [hnorm, mul_one]
      refine hanti ?_
      rw [Fin.zero_succAbove, Fin.le_def, Fin.val_one, Fin.val_succ]
      omega) (by linarith) t
    rwa [hnorm, div_one, div_one, div_one] at this
  have hS2 : nS b ^ 2 = ∑ j, small b j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  refine cellB_run (r := b 1 ^ 2) hb hanti (F := fun _ p1 q0 q1 => dB q0 q1 p1)
    (rU := fun _ p1 _ _ => mulU p1 p1) (rL := fun p0 _ _ _ => mulL p0 p0)
    hrun htail hw hs hs' ha ha' (by positivity) (by linarith) (by linarith) ?_
    (qq_ge_small hb hanti (by positivity) (by linarith) (by linarith) ?_) ?_
  · have := dB_sound ha0 ha ha' hp1.le hs' 0
    rw [show re 0 = 0 by simp [re]] at this
    exact (hdens 0).trans this
  · refine (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _)).2
    change (2 * b 1) ^ 2 ≤ nS b ^ 2
    nlinarith
  · intro p0 p1 q0 q1 x0 x1 hl g0 g1 g2 g3
    have hle : Nat.ble p0 q1 = true := by rw [Nat.ble_eq, ← re_mono_iff]; linarith
    rw [leafB, hle, Bool.cond_true, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at hl
    have e0 := (re_mulL p0 p0).trans (mul_le_mul g0 g0 (re_nonneg _) hp1.le)
    have e1 := (mul_le_mul g1 g1 hp1.le (re_nonneg _)).trans (re_mulU p1 p1)
    refine ⟨hl.2, fun t => (hdens _).trans (dB_sound hl.1 g2 g3 hp1.le g1 t), ?_, ?_⟩ <;> linarith [sq (b 1)]

end Eval

end Shepp
