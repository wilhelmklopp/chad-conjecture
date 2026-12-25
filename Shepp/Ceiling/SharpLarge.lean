import Shepp.Ceiling.SharpBasic
import Shepp.Ceiling.SharpDensity

/-!
# A large magnitude, with a one-sided range

The largest magnitude is inserted last. The interval for the rest grows only by the range of the partial
sums, not by twice their largest absolute value.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp | ring)

namespace Insertion

theorem thick_one {a : ℝ} (ha : a ≠ 0) (y h : ℝ) {d1 d2 : ℝ} (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    unif.real {U | -h - d1 < a * U + y ∧ a * U + y < h + d2}
      ≤ unif.real {U | |a * U + y| < h} + (d1 + d2) / (2 * |a|) := by
  obtain ⟨B, hB⟩ : ∃ B : Set ℝ, B = (fun U => a * U) ⁻¹' ((fun w => w + y) ⁻¹'
      (Set.Ico h (h + d2) ∪ Set.Ioc (-h - d1) (-h))) := ⟨_, rfl⟩
  have hsub : {U | -h - d1 < a * U + y ∧ a * U + y < h + d2} ⊆ {U | |a * U + y| < h} ∪ B := by
    intro U hU
    have hU' : -h - d1 < a * U + y ∧ a * U + y < h + d2 := hU
    by_cases h3 : |a * U + y| < h
    · exact Or.inl h3
    · right
      rw [hB]
      show a * U + y ∈ Set.Ico h (h + d2) ∪ Set.Ioc (-h - d1) (-h)
      rw [not_lt] at h3
      rcases le_abs'.1 h3 with h4 | h4
      · exact Or.inr ⟨hU'.1, h4⟩
      · exact Or.inl ⟨h4, hU'.2⟩
  have ha' : 0 < |a| := abs_pos.2 ha
  have hBm : unif B ≤ ENNReal.ofReal ((d1 + d2) / (2 * |a|)) := by
    refine (unif_le _).trans ?_
    rw [hB, Real.volume_preimage_mul_left ha, measure_preimage_add_right]
    calc 2⁻¹ * (ENNReal.ofReal |a⁻¹| * volume (Set.Ico h (h + d2) ∪ Set.Ioc (-h - d1) (-h)))
        ≤ 2⁻¹ * (ENNReal.ofReal |a⁻¹| * (ENNReal.ofReal d2 + ENNReal.ofReal d1)) := by
          gcongr
          refine (measure_union_le _ _).trans (le_of_eq ?_)
          rw [Real.volume_Ico, Real.volume_Ioc]
          congr 2 <;> ring
      _ = ENNReal.ofReal ((d1 + d2) / (2 * |a|)) := by
          rw [← ENNReal.ofReal_add h2 h1, ← ENNReal.ofReal_mul (abs_nonneg _),
            show (2⁻¹ : ENNReal) = ENNReal.ofReal 2⁻¹ by simp,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [abs_inv]
          fsr
  calc unif.real {U | -h - d1 < a * U + y ∧ a * U + y < h + d2}
      ≤ unif.real ({U | |a * U + y| < h} ∪ B) := measureReal_mono hsub
    _ ≤ unif.real {U | |a * U + y| < h} + unif.real B := measureReal_union_le _ _
    _ ≤ _ := by
        have : unif.real B ≤ (d1 + d2) / (2 * |a|) := ENNReal.toReal_le_of_le_ofReal (by positivity) hBm
        linarith

/-- For one order of the other entries, with a shift between `lo` and `hi`. -/
theorem tau_one (n : ℕ) {a : ℝ} (ha : a ≠ 0) (Y h lo hi : ℝ) (hh : 0 ≤ h) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (X E : Fin (n + 1) → ℝ) (hE : ∀ r, lo ≤ E r ∧ E r ≤ hi)
    (hX : ∀ r : Fin (n + 1),
      ((n : ℝ) + 2) * X r = a * (2 * ((r : ℕ) : ℝ) - n) + ((n : ℝ) + 1) * Y + E r) :
    (∑ r : Fin (n + 1), if |X r| < h then (1 : ℝ) else 0) / ((n : ℝ) + 1)
      ≤ unif.real {U | |a * U + Y| < h} + (2 * h + (hi - lo)) / (2 * (((n : ℝ) + 1) * |a|))
        + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha' : 0 < |a| := abs_pos.2 ha
  set d1 := (h + hi) / ((n : ℝ) + 1) with hd1
  set d2 := (h - lo) / ((n : ℝ) + 1) with hd2
  have p1 : 0 ≤ d1 := by positivity
  have p2 : 0 ≤ d2 := div_nonneg (by linarith) hn.le
  have m1 : ((n : ℝ) + 1) * d1 = h + hi := by rw [hd1]; field_simp
  have m2 : ((n : ℝ) + 1) * d2 = h - lo := by rw [hd2]; field_simp
  have step1 : (∑ r : Fin (n + 1), if |X r| < h then (1 : ℝ) else 0) / ((n : ℝ) + 1)
      ≤ (∑ r : Fin (n + 1), if |a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) + (Y + (d1 - d2) / 2)|
          < h + (d1 + d2) / 2 then (1 : ℝ) else 0) / ((n : ℝ) + 1) := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hn.le
    by_cases hr : |X r| < h
    · have key : |a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) + (Y + (d1 - d2) / 2)|
          < h + (d1 + d2) / 2 := by
        obtain ⟨w, hw⟩ : ∃ w, w = a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) := ⟨_, rfl⟩
        have e2 : ((n : ℝ) + 1) * (w + Y) = ((n : ℝ) + 2) * X r - E r := by
          rw [hX r, hw]
          field_simp
          ring
        obtain ⟨x1, x2⟩ := abs_lt.1 hr
        have x1' : ((n : ℝ) + 2) * -h < ((n : ℝ) + 2) * X r :=
          mul_lt_mul_of_pos_left x1 (by positivity)
        have x2' : ((n : ℝ) + 2) * X r < ((n : ℝ) + 2) * h := mul_lt_mul_of_pos_left x2 (by positivity)
        obtain ⟨e3, e4⟩ := hE r
        rw [← hw]
        have u1 : -h - d1 < w + Y := by
          refine lt_of_mul_lt_mul_left (a := (n : ℝ) + 1) ?_ hn.le
          rw [e2]; linarith
        have u2 : w + Y < h + d2 := by
          refine lt_of_mul_lt_mul_left (a := (n : ℝ) + 1) ?_ hn.le
          rw [e2]; linarith
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      rw [ite_eq_left hr, ite_eq_left key]
    · rw [ite_eq_right hr]
      split_ifs <;> norm_num
  refine step1.trans ?_
  refine (grid_le n a (Y + (d1 - d2) / 2) (h + (d1 + d2) / 2)).trans ?_
  have pe : 0 ≤ |a| / ((n : ℝ) + 1) := by positivity
  have hset : {U : ℝ | |a * U + (Y + (d1 - d2) / 2)| < h + (d1 + d2) / 2 + |a| / ((n : ℝ) + 1)}
      = {U | -h - (d1 + |a| / ((n : ℝ) + 1)) < a * U + Y
          ∧ a * U + Y < h + (d2 + |a| / ((n : ℝ) + 1))} := by
    ext U
    simp only [Set.mem_ofPred_eq, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset]
  have e : (d1 + |a| / ((n : ℝ) + 1) + (d2 + |a| / ((n : ℝ) + 1))) / (2 * |a|)
      = (2 * h + (hi - lo)) / (2 * (((n : ℝ) + 1) * |a|)) + 1 / ((n : ℝ) + 1) := by
    rw [hd1, hd2]
    field_simp
    ring
  have := thick_one ha Y h (add_nonneg p1 pe) (add_nonneg p2 pe)
  rw [e] at this
  linarith

/-- The insertion bound with the one-sided range of the partial sums. -/
theorem insertion_one (v : Fin (n + 1 + 1) → ℝ) (hv : ∀ j, v j ≠ 0) (i : Fin (n + 1 + 1))
    {D q : ℝ} (hD : ∀ x, dens (fun j => |others v i j|) x * √(∑ j, others v i j ^ 2) ≤ D)
    (hq : 0 < q) (hκ : ∑ j, others v i j ^ 2 + (∑ j, others v i j) ^ 2
      ≤ 2 * D * q ^ 3 * ((∑ j, others v i j ^ 2) * ((n : ℝ) + 2))) :
    PD v ≤ PC v + |∑ j, v j| * (2 * D * q) / |v i|
      + (|∑ j, v j| + √(2 * (∑ j, others v i j) ^ 2 + 4 * ∑ j, others v i j ^ 2))
        / (((n : ℝ) + 2) * |v i|) + 1 / ((n : ℝ) + 2) := by
  have hw0 : ∀ j, others v i j ≠ 0 := fun j => hv _
  have ha : 0 < |v i| := abs_pos.2 (hv i)
  set w := others v i with hw
  have en : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  let B : Equiv.Perm (Fin (n + 1)) → ℝ := fun τ => mx w τ + mx (fun j => -w j) τ
  have hτ : ∀ τ : Equiv.Perm (Fin (n + 1)),
      (∑ r : Fin (n + 1 + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
          / (((n + 1 : ℕ) : ℝ) + 1)
        ≤ unif.real {U | |v i * U + lin w (wt τ)| < |∑ j, v j|}
          + (2 * |∑ j, v j| + ((∑ j, w j + 2 * mx (fun j => -w j) τ) - (∑ j, w j - 2 * mx w τ)))
            / (2 * ((((n + 1 : ℕ) : ℝ) + 1) * |v i|))
          + 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    intro τ
    have t1 := pre_le_mx w τ (le_refl (n + 1))
    have t2 := pre_le_mx (fun j => -w j) τ (le_refl (n + 1))
    rw [pre_all w τ le_rfl] at t1
    rw [pre_all (fun j => -w j) τ le_rfl, sum_neg_distrib] at t2
    have t3 := mx_nonneg w τ
    have t4 := mx_nonneg (fun j => -w j) τ
    refine tau_one (n + 1) (hv i) (lin w (wt τ)) |∑ j, v j| _ _
      (abs_nonneg _) (by rcases le_total 0 (∑ j, w j) with h | h <;> linarith)
      (by rcases le_total 0 (∑ j, w j) with h | h <;> linarith)
      (fun r => lin v (wt (ins i r τ)))
      (fun r => ∑ j, w j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1))
      (fun r => ?_) (fun r => lin_ins v i r τ)
    have e : ∑ j, w j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1)
        = ∑ j, w j - 2 * pre w τ r := by
      unfold pre
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e]
    have h3 := pre_le_mx w τ (Nat.lt_succ_iff.1 r.2)
    have h4 := pre_le_mx (fun j => -w j) τ (Nat.lt_succ_iff.1 r.2)
    rw [pre_neg] at h4
    constructor <;> linarith
  rw [en] at hτ
  have hPD : PD v = avgPerm (fun τ : Equiv.Perm (Fin (n + 1)) =>
      (∑ r : Fin (n + 1 + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
        / ((n : ℝ) + 2)) := by
    unfold PD
    refine (avgPerm_ins i _).trans (congrArg avgPerm (funext fun τ => ?_))
    rw [en]
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmono : avgPerm (fun τ : Equiv.Perm (Fin (n + 1)) =>
        (∑ r : Fin (n + 1 + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
          / ((n : ℝ) + 2))
      ≤ avgPerm (fun τ : Equiv.Perm (Fin (n + 1)) =>
        unif.real {U | |v i * U + lin w (wt τ)| < |∑ j, v j|}
          + (1 / (((n : ℝ) + 2) * |v i|) * B τ
            + (|∑ j, v j| / (((n : ℝ) + 2) * |v i|) + 1 / ((n : ℝ) + 2)))) :=
    avgPerm_mono fun τ => (hτ τ).trans (le_of_eq (by
      simp only [B]
      field_simp
      ring))
  rw [avgPerm_add, avgPerm_add, avgPerm_const_mul, avgPerm_const] at hmono
  have hΨ := avg_psi_le (n := n + 1) (by omega) v hv i (2 * D * q) (fun z _ => by
    have h := Coupling.interval_le_sharp w hw0 hD hq hκ (z - |v i|) (z + |v i|)
    refine le_trans (le_of_eq ?_) h
    exact congrArg avgPerm (funext fun τ => by split_ifs <;> rfl))
  have hA : avgPerm B ≤ √(2 * (∑ j, w j) ^ 2 + 4 * ∑ j, w j ^ 2) := by
    refine le_trans (le_of_eq ?_) (rng_le (n + 1) w)
    exact avgPerm_add _ _
  have hc : 0 ≤ 1 / (((n : ℝ) + 2) * |v i|) := by positivity
  have hA2 := mul_le_mul_of_nonneg_left hA hc
  have e : (|∑ j, v j| + √(2 * (∑ j, w j) ^ 2 + 4 * ∑ j, w j ^ 2)) / (((n : ℝ) + 2) * |v i|)
      = |∑ j, v j| / (((n : ℝ) + 2) * |v i|)
        + 1 / (((n : ℝ) + 2) * |v i|) * √(2 * (∑ j, w j) ^ 2 + 4 * ∑ j, w j ^ 2) := by ring
  rw [hPD, e]
  linarith

end Insertion

namespace Comparison

open Insertion Coupling

/-- The part of the index `i`, by inserting the larger magnitude `b p` last. -/
theorem part_le_insertion_one {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {i p : Fin (n + 1 + 1 + 1)} (hip : p ≠ i) (hle : b i ≤ b p)
    {D q : ℝ} (hD0 : 0 ≤ D) (hq : 0 < q)
    (hD : D = 77 / 100 ∨ (D = 7 / 10 ∧ (∀ j, b j ≤ b p) ∧ (2 * b p) ^ 2 ≤ 1 - b p ^ 2 - b i ^ 2))
    (hκ : (1 - b p ^ 2 - b i ^ 2) + (b p + b i) ^ 2
      ≤ 2 * D * q ^ 3 * ((1 - b p ^ 2 - b i ^ 2) * ((n : ℝ) + 2))) :
    part b i ≤ (b i * (2 * D * q / b p + 1 / (((n : ℝ) + 2) * b p))
      + (2 / (((n : ℝ) + 2) * b p) + 1 / ((n : ℝ) + 2))) * infl b i := by
  refine part_le b i _ fun e he => ?_
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hip
  obtain ⟨hvne, hvabs, hsq⟩ := signed_facts hb hnorm i e
  set v : Fin (n + 1 + 1) → ℝ := fun j => others b i j * sg (e j) with hv
  have hT : |∑ j, v j| < b i := he
  have hvj : |v j| = b p := by rw [hvabs, others, hj]
  have hbp := hb.1 p
  have hbi := hb.1 i
  have hsq0 : ∑ l, others v j l ^ 2 = 1 - b p ^ 2 - b i ^ 2 := by
    have h1 : ∑ l, v l ^ 2 = v j ^ 2 + ∑ l, others v j l ^ 2 :=
      Fin.sum_univ_succAbove (fun l => v l ^ 2) j
    have h2 : v j ^ 2 = b p ^ 2 := by rw [← sq_abs, hvj]
    linarith
  have hsum : ∑ l, v l = v j + ∑ l, others v j l := Fin.sum_univ_succAbove v j
  have hT0 : |∑ l, others v j l| ≤ b p + b i := by
    have h1 : ∑ l, others v j l = ∑ l, v l - v j := by linarith
    rw [h1]
    refine (abs_sub_le' _ _).trans ?_
    rw [hvj]; linarith
  have hT0sq : (∑ l, others v j l) ^ 2 ≤ (b p + b i) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT0 2
  have hdens : ∀ x, dens (fun l => |others v j l|) x * √(∑ l, others v j l ^ 2) ≤ D := by
    intro x
    have hb' : ∀ l, 0 < |others v j l| := fun l => abs_pos.2 (hvne _)
    have hs : ∑ l, |others v j l| ^ 2 = ∑ l, others v j l ^ 2 := by simp only [sq_abs]
    rcases hD with h | ⟨h, h1, h2⟩
    · rw [h, ← hs]; exact dens_le_77 hb' x
    · rw [h, ← hs]
      refine dens_le_seven hb' (fun l => ?_) x
      rw [hs, hsq0]
      have h3 : 2 * b p ≤ √(1 - b p ^ 2 - b i ^ 2) := Real.le_sqrt_of_sq_le h2
      have h4 : |others v j l| ≤ b p := by
        show |v (j.succAbove l)| ≤ b p
        rw [hvabs]; exact h1 _
      linarith
  have h := insertion_one v hvne j hdens hq (by
    rw [hsq0]
    linarith)
  rw [hvj, hsq0] at h
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : |∑ l, v l| * (2 * D * q) / b p ≤ b i * (2 * D * q / b p) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hT.le (by positivity)
  have hR : √(2 * (∑ l, others v j l) ^ 2 + 4 * (1 - b p ^ 2 - b i ^ 2)) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith [sq_nonneg (b p - b i)]
  have h2 : (|∑ l, v l| + √(2 * (∑ l, others v j l) ^ 2 + 4 * (1 - b p ^ 2 - b i ^ 2)))
        / (((n : ℝ) + 2) * b p)
      ≤ b i * (1 / (((n : ℝ) + 2) * b p)) + 2 / (((n : ℝ) + 2) * b p) := by
    have e1 : b i * (1 / (((n : ℝ) + 2) * b p)) + 2 / (((n : ℝ) + 2) * b p)
        = (b i + 2) / (((n : ℝ) + 2) * b p) := by ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  rw [mul_add]
  linarith

/-- The direct bound for one index, with the density bound `D` for the others. -/
theorem part_le_direct_one {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1)
    (i : Fin (n + 1 + 1)) {D q : ℝ} (hq : 0 < q)
    (hD : D = 77 / 100 ∨ (D = 7 / 10 ∧ (∀ j, b j ≤ b i) ∧ (2 * b i) ^ 2 ≤ 1 - b i ^ 2))
    (hκ : 1 ≤ 2 * D * q ^ 3 * ((1 - b i ^ 2) * ((n : ℝ) + 2))) :
    part b i ≤ (2 * D * q) * infl b i := by
  refine part_le b i _ fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := signed_facts hb hnorm i e
  set v : Fin (n + 1) → ℝ := fun j => others b i j * sg (e j) with hv
  have hT : |∑ j, v j| < b i := he
  have hT2 : (∑ j, v j) ^ 2 ≤ b i ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT.le 2
  have hb' : ∀ l, 0 < |v l| := fun l => abs_pos.2 (h1 _)
  have hs : ∑ l, |v l| ^ 2 = ∑ l, v l ^ 2 := by simp only [sq_abs]
  have h4 := PD_le_sharp v h1 (D := D) (q := q) (fun x => by
      rcases hD with h | ⟨h, h5, h6⟩
      · rw [h, ← hs]; exact dens_le_77 hb' x
      · rw [h, ← hs]
        refine dens_le_seven hb' (fun l => ?_) x
        rw [hs, h3]
        have h7 : 2 * b i ≤ √(1 - b i ^ 2) := Real.le_sqrt_of_sq_le h6
        have h8 : |v l| ≤ b i := by rw [h2]; exact h5 _
        linarith) hq (by rw [h3]; linarith)
  linarith

/-- The direct bound for one index without a restriction on its size. -/
theorem part_le_two_one {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1) {t : ℝ}
    (ht0 : 0 < t) (ht : 1 ≤ t ^ 3 * ((n : ℝ) + 2)) (i : Fin (n + 1 + 1)) :
    part b i ≤ 5602 / 10000 * t + 11203 / 10000 * t * infl b i := by
  classical
  have hS : 0 < 1 - b i ^ 2 := by
    rw [← hnorm, Fin.sum_univ_succAbove _ i, add_sub_cancel_left]
    exact sum_pos (fun j _ => pow_pos (hb.1 _) 2) univ_nonempty
  set S := 1 - b i ^ 2 with hSdef
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  obtain ⟨w, hw⟩ : ∃ w, w = 10911 / 10000 * t := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw3 : 1 ≤ 77 / 100 * w ^ 3 * ((n : ℝ) + 2) := by
    have e : 77 / 100 * w ^ 3 * ((n : ℝ) + 2)
        = 77 / 100 * (10911 / 10000) ^ 3 * (t ^ 3 * ((n : ℝ) + 2)) := by rw [hw]; ring
    rw [e]
    nlinarith
  have hle : part b i ≤ avgSign fun e : Fin (n + 1) → ℝ =>
      1 / (3 * w ^ 2 * (S * ((n : ℝ) + 2))) * (S + lin (others b i) e ^ 2)
        + 308 / 300 * w * (if |lin (others b i) e| < b i then 1 else 0) := by
    refine avgSign_mono fun e => ?_
    split_ifs with h
    swap
    · rw [mul_zero, add_zero]; positivity
    obtain ⟨h1, h2, h3⟩ := signed_facts hb hnorm i e
    set v : Fin (n + 1) → ℝ := fun j => others b i j * sg (e j) with hv
    have hT : lin (others b i) (fun j => sg (e j)) = ∑ j, v j := rfl
    rw [hT]
    rw [← hSdef] at h3
    set X := (S + (∑ j, v j) ^ 2) / (2 * (77 / 100) * S * ((n : ℝ) + 2)) with hX
    have hX0 : 0 < X := by positivity
    set q := X ^ (1 / 3 : ℝ) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hX0 _
    have hq3 : q ^ 3 = X := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    have h4 := PD_le_sharp v h1 (D := 77 / 100) (q := q) (fun x => by
        have := dens_le_77 (b := fun j => |v j|) (fun j => abs_pos.2 (h1 j)) x
        simpa only [sq_abs] using this) hq0 (by
      rw [h3, hq3, hX]
      refine le_of_eq ?_
      field_simp)
    have h5 : q ≤ X / (3 * w ^ 2) + 2 / 3 * w := by
      rw [← hq3]
      have e1 : q ^ 3 / (3 * w ^ 2) + 2 / 3 * w - q = (q - w) ^ 2 * (q + 2 * w) / (3 * w ^ 2) := by
        field_simp; ring
      have : 0 ≤ (q - w) ^ 2 * (q + 2 * w) / (3 * w ^ 2) := by positivity
      linarith
    have e2 : 1 / (3 * w ^ 2 * (S * ((n : ℝ) + 2))) * (S + (∑ j, v j) ^ 2)
        = 2 * (77 / 100) * (X / (3 * w ^ 2)) := by rw [hX]; field_simp
    rw [e2]
    linarith
  refine hle.trans ?_
  rw [avgSign_add, avgSign_mul_left, avgSign_mul_left, avgSign_add, avgSign_const, avgSign_lin_sq]
  have h6 : ∑ j, others b i j ^ 2 = S := by
    rw [hSdef, ← hnorm, Fin.sum_univ_succAbove _ i, add_sub_cancel_left]; rfl
  rw [h6]
  have h7 : 1 / (3 * w ^ 2 * (S * ((n : ℝ) + 2))) * (S + S) = 2 / (3 * w ^ 2 * ((n : ℝ) + 2)) := by
    field_simp
    norm_num
  rw [h7]
  have h8 : 2 / (3 * w ^ 2 * ((n : ℝ) + 2)) ≤ 154 / 300 * w := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e : avgSign (fun e : Fin (n + 1) → ℝ => if |lin (others b i) e| < b i then (1 : ℝ) else 0)
      = infl b i := rfl
  rw [e]
  have hI := infl_nonneg b i
  have h9 : 308 / 300 * w * infl b i ≤ 11203 / 10000 * t * infl b i := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    rw [hw]; linarith
  have h10 : 154 / 300 * w ≤ 5602 / 10000 * t := by rw [hw]; linarith
  linarith

/-- The sum of the parts when each is linear in the magnitude. -/
theorem sum_part_all (hm : 64 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : ∀ i, part b i ≤ (b i * X + Y) * infl b i) :
    ∑ i, part b i ≤ X + Y * (81 / 100 * √(m : ℝ)) := by
  refine (sum_le_sum fun i _ => h i).trans ?_
  have e : ∑ i, (b i * X + Y) * infl b i = X * ∑ i, b i * infl b i + Y * ∑ i, infl b i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  have h1 := sum_mul_infl_le hb univ hnorm.le
  rw [Real.sqrt_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hX
  have h3 := mul_le_mul_of_nonneg_left (Sharp.sum_infl_le_sharp hm hb) hY
  linarith

set_option maxHeartbeats 1600000 in
/-- The comparison when the largest magnitude is at least `r`. -/
theorem large_bound_one (hm : 64 ≤ n + 1 + 1) {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {t r K : ℝ} (ht0 : 0 < t) (ht : 1 ≤ t ^ 3 * ((n : ℝ) + 2))
    {p : Fin (n + 1 + 1 + 1)} (hp : ∀ i, b i ≤ b p) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hr : r ≤ b p)
    (hK1 : 527 / 100 ≤ K) (hK2 : 12516 / 10000 * (1 / r + 2 * r) ≤ K) :
    ∑ i, part b i ≤ t * K + 1 / (((n : ℝ) + 2) * r)
      + (2 / (((n : ℝ) + 2) * r) + 1 / ((n : ℝ) + 2)) * (81 / 100 * √((n : ℝ) + 2)) := by
  classical
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have eN : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have ha := hb.1 p
  set a := b p with hadef
  set N := (n : ℝ) + 2 with hNdef
  have hrest : ∑ i ∈ univ.erase p, b i ^ 2 = 1 - a ^ 2 := by
    rw [← hnorm, ← add_sum_erase univ (fun i => b i ^ 2) (mem_univ p)]; ring
  have hpair : ∀ i, i ≠ p → b i ^ 2 ≤ 1 - a ^ 2 := by
    intro i hi
    rw [← hrest]
    exact single_le_sum (f := fun i => b i ^ 2) (fun i _ => sq_nonneg _)
      (mem_erase.2 ⟨hi, mem_univ _⟩)
  have h1a : 1 / a ≤ 1 / r := one_div_le_one_div_of_le hr0 hr
  have hYa : 2 / (N * a) + 1 / N ≤ 2 / (N * r) + 1 / N := by gcongr
  have hYb : 1 / (N * a) ≤ 1 / (N * r) := by gcongr
  have hY0 : 0 ≤ 2 / (N * a) + 1 / N := by positivity
  have hbi2 : ∀ i, b i ^ 2 ≤ a ^ 2 := fun i => pow_le_pow_left₀ (hb.1 i).le (hp i) 2
  -- the cube root for small `a`
  have cube : ∀ y z : ℝ, 0 ≤ y → y ≤ 1 / 4 → 0 ≤ z → z ≤ y →
      1 - y - z + 4 * y ≤ (1 + 2 * y) ^ 3 * (1 - y - z) := by
    intro y z hy0 hy hz0 hz
    have e4 : 4 * y ≤ ((1 + 2 * y) ^ 3 - 1) * (1 - 2 * y) := by
      have e : ((1 + 2 * y) ^ 3 - 1) * (1 - 2 * y) - 4 * y = 2 * y * (1 - 8 * y ^ 2 - 8 * y ^ 3) := by
        ring
      have h2 : y ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hy0 hy 2
      have h3 : y ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hy0 hy 3
      have h4 : 0 ≤ 1 - 8 * y ^ 2 - 8 * y ^ 3 := by linarith
      have := mul_nonneg (mul_nonneg two_pos.le hy0) h4
      linarith
    have e5 : 0 ≤ (1 + 2 * y) ^ 3 - 1 := by nlinarith [mul_nonneg hy0 hy0, pow_nonneg hy0 3]
    have e6 := mul_le_mul_of_nonneg_left (show 1 - 2 * y ≤ 1 - y - z by linarith) e5
    linarith
  -- both cases with all indices alike
  have main : ∀ D c : ℝ, 0 < c → 0 < D → 1 ≤ 2 * D * c ^ 3 → a ^ 2 ≤ 1 / 4 →
      (D = 77 / 100 ∨ (D = 7 / 10 ∧ a ^ 2 ≤ 1 / 6)) →
      ∑ i, part b i ≤ t * (2 * D * c * (1 / a + 2 * a)) + 1 / (N * a)
        + (2 / (N * a) + 1 / N) * (81 / 100 * √N) := by
    intro D c hc hD0 hc3 ha4 hD
    have hq : 0 < c * t * (1 + 2 * a ^ 2) := by positivity
    have e7 : 1 ≤ 2 * D * c ^ 3 * (t ^ 3 * N) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ _ := mul_le_mul hc3 ht zero_le_one (by positivity)
    have h := sum_part_all (m := n + 1 + 1) hm hb hnorm
      (X := 2 * D * (c * t * (1 + 2 * a ^ 2)) / a + 1 / (N * a)) (Y := 2 / (N * a) + 1 / N)
      (by positivity) hY0 (fun i => by
        by_cases hi : i = p
        · subst hi
          have h2 := part_le_direct_one hb hnorm i hq (D := D) (by
              rcases hD with h | ⟨h, h3⟩
              · exact Or.inl h
              · exact Or.inr ⟨h, hp, by rw [← hadef]; nlinarith⟩) (by
            have eN' : ((n + 1 : ℕ) : ℝ) + 2 = N + 1 := by rw [hNdef]; push_cast; ring
            rw [eN', ← hadef]
            have h3 := cube (a ^ 2) 0 (sq_nonneg _) ha4 le_rfl (sq_nonneg _)
            have h4 : 0 < 1 - a ^ 2 := by linarith
            have h5 : 1 ≤ (1 + 2 * a ^ 2) ^ 3 * (1 - a ^ 2) := by
              have : 0 ≤ a ^ 2 := sq_nonneg _
              linarith
            calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ (2 * D * c ^ 3 * (t ^ 3 * N)) * ((1 + 2 * a ^ 2) ^ 3 * (1 - a ^ 2)) :=
                mul_le_mul e7 h5 zero_le_one (by positivity)
              _ ≤ (2 * D * c ^ 3 * (t ^ 3 * (N + 1))) * ((1 + 2 * a ^ 2) ^ 3 * (1 - a ^ 2)) := by
                gcongr
                linarith
              _ = _ := by ring)
          refine h2.trans (mul_le_mul_of_nonneg_right ?_ (infl_nonneg b i))
          rw [← hadef]
          have e : a * (2 * D * (c * t * (1 + 2 * a ^ 2)) / a + 1 / (N * a)) + (2 / (N * a) + 1 / N)
              = 2 * D * (c * t * (1 + 2 * a ^ 2)) + (a * (1 / (N * a)) + (2 / (N * a) + 1 / N)) := by
            field_simp
            ring
          rw [e]
          have : 0 ≤ a * (1 / (N * a)) + (2 / (N * a) + 1 / N) := by positivity
          linarith
        · refine part_le_insertion_one hb hnorm (Ne.symm hi) (hp i) hD0.le hq (by
              rcases hD with h | ⟨h, h3⟩
              · exact Or.inl h
              · refine Or.inr ⟨h, hp, ?_⟩
                rw [← hadef]; nlinarith [hbi2 i]) ?_
          rw [← hadef]
          have h3 := cube (a ^ 2) (b i ^ 2) (sq_nonneg _) ha4 (sq_nonneg _) (hbi2 i)
          have h4 : (a + b i) ^ 2 ≤ 4 * a ^ 2 := by nlinarith [hp i, hb.1 i]
          have h5 : 0 ≤ (1 + 2 * a ^ 2) ^ 3 * (1 - a ^ 2 - b i ^ 2) :=
            mul_nonneg (by positivity) (by linarith [hbi2 i])
          calc 1 - a ^ 2 - b i ^ 2 + (a + b i) ^ 2 ≤ 1 * ((1 + 2 * a ^ 2) ^ 3 * (1 - a ^ 2 - b i ^ 2)) := by
                linarith
            _ ≤ (2 * D * c ^ 3 * (t ^ 3 * N)) * ((1 + 2 * a ^ 2) ^ 3 * (1 - a ^ 2 - b i ^ 2)) :=
                mul_le_mul_of_nonneg_right e7 h5
            _ = _ := by ring)
    rw [eN] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hYw : (2 / (N * a) + 1 / N) * (81 / 100 * √N) ≤ (2 / (N * r) + 1 / N) * (81 / 100 * √N) := by
    gcongr
  rcases le_or_gt (a ^ 2) (1 / 6) with h6 | h6
  · have h := main (7 / 10) (894 / 1000) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (Or.inr ⟨rfl, h6⟩)
    have e : 1 / a + 2 * a ≤ 1 / r + 2 * r := by
      have h2 : (1 / r + 2 * r) - (1 / a + 2 * a) = (a - r) * (1 - 2 * (a * r)) / (a * r) := by
        field_simp; ring
      have h3 : a * r ≤ 1 / 6 := by nlinarith
      have : 0 ≤ (a - r) * (1 - 2 * (a * r)) / (a * r) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have h2 : t * (2 * (7 / 10) * (894 / 1000) * (1 / a + 2 * a)) ≤ t * K := by
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      have := mul_le_mul_of_nonneg_left e (by norm_num : (0 : ℝ) ≤ 12516 / 10000)
      linarith
    linarith
  rcases le_or_gt (a ^ 2) (1 / 4) with h4 | h4
  · have h := main (77 / 100) (866 / 1000) (by norm_num) (by norm_num) (by norm_num) h4 (Or.inl rfl)
    have ha4 : 408 / 1000 ≤ a := by nlinarith
    have ha5 : a ≤ 1 / 2 := by nlinarith
    have e : 1 / a + 2 * a ≤ 327 / 100 := by
      have : 1 / a ≤ 1000 / 408 := by
        rw [div_le_div_iff₀ ha (by norm_num)]; linarith
      have h2 : 327 / 100 - (1 / a + 2 * a) = (327 / 100 * a - 1 - 2 * a ^ 2) / a := by
        field_simp
        ring
      have h3 : 0 ≤ 327 / 100 * a - 1 - 2 * a ^ 2 := by nlinarith
      have := div_nonneg h3 ha.le
      linarith
    have h2 : t * (2 * (77 / 100) * (866 / 1000) * (1 / a + 2 * a)) ≤ t * K := by
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      linarith
    linarith
  -- the largest magnitude is above 1/2
  have ha2 : 1 / 2 < a := by nlinarith
  have hpos : 0 < 1 - a ^ 2 := by
    rw [← hrest]
    obtain ⟨i, hi⟩ : ∃ i, i ≠ p := exists_ne p
    exact sum_pos (fun i _ => pow_pos (hb.1 i) 2) ⟨i, mem_erase.2 ⟨hi, mem_univ _⟩⟩
  set D := 1 - a ^ 2 with hD
  have hD1 : D ≤ 1 := by rw [hD]; nlinarith [sq_nonneg a]
  set s := √D with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = D := Real.sq_sqrt hpos.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hD1
  set X := 21175 / 10000 * t / (s * a) with hX
  have hX0 : 0 ≤ X := by positivity
  set Y := 2 / (N * a) + 1 / N with hY
  set F := (univ.erase p).filter fun i => D / 2 < b i ^ 2 with hF
  have hFcard : #F ≤ 1 := by
    by_contra hc
    rw [not_le, one_lt_card] at hc
    obtain ⟨i, hi, j, hj, hij⟩ := hc
    rw [hF, mem_filter] at hi hj
    have h1 : ∑ l ∈ ({i, j} : Finset _), b l ^ 2 ≤ ∑ l ∈ univ.erase p, b l ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (by
        intro l hl
        rcases mem_insert.1 hl with rfl | hl
        · exact hi.1
        · rw [mem_singleton.1 hl]; exact hj.1) fun l _ _ => sq_nonneg _
    rw [sum_pair hij, hrest] at h1
    linarith [hi.2, hj.2]
  obtain ⟨c, hcp, hcF, hcR⟩ : ∃ c : Fin (n + 1 + 1 + 1) → ℝ, c p = 11203 / 10000 * t ∧
      (∀ i, i ≠ p → D / 2 < b i ^ 2 → c i = 17 / 10 * t) ∧
      (∀ i, i ≠ p → ¬ D / 2 < b i ^ 2 → c i = X * b i) :=
    ⟨fun i => if i = p then 11203 / 10000 * t else if D / 2 < b i ^ 2 then 17 / 10 * t else X * b i,
      by simp, fun i h1 h2 => by simp [h1, h2], fun i h1 h2 => by simp [h1, h2]⟩
  have hc2 : ∑ i, c i ^ 2 ≤ (47 / 10 * t) ^ 2 := by
    rw [← add_sum_erase univ (fun i => c i ^ 2) (mem_univ p),
      ← sum_filter_add_sum_filter_not (univ.erase p) (fun i => D / 2 < b i ^ 2), ← hF, hcp]
    have h1 : ∑ i ∈ F, c i ^ 2 ≤ (17 / 10 * t) ^ 2 := by
      have : ∀ i ∈ F, c i ^ 2 ≤ (17 / 10 * t) ^ 2 := fun i hi => by
        rw [hF, mem_filter] at hi
        rw [hcF i (ne_of_mem_erase hi.1) hi.2]
      refine (sum_le_card_nsmul F _ _ this).trans ?_
      rw [nsmul_eq_mul]
      have : (#F : ℝ) ≤ 1 := by exact_mod_cast hFcard
      exact mul_le_of_le_one_left (by positivity) this
    have h2 : ∑ i ∈ (univ.erase p).filter (fun i => ¬ D / 2 < b i ^ 2), c i ^ 2 ≤ X ^ 2 * D := by
      have e : X ^ 2 * D = ∑ i ∈ univ.erase p, X ^ 2 * b i ^ 2 := by rw [← mul_sum, hrest]
      rw [e]
      refine le_trans (sum_le_sum fun i hi => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity)
      rw [mem_filter] at hi
      rw [hcR i (ne_of_mem_erase hi.1) hi.2, mul_pow]
    have h3 : X ^ 2 * D = (21175 / 10000 * t) ^ 2 * (1 / a ^ 2) := by
      rw [hX, ← hs2]; field_simp
    have h5 : 1 / a ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h6 : (21175 / 10000 * t) ^ 2 * (1 / a ^ 2) ≤ (21175 / 10000 * t) ^ 2 * 4 := by gcongr
    have h7 : 0 < t ^ 2 := by positivity
    nlinarith
  have hcI : ∑ i, c i * infl b i ≤ 47 / 10 * t := by
    refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ c (infl b)).trans ?_) (by positivity)
    have h1 := sum_infl_sq_le hb
    have h2 : 0 ≤ ∑ i, infl b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h3 : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    calc _ ≤ (∑ i, c i ^ 2) * 1 := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ _ := by rw [mul_one]; exact hc2
  have hpart : ∀ i, part b i ≤ (if i = p then 5602 / 10000 * t else 0) + c i * infl b i
      + (b i * (1 / (N * a)) + Y) * infl b i := by
    intro i
    have hI := infl_nonneg b i
    have hbi := hb.1 i
    have hZ : 0 ≤ (b i * (1 / (N * a)) + Y) * infl b i := by positivity
    by_cases hi : i = p
    · subst hi
      rw [ite_eq_left rfl, hcp]
      have h1 := part_le_two_one hb hnorm (n := n + 1) ht0 (by
        have eN' : ((n + 1 : ℕ) : ℝ) + 2 = N + 1 := by rw [hNdef]; push_cast; ring
        rw [eN']
        have : 0 < t ^ 3 := by positivity
        linarith) i
      linarith
    rw [ite_eq_right hi, zero_add]
    have hb2 : b i ^ 2 ≤ 1 / 2 := by linarith [hbi2 i, hpair i hi]
    by_cases hiF : D / 2 < b i ^ 2
    · rw [hcF i hi hiF]
      have h1 := part_le_direct_one hb hnorm (n := n + 1) i (D := 77 / 100)
        (q := 866 / 1000 * t * (1 + 27 / 50 * b i ^ 2)) (by positivity) (Or.inl rfl) (by
        have eN' : ((n + 1 : ℕ) : ℝ) + 2 = N + 1 := by rw [hNdef]; push_cast; ring
        rw [eN']
        set y := b i ^ 2 with hy
        have hy0 : 0 ≤ y := sq_nonneg _
        have h5 : 1 ≤ (1 + 27 / 50 * y) ^ 3 * (1 - y) := by
          have e1 : (1 + 27 / 50 * y) ^ 3 * (1 - y) - 1
              = y * (31 / 50 - 1863 / 2500 * y - 89667 / 125000 * y ^ 2 - 19683 / 125000 * y ^ 3) := by
            ring
          have e2 : y ^ 2 ≤ 1 / 4 := by nlinarith
          have e3 : y ^ 3 ≤ 1 / 8 := by nlinarith
          have e4 : 0 ≤ 31 / 50 - 1863 / 2500 * y - 89667 / 125000 * y ^ 2
              - 19683 / 125000 * y ^ 3 := by linarith
          have := mul_nonneg hy0 e4
          linarith
        have h6 : 1 ≤ 2 * (77 / 100) * (866 / 1000) ^ 3 * (t ^ 3 * (N + 1)) := by
          have h3 : 0 < t ^ 3 := by positivity
          have : 1 ≤ 2 * (77 / 100) * (866 / 1000 : ℝ) ^ 3 := by norm_num
          nlinarith
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ _ := mul_le_mul h6 h5 zero_le_one (by positivity)
          _ = _ := by ring)
      have h3 : 2 * (77 / 100) * (866 / 1000 * t * (1 + 27 / 50 * b i ^ 2)) ≤ 17 / 10 * t := by
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 hI
      linarith
    · rw [hcR i hi hiF]
      rw [not_lt] at hiF
      have h1 := part_le_insertion_one hb hnorm (Ne.symm hi) (hp i) (D := 77 / 100) (q := 1375 / 1000 * t / s)
        (by norm_num) (by positivity) (Or.inl rfl) (by
          rw [← hadef, ← hD, ← hNdef]
          have hS0 : D / 2 ≤ D - b i ^ 2 := by linarith
          have e1 : (a + b i) ^ 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (a - 2 * b i)]
          have e2 : D - b i ^ 2 + (a + b i) ^ 2 ≤ 4 / D * (D - b i ^ 2) := by
            have e3 : 3 / 2 ≤ 3 / D * (D - b i ^ 2) := by
              calc (3 : ℝ) / 2 = 3 / D * (D / 2) := by field_simp
                _ ≤ _ := by gcongr
            have e4 : D - b i ^ 2 ≤ 1 / D * (D - b i ^ 2) := by
              refine le_mul_of_one_le_left (by linarith) ?_
              rw [le_div_iff₀ hpos]; linarith
            have e5 : 4 / D * (D - b i ^ 2) = 3 / D * (D - b i ^ 2) + 1 / D * (D - b i ^ 2) := by ring
            linarith
          have e6 : 4 / D ≤ 4 / s ^ 3 := by
            have : s ^ 3 ≤ D := by rw [← hs2]; nlinarith [sq_nonneg s]
            gcongr
          have e7 : 2 * (77 / 100) * (1375 / 1000 * t / s) ^ 3 * ((D - b i ^ 2) * N)
              = 2 * (77 / 100) * (1375 / 1000) ^ 3 / s ^ 3 * (D - b i ^ 2) * (t ^ 3 * N) := by ring
          have e8 : 4 / s ^ 3 ≤ 2 * (77 / 100) * (1375 / 1000) ^ 3 / s ^ 3 := by gcongr; norm_num
          have e9 : 0 ≤ D - b i ^ 2 := by linarith
          rw [e7]
          calc _ ≤ 2 * (77 / 100) * (1375 / 1000) ^ 3 / s ^ 3 * (D - b i ^ 2) * 1 := by
                rw [mul_one]
                exact e2.trans (mul_le_mul_of_nonneg_right (e6.trans e8) e9)
            _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity))
      rw [← hadef, ← hNdef, ← hY] at h1
      refine h1.trans (le_of_eq ?_)
      rw [hX]
      field_simp
      ring
  refine (sum_le_sum fun i _ => hpart i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ p, ite_eq_left (mem_univ p)]
  have h1 : ∑ i, (b i * (1 / (N * a)) + Y) * infl b i
      = 1 / (N * a) * ∑ i, b i * infl b i + Y * ∑ i, infl b i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 := sum_mul_infl_le hb univ hnorm.le
  rw [Real.sqrt_one] at h2
  have h3 := Sharp.sum_infl_le_sharp hm hb
  rw [eN] at h3
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (N * a))
  have h6 := mul_le_mul_of_nonneg_left h3 hY0
  have h7 := mul_le_mul_of_nonneg_left hK1 ht0.le
  rw [h1]
  linarith

end Comparison

end Shepp
