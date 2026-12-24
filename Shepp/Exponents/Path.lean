import Shepp.Exponents.Crossings

/-!
# One more kick at a random time

`meanCross_succ`: the recursion of the mean number of passages when one magnitude is removed. The kick
`j` comes at time `1 - |w j|`, so the last kick is the one with the smallest `|w j|`. Given that it is
kick `i` and that `|w i| = a`, the others are uniform on `a ≤ |w j| ≤ 1`; we write them as `stretch a`
of independent uniform variables. Up to the scale `1 - a` the path before the last kick is that of the
list without `b i`.
-/

open MeasureTheory Finset

namespace Shepp

open ContinuousModel

variable {m N : ℕ}

namespace LastKick

/-! ### Alternating sequences, one point at a time -/

/-- There is an alternating sequence of `s + 1` points of `A` that ends at `q`. -/
def AltTo (X : ℝ → ℝ) (A : Set ℝ) : ℕ → ℝ → Prop
  | 0, q => q ∈ A
  | s + 1, q => q ∈ A ∧ ∃ p, p < q ∧ AltTo X A s p ∧ X p * X q < 0

variable {X Y : ℝ → ℝ} {A B : Set ℝ}

theorem AltTo.mem : ∀ {s : ℕ} {q : ℝ}, AltTo X A s q → q ∈ A
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem altTo_of_seq : ∀ (s : ℕ) (r : Fin (s + 1) → ℝ), StrictMono r → (∀ i, r i ∈ A) →
    (∀ i : Fin s, X (r i.castSucc) * X (r i.succ) < 0) → AltTo X A s (r (Fin.last s))
  | 0, _, _, h, _ => h _
  | s + 1, r, h1, h2, h3 => ⟨h2 _, r (Fin.last s).castSucc, h1 (Fin.castSucc_lt_last _),
      altTo_of_seq s (fun i => r i.castSucc) (h1.comp Fin.strictMono_castSucc) (fun _ => h2 _)
        fun i => h3 i.castSucc, h3 (Fin.last s)⟩

theorem seq_of_altTo : ∀ (s : ℕ) (q : ℝ), AltTo X A s q → ∃ r : Fin (s + 1) → ℝ, StrictMono r ∧
    (∀ i, r i ∈ A) ∧ (∀ i : Fin s, X (r i.castSucc) * X (r i.succ) < 0) ∧ r (Fin.last s) = q
  | 0, q, h => ⟨fun _ => q, fun i j h => absurd h (by omega), fun _ => h, fun i => i.elim0, rfl⟩
  | s + 1, q, ⟨hq, p, hpq, hp, hX⟩ => by
    obtain ⟨r, h1, h2, h3, h4⟩ := seq_of_altTo s p hp
    have e1 : ∀ i : Fin (s + 1), (Fin.snoc (α := fun _ => ℝ) r q : Fin (s + 2) → ℝ) i.castSucc = r i :=
      fun i => Fin.snoc_castSucc (α := fun _ => ℝ) q r i
    have e2 : (Fin.snoc (α := fun _ => ℝ) r q : Fin (s + 2) → ℝ) (Fin.last (s + 1)) = q :=
      Fin.snoc_last (α := fun _ => ℝ) q r
    refine ⟨Fin.snoc (α := fun _ => ℝ) r q, Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_,
      fun i => ?_, e2⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [e1, Fin.succ_last, e2, h4]
        exact hpq
      · rw [e1, Fin.succ_castSucc, e1]
        exact h1 Fin.castSucc_lt_succ
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [e2]
        exact hq
      · rw [e1]
        exact h2 i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [e1, Fin.succ_last, e2, h4]
        exact hX
      · rw [e1, Fin.succ_castSucc, e1]
        exact h3 i

theorem alternates_iff {s : ℕ} : Alternates X A s ↔ ∃ q, AltTo X A s q := by
  constructor
  · rintro ⟨r, h1, h2, h3⟩
    exact ⟨_, altTo_of_seq s r h1 h2 h3⟩
  · rintro ⟨q, h⟩
    obtain ⟨r, h1, h2, h3, -⟩ := seq_of_altTo s q h
    exact ⟨r, h1, h2, h3⟩

theorem AltTo.mono (hAB : A ⊆ B) : ∀ {s : ℕ} {q : ℝ}, AltTo X A s q → AltTo X B s q
  | 0, _, h => hAB h
  | _ + 1, _, ⟨hq, p, hpq, hp, hX⟩ => ⟨hAB hq, p, hpq, hp.mono hAB, hX⟩

theorem AltTo.restrict {T : ℝ} : ∀ {s : ℕ} {q : ℝ}, AltTo X (Set.Ioi 0) s q → q ≤ T →
    AltTo X (Set.Ioc 0 T) s q
  | 0, _, h, hT => ⟨h, hT⟩
  | _ + 1, _, ⟨hq, p, hpq, hp, hX⟩, hT => ⟨⟨hq, hT⟩, p, hpq, hp.restrict (hpq.le.trans hT), hX⟩

/-- If the last points from `T` on lie on the side of `X T`, then they can be replaced by `T`. -/
theorem AltTo.cut {T : ℝ} (hT : 0 < T) {s : ℕ} {q : ℝ} (h : AltTo X (Set.Ioi 0) s q)
    (hs : ∀ r, T ≤ r → r ≤ q → 0 < X r * X T) : ∃ q', AltTo X (Set.Ioc 0 T) s q' := by
  rcases le_or_gt q T with hq | hq
  · exact ⟨q, h.restrict hq⟩
  refine ⟨T, ?_⟩
  cases s with
  | zero => exact ⟨hT, le_rfl⟩
  | succ s =>
    obtain ⟨-, p, hpq, hp, hX⟩ := h
    have h1 := hs q hq.le le_rfl
    have h2 : X p * X T < 0 := by
      by_contra h2
      have h3 : 0 ≤ X p * X T * (X q * X T) := mul_nonneg (not_lt.1 h2) h1.le
      have h4 : X T ≠ 0 := by
        rintro h4
        rw [h4, mul_zero] at h1
        exact lt_irrefl _ h1
      nlinarith [mul_neg_of_neg_of_pos hX (mul_self_pos.2 h4)]
    have h3 : p < T := by
      by_contra h3
      exact lt_asymm h2 (hs p (not_lt.1 h3) hpq.le)
    exact ⟨⟨hT, le_rfl⟩, p, h3, hp.restrict h3.le, h2⟩

/-- A path that is linear from time `T` on passes through `0` after `T` at most once. -/
theorem crossings_split {T σ : ℝ} (hT : 0 < T) (h0 : X T ≠ 0) (hσ : σ ≠ 0)
    (hX : ∀ r, T ≤ r → X r = X T + (r - T) * σ)
    (hbd : BddAbove {s | Alternates X (Set.Ioc 0 T) s}) :
    crossings X (Set.Ioi 0) = crossings X (Set.Ioc 0 T) + if X T * σ < 0 then 1 else 0 := by
  have hk : Alternates X (Set.Ioc 0 T) (crossings X (Set.Ioc 0 T)) :=
    Nat.sSup_mem (s := {s | Alternates X (Set.Ioc 0 T) s})
      ⟨0, alternates_iff.2 ⟨T, hT, le_rfl⟩⟩ hbd
  have hle : ∀ s, Alternates X (Set.Ioc 0 T) s → s ≤ crossings X (Set.Ioc 0 T) := fun s hs =>
    le_csSup hbd hs
  have hsub : Set.Ioc 0 T ⊆ Set.Ioi 0 := fun x hx => hx.1
  have h02 : 0 < X T * X T := mul_self_pos.2 h0
  have hXT : ∀ r, T ≤ r → X r * X T = X T * X T + (r - T) * (X T * σ) := fun r hr => by
    rw [hX r hr]
    ring
  split_ifs with hs
  · -- a late time, when the sign has changed
    obtain ⟨R, hR1, hR2⟩ : ∃ R, T < R ∧ X R * X T < 0 := by
      have h1 : 0 < 2 * (X T * X T) / -(X T * σ) := div_pos (by linarith) (by linarith)
      refine ⟨T + 2 * (X T * X T) / -(X T * σ), by linarith, ?_⟩
      have h2 : (T + 2 * (X T * X T) / -(X T * σ) - T) * (X T * σ) = -(2 * (X T * X T)) := by
        rw [add_sub_cancel_left, div_neg, neg_mul, div_mul_cancel₀ _ hs.ne]
      rw [hXT _ (by linarith), h2]
      linarith
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := alternates_iff.1 hk
      refine alternates_iff.2 ?_
      have hqT := hq.mem
      by_cases h : X q * X T < 0
      · have hne : q ≠ T := by
          rintro rfl
          exact lt_asymm h h02
        exact ⟨T, hT, q, lt_of_le_of_ne hqT.2 hne, hq.mono hsub, h⟩
      · rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
        · refine ⟨R, hT.trans hR1, q, hqT.2.trans_lt hR1, hq.mono hsub, ?_⟩
          by_contra h3
          have h4 := mul_nonneg (not_lt.1 h3) h02.le
          nlinarith [mul_neg_of_pos_of_neg h' hR2]
        · -- `X q = 0` is possible only without earlier points
          have h' : X q = 0 := (mul_eq_zero.1 h'.symm).resolve_right h0
          generalize crossings X (Set.Ioc 0 T) = k at hq
          cases k with
          | zero => exact ⟨R, hT.trans hR1, T, hR1, hT, by rwa [mul_comm]⟩
          | succ k =>
            obtain ⟨-, p, -, -, h3⟩ := hq
            rw [h', mul_zero] at h3
            exact absurd h3 (lt_irrefl _)
    · intro s hs'
      cases s with
      | zero => exact Nat.zero_le _
      | succ s =>
        obtain ⟨q, hq0, p, hpq, hp, hpq'⟩ := alternates_iff.1 hs'
        refine Nat.succ_le_succ (hle s (alternates_iff.2 (hp.cut hT fun r h1 h2 => ?_)))
        have hTp := h1.trans h2
        have e1 := hXT r h1
        have e2 := hXT p hTp
        have e3 := hXT q (hTp.trans hpq.le)
        have h3 : 0 < X p * X T := by
          by_contra h3
          have h4 : X q * X T ≤ X p * X T := by
            rw [e2, e3]
            nlinarith
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h3) (h4.trans (not_lt.1 h3)),
            mul_neg_of_neg_of_pos hpq' h02]
        rw [e1]
        rw [e2] at h3
        nlinarith
  · have hs : 0 < X T * σ := lt_of_le_of_ne (not_lt.1 hs) (mul_ne_zero h0 hσ).symm
    rw [add_zero]
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := alternates_iff.1 hk
      exact alternates_iff.2 ⟨q, hq.mono hsub⟩
    · intro s hs'
      obtain ⟨q, hq⟩ := alternates_iff.1 hs'
      refine hle s (alternates_iff.2 (hq.cut hT fun r h1 _ => ?_))
      rw [hXT r h1]
      have := mul_nonneg (sub_nonneg.2 h1) hs.le
      linarith

/-- Increasing changes of time and positive factors keep alternating sequences. -/
theorem alternates_map {f : ℝ → ℝ} (hf : StrictMono f) (hAB : ∀ r ∈ A, f r ∈ B)
    (h : ∀ r ∈ A, ∃ k, 0 < k ∧ X (f r) = k * Y r) {s : ℕ} (hs : Alternates Y A s) :
    Alternates X B s := by
  obtain ⟨r, h1, h2, h3⟩ := hs
  refine ⟨fun i => f (r i), hf.comp h1, fun i => hAB _ (h2 i), fun i => ?_⟩
  obtain ⟨k, hk, e⟩ := h _ (h2 i.castSucc)
  obtain ⟨k', hk', e'⟩ := h _ (h2 i.succ)
  simp only [e, e']
  calc k * Y (r i.castSucc) * (k' * Y (r i.succ)) = k * k' * (Y (r i.castSucc) * Y (r i.succ)) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos hk hk') (h3 i)

theorem crossings_congr (h : ∀ r ∈ A, X r = Y r) : crossings X A = crossings Y A := by
  unfold crossings
  congr 1
  ext s
  exact ⟨alternates_map (f := id) strictMono_id (fun _ hr => hr) fun r hr => ⟨1, one_pos, by simp [h r hr]⟩,
    alternates_map (f := id) strictMono_id (fun _ hr => hr) fun r hr => ⟨1, one_pos, by simp [h r hr]⟩⟩

theorem crossings_scale {θ : ℝ} (hθ : 0 < θ) (h : ∀ r, X (θ * r) = θ * Y r) :
    crossings X (Set.Ioi 0) = crossings Y (Set.Ioi 0) := by
  unfold crossings
  congr 1
  ext s
  constructor
  · refine alternates_map (f := fun r => θ⁻¹ * r) (fun x y hxy => mul_lt_mul_of_pos_left hxy (inv_pos.2 hθ))
      (fun r hr => mul_pos (inv_pos.2 hθ) hr) fun r _ => ⟨θ⁻¹, inv_pos.2 hθ, ?_⟩
    have := h (θ⁻¹ * r)
    rw [mul_inv_cancel_left₀ hθ.ne'] at this
    rw [this, inv_mul_cancel_left₀ hθ.ne']
  · exact alternates_map (f := fun r => θ * r) (fun x y hxy => mul_lt_mul_of_pos_left hxy hθ)
      (fun r hr => mul_pos hθ hr) fun r _ => ⟨θ, hθ, h r⟩

theorem crossings_eq_zero (h : ∀ r r', 0 ≤ X r * X r') : crossings X A = 0 := by
  refine Nat.le_zero.1 (csSup_le' fun s hs => ?_)
  cases s with
  | zero => exact le_rfl
  | succ s =>
    obtain ⟨r, -, -, h3⟩ := hs
    exact absurd (h3 0) (h _ _).not_gt

/-! ### The path -/

theorem sn_mul_abs (x : ℝ) : sn x * |x| = x := by
  rcases le_or_gt 0 x with h | h
  · rw [sn_of_nonneg h, abs_of_nonneg h, one_mul]
  · rw [sn_of_neg h, abs_of_neg h]
    ring

/-- After time one the path is linear. -/
theorem path_late (b w : Fin N → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    path b w r = lin b w + (r - 1) * sig b w := by
  unfold path sig lin
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [max_eq_left (by linarith [abs_nonneg (w j)])]
  linear_combination b j * sn_mul_abs (w j)

/-- Maps `[0, 1]` onto `[a, 1]` and `[-1, 0)` onto `[-1, -a)`. -/
noncomputable def stretch (a x : ℝ) : ℝ := (1 - a) * x + a * sn x

theorem sn_stretch {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (x : ℝ) : sn (stretch a x) = sn x := by
  unfold stretch
  rcases le_or_gt 0 x with h | h
  · rw [sn_of_nonneg h, sn_of_nonneg (by nlinarith)]
  · rw [sn_of_neg h, sn_of_neg (by nlinarith)]

theorem abs_stretch {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (x : ℝ) :
    |stretch a x| = (1 - a) * |x| + a := by
  unfold stretch
  rcases le_or_gt 0 x with h | h
  · rw [sn_of_nonneg h, abs_of_nonneg h, abs_of_nonneg (by nlinarith), mul_one]
  · rw [sn_of_neg h, abs_of_neg h, abs_of_neg (by nlinarith)]
    ring

@[fun_prop]
theorem measurable_stretch (a : ℝ) : Measurable (stretch a) := by
  unfold stretch
  fun_prop

/-- The path whose last kick is `i`, on the time scale of the last kick. -/
theorem path_stretch (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) {t : ℝ} (ht : |t| < 1) (u : Fin m → ℝ)
    (r : ℝ) : path b (i.insertNth t fun j => stretch |t| (u j)) ((1 - |t|) * r)
      = (1 - |t|) * (path (others b i) u r + b i * sn t * max (r - 1) 0) := by
  have hθ : 0 ≤ 1 - |t| := by linarith
  have hmax : ∀ x : ℝ, max ((1 - |t|) * x) 0 = (1 - |t|) * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hθ, mul_zero]
  unfold path others
  rw [Fin.sum_univ_succAbove _ i, mul_add, Finset.mul_sum, add_comm]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [sn_stretch (abs_nonneg t) ht, abs_stretch (abs_nonneg t) ht,
      show (1 - |t|) * r - (1 - ((1 - |t|) * |u j| + |t|)) = (1 - |t|) * (r - (1 - |u j|)) by ring, hmax]
    ring
  · rw [show (1 - |t|) * r - (1 - |t|) = (1 - |t|) * (r - 1) by ring, hmax]
    ring

/-- The number of passages when kick `i` is the last one. -/
theorem crossings_last (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) {t : ℝ}
    (ht : |t| < 1) {u : Fin m → ℝ} (hu : lin (others b i) u ≠ 0) :
    (crossings (path b (i.insertNth t fun j => stretch |t| (u j))) (Set.Ioi 0) : ℝ)
      = crossings (path (others b i) u) (Set.Ioc 0 1)
        + if lin (others b i) u * (sig (others b i) u + b i * sn t) < 0 then 1 else 0 := by
  rw [crossings_scale (by linarith) (path_stretch b i ht u)]
  have e1 : ∀ r ∈ Set.Ioc (0 : ℝ) 1, path (others b i) u r + b i * sn t * max (r - 1) 0
      = path (others b i) u r := fun r hr => by
    rw [max_eq_right (by linarith [hr.2]), mul_zero, add_zero]
  have e2 : path (others b i) u 1 = lin (others b i) u := by
    rw [path_late _ _ le_rfl]
    ring
  have hY : path (others b i) u 1 + b i * sn t * max ((1 : ℝ) - 1) 0 = lin (others b i) u :=
    (e1 1 ⟨one_pos, le_rfl⟩).trans e2
  have hset : {s | Alternates (fun r => path (others b i) u r + b i * sn t * max (r - 1) 0)
      (Set.Ioc 0 1) s} ⊆ {s | Alternates (path (others b i) u) (Set.Ioc 0 1) s} := fun s hs =>
    alternates_map (f := id) (Y := fun r => path (others b i) u r + b i * sn t * max (r - 1) 0)
      strictMono_id (fun _ hr => hr)
      (fun r hr => ⟨1, one_pos, by simp only [id, e1 r hr, one_mul]⟩) hs
  have hσ : sig (others b i) u + b i * sn t ≠ 0 := by
    have := lin_others_ne hb i (x := sn t) ((sn_cases t).elim Or.inl fun h => Or.inr (Or.inl h))
      (Or.inr hm) (fun j => sn (u j)) fun j => sn_cases _
    rwa [add_comm] at this
  have key := crossings_split (X := fun r => path (others b i) u r + b i * sn t * max (r - 1) 0)
    (T := 1) (σ := sig (others b i) u + b i * sn t) one_pos (by
      simp only [hY]
      exact hu) hσ (fun r hr => by
      simp only [hY]
      rw [path_late _ _ hr, max_eq_left (by linarith)]
      ring) ((bddAbove_alternates _ _ _).mono hset)
  rw [key, crossings_congr e1]
  simp only [hY]
  push_cast
  rfl

/-- The number of passages for a list itself. -/
theorem crossings_self (b : Fin N → ℝ) {u : Fin N → ℝ} (hu : lin b u ≠ 0) (hs : sig b u ≠ 0) :
    (crossings (path b u) (Set.Ioi 0) : ℝ) = crossings (path b u) (Set.Ioc 0 1) + crossInd b u := by
  have e2 : path b u 1 = lin b u := by
    rw [path_late _ _ le_rfl]
    ring
  rw [crossings_split (T := 1) (σ := sig b u) one_pos (by rwa [e2]) hs
    (fun r hr => by rw [e2, path_late _ _ hr]) (bddAbove_alternates _ _ _), e2]
  push_cast
  rfl

/-! ### The law of the other kicks, given the last one -/

/-- The values `≥ a` in absolute value, with the end point `-a` left out. -/
def far (a : ℝ) : Set ℝ := {x | a ≤ x ∨ x < -a}

theorem measurableSet_far (a : ℝ) : MeasurableSet (far a) :=
  (measurableSet_le measurable_const measurable_id).union
    (measurableSet_lt measurable_id measurable_const)

theorem volume_affine {θ : ℝ} (hθ : 0 < θ) (c : ℝ) (s : Set ℝ) :
    ENNReal.ofReal θ * volume {x : ℝ | θ * x + c ∈ s} = volume s := by
  have h1 : {x : ℝ | θ * x + c ∈ s} = (θ * ·) ⁻¹' ((fun h => h + c) ⁻¹' s) := rfl
  rw [h1, Real.volume_preimage_mul_left hθ.ne', measure_preimage_add_right, ← mul_assoc,
    ← ENNReal.ofReal_mul hθ.le, abs_of_pos (inv_pos.2 hθ), mul_inv_cancel₀ hθ.ne', ENNReal.ofReal_one,
    one_mul]

theorem unif_apply (s : Set ℝ) : unif s = 2⁻¹ * volume (s ∩ Set.Icc (-1) 1) := by
  rw [unif, smul_apply, Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]

theorem unif_stretch {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) {s : Set ℝ} (hs : MeasurableSet s) :
    ENNReal.ofReal (1 - a) * unif (stretch a ⁻¹' s) = unif (s ∩ far a) := by
  have hθ : 0 < 1 - a := by linarith
  have e1 : stretch a ⁻¹' s ∩ Set.Icc (-1) 1 = {x | (1 - a) * x + a ∈ s ∩ Set.Icc a 1}
      ∪ {x | (1 - a) * x + -a ∈ s ∩ Set.Ico (-1) (-a)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_Ico, stretch]
    rcases le_or_gt 0 x with h | h
    · rw [sn_of_nonneg h, mul_one]
      constructor
      · rintro ⟨h2, h3, h4⟩
        exact Or.inl ⟨h2, by nlinarith, by nlinarith⟩
      · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
        · refine ⟨h2, by linarith, ?_⟩
          by_contra h5
          nlinarith
        · nlinarith
    · rw [sn_of_neg h, mul_neg_one]
      constructor
      · rintro ⟨h2, h3, h4⟩
        exact Or.inr ⟨h2, by nlinarith, by nlinarith⟩
      · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
        · nlinarith
        · refine ⟨h2, ?_, by linarith⟩
          by_contra h5
          nlinarith
  have e2 : s ∩ far a ∩ Set.Icc (-1) 1 = s ∩ Set.Icc a 1 ∪ s ∩ Set.Ico (-1) (-a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, far, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h2, h3 | h3⟩, h4, h5⟩
      · exact Or.inl ⟨h2, h3, h5⟩
      · exact Or.inr ⟨h2, h4, h3⟩
    · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
      · exact ⟨⟨h2, Or.inl h3⟩, by linarith, h4⟩
      · exact ⟨⟨h2, Or.inr h4⟩, h3, by linarith⟩
  have hd : Disjoint (s ∩ Set.Icc a 1) (s ∩ Set.Ico (-1) (-a)) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2.1, hx'.2.2]
  have hm2 : MeasurableSet (s ∩ Set.Ico (-1) (-a)) := hs.inter measurableSet_Ico
  have hf : Measurable fun x : ℝ => (1 - a) * x + -a := by fun_prop
  have hd' : Disjoint {x | (1 - a) * x + a ∈ s ∩ Set.Icc a 1}
      {x | (1 - a) * x + -a ∈ s ∩ Set.Ico (-1) (-a)} :=
    Set.disjoint_left.2 fun x hx hx' => by
      have h2 : a ≤ (1 - a) * x + a := hx.2.1
      have h3 : (1 - a) * x + -a < -a := hx'.2.2
      linarith
  rw [unif_apply, unif_apply, e1, e2, measure_union hd hm2, measure_union hd' (hf hm2),
    mul_left_comm, mul_add, volume_affine hθ, volume_affine hθ]

/-- Given that all entries are far from `0`, a point of the cube is a stretched uniform one. -/
theorem cube_far {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    (cube m).restrict (Set.univ.pi fun _ => far a)
      = ENNReal.ofReal (1 - a) ^ m • (cube m).map fun u j => stretch a (u j) := by
  have hf : Measurable fun (u : Fin m → ℝ) j => stretch a (u j) := by fun_prop
  rw [Measure.restrict_pi_pi]
  refine Measure.pi_eq fun s hs => ?_
  have e : (fun (u : Fin m → ℝ) j => stretch a (u j)) ⁻¹' Set.univ.pi s
      = Set.univ.pi fun j => stretch a ⁻¹' s j := by
    ext u
    simp
  rw [smul_apply, Measure.map_apply hf (MeasurableSet.univ_pi hs), e, Measure.pi_pi, smul_eq_mul]
  have hc : ENNReal.ofReal (1 - a) ^ m = ∏ _j : Fin m, ENNReal.ofReal (1 - a) := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [unif_stretch h0 h1 (hs j), Measure.restrict_apply (hs j)]

theorem integral_far {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) {F : (Fin m → ℝ) → ℝ} (hF : Measurable F) :
    ∫ u in Set.univ.pi fun _ => far a, F u ∂cube m
      = (1 - a) ^ m * ∫ u, F (fun j => stretch a (u j)) ∂cube m := by
  have hf : Measurable fun (u : Fin m → ℝ) j => stretch a (u j) := by fun_prop
  rw [cube_far h0 h1, integral_smul_measure, integral_map hf.aemeasurable hF.aestronglyMeasurable,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]

/-! ### Which kick is the last one -/

/-- Kick `i` is the last one. -/
def lastSet (i : Fin (m + 1)) : Set (Fin (m + 1) → ℝ) := {w | ∀ k, w (i.succAbove k) ∈ far |w i|}

theorem measurableSet_lastSet (i : Fin (m + 1)) : MeasurableSet (lastSet i) := by
  have : lastSet i = ⋂ k, ({w : Fin (m + 1) → ℝ | |w i| ≤ w (i.succAbove k)}
      ∪ {w | w (i.succAbove k) < -|w i|}) := by
    ext w
    simp [lastSet, far]
  rw [this]
  exact MeasurableSet.iInter fun k => (measurableSet_le (by fun_prop) (by fun_prop)).union
    (measurableSet_lt (by fun_prop) (by fun_prop))

theorem ae_abs_ne : ∀ᵐ w ∂cube (m + 1), ∀ i k, |w i| ≠ |w (Fin.succAbove i k)| := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_
  have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | |p.1| = |p.2 k|} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 : (unif.prod (cube m)) {p : ℝ × (Fin m → ℝ) | |p.1| = |p.2 k|} = 0 := by
    rw [Measure.measure_prod_null hS]
    refine ae_of_all _ fun t => ?_
    have h2 : unif {x : ℝ | |t| = |x|} = 0 := by
      refine unif_absolutelyContinuous (measure_mono_null (t := {t, -t}) ?_
        (Set.Finite.measure_zero (Set.toFinite _) _))
      intro x hx
      rcases abs_eq_abs.1 (show |t| = |x| from hx) with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [Set.mem_singleton_iff, h, neg_neg])
    exact (measurePreserving_eval (fun _ : Fin m => unif) k).measure_preimage
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).nullMeasurableSet |>.trans h2
  have h3 : ∀ᵐ p ∂(unif.prod (cube m)), |p.1| ≠ |p.2 k| := measure_eq_zero_iff_ae_notMem.1 h1
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unif) i).quasiMeasurePreserving.ae h3

theorem sum_lastSet {w : Fin (m + 1) → ℝ} (hw : ∀ i k, |w i| ≠ |w (Fin.succAbove i k)|)
    (P : (Fin (m + 1) → ℝ) → ℝ) : ∑ i, (lastSet i).indicator P w = P w := by
  have hfar : ∀ i k, w (Fin.succAbove i k) ∈ far |w i| ↔ |w i| < |w (Fin.succAbove i k)| := by
    intro i k
    have h1 := hw i k
    constructor
    · rintro (h | h)
      · exact lt_of_le_of_ne (h.trans (le_abs_self _)) h1
      · exact lt_of_le_of_ne ((lt_neg.1 h).le.trans (neg_le_abs _)) h1
    · intro h
      rcases lt_abs.1 h with h | h
      · exact Or.inl h.le
      · exact Or.inr (lt_neg.1 h)
  obtain ⟨i, hi⟩ := Finite.exists_min fun j => |w j|
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem (show w ∈ lastSet i from fun k =>
      (hfar i k).2 (lt_of_le_of_ne (hi _) (hw i k))) _
  · intro j _ hj
    refine Set.indicator_of_notMem (fun h => ?_) _
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj.symm
    have h2 := (hfar j k).1 (h k)
    rw [hk] at h2
    exact (hi j).not_gt h2
  · intro h
    exact absurd (Finset.mem_univ i) h

/-! ### The mean over the last kick -/

theorem ae_abs_unif : ∀ᵐ t ∂unif, |t| < 1 := by
  have ha : ∀ᵐ x ∂unif, x ∈ Set.Icc (-1 : ℝ) 1 :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hb : ∀ᵐ x ∂unif, x ∉ ({1, -1} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1
    (unif_absolutelyContinuous (Set.Finite.measure_zero (Set.toFinite _) _))
  filter_upwards [ha, hb] with x hx hx1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx1
  exact abs_lt.2 ⟨lt_of_le_of_ne hx.1 (Ne.symm hx1.2), lt_of_le_of_ne hx.2 hx1.1⟩

theorem integral_last_time (m : ℕ) (G : ℝ → ℝ) :
    ∫ t, (1 - |t|) ^ m * G (sn t) ∂unif = (G 1 + G (-1)) / 2 / (m + 1) := by
  have e1 : Set.EqOn (fun t : ℝ => (1 + t) ^ m * G (-1)) (fun t => (1 - |t|) ^ m * G (sn t))
      (Set.uIoo (-1) 0) := by
    intro t ht
    rw [Set.uIoo_of_le (by norm_num)] at ht
    simp only [sn_of_neg ht.2, abs_of_neg ht.2, sub_neg_eq_add]
  have e2 : Set.EqOn (fun t : ℝ => (1 - t) ^ m * G 1) (fun t => (1 - |t|) ^ m * G (sn t))
      (Set.uIoo 0 1) := by
    intro t ht
    rw [Set.uIoo_of_le (by norm_num)] at ht
    simp only [sn_of_nonneg ht.1.le, abs_of_pos ht.1]
  have c1 : Continuous fun t : ℝ => (1 + t) ^ m * G (-1) := by fun_prop
  have c2 : Continuous fun t : ℝ => (1 - t) ^ m * G 1 := by fun_prop
  rw [ContinuousModel.integral_unif, ← intervalIntegral.integral_add_adjacent_intervals
      ((c1.intervalIntegrable (-1) 0).congr_uIoo e1) ((c2.intervalIntegrable 0 1).congr_uIoo e2),
    ← intervalIntegral.integral_congr_uIoo e1, ← intervalIntegral.integral_congr_uIoo e2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_add_left (fun x => x ^ m),
    intervalIntegral.integral_comp_sub_left (fun x => x ^ m), integral_pow, integral_pow]
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  norm_num
  field_simp
  ring

/-- Integration over the cube, one coordinate last. -/
theorem integral_cube_succ' (i : Fin (m + 1)) {F : (Fin (m + 1) → ℝ) → ℝ}
    (hF : Integrable F (cube (m + 1))) :
    ∫ w, F w ∂cube (m + 1) = ∫ t, ∫ u, F (i.insertNth t u) ∂cube m ∂unif := by
  have mp := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unif) i)
  have hI : Integrable (fun p : ℝ × (Fin m → ℝ) => F (i.insertNth p.1 p.2))
      (unif.prod (cube m)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  calc ∫ w, F w ∂cube (m + 1)
      = ∫ p, F (i.insertNth p.1 p.2) ∂(unif.prod (cube m)) := (mp.integral_comp' F).symm
    _ = _ := integral_prod _ hI

theorem meanCross_eq (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : ∀ j, 0 < c j)
    (hs : ∀ e : Fin m → ℝ, (∀ j, e j = 1 ∨ e j = -1) → lin c e ≠ 0) :
    meanCross c = ∫ u, (crossings (path c u) (Set.Ioc 0 1) : ℝ) ∂cube m + exceed c := by
  rw [exceed_eq hs, ← integral_add (integrable_crossings_Ioc c)
    (integrable_of_bdd (measurable_crossInd c) (abs_crossInd_le c))]
  refine integral_congr_ae ?_
  filter_upwards [ae_lin_ne hm hc 0] with u hu
  exact crossings_self c hu (hs _ fun j => sn_cases _)

/-- The contribution of the event that kick `i` is the last one. -/
theorem integral_lastSet (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) :
    ∫ w, (lastSet i).indicator (fun w => (crossings (path b w) (Set.Ioi 0) : ℝ)) w ∂cube (m + 1)
      = (meanCross (others b i) + 1 / 2 * avgSign fun e =>
          if |lin (others b i) e| < b i then PC (fun j => others b i j * e j) else 0) / (m + 1) := by
  set c := others b i
  have hc : ∀ j, 0 < c j := fun j => hb.1 _
  have hfacts := others_facts hm hb i
  let J : ℝ → (Fin m → ℝ) → ℝ := fun ε u => if lin c u * (sig c u + b i * ε) < 0 then 1 else 0
  have hJ : ∀ ε, Integrable (J ε) (cube m) := fun ε => integrable_of_bdd (C := 1)
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)
    fun u => by simp only [J]; split_ifs <;> simp
  have hG : ∀ ε, ∫ u, ((crossings (path c u) (Set.Ioc 0 1) : ℝ) + J ε u) ∂cube m
      = ∫ u, (crossings (path c u) (Set.Ioc 0 1) : ℝ) ∂cube m + ∫ u, J ε u ∂cube m := fun ε =>
    integral_add (integrable_crossings_Ioc c) (hJ ε)
  have hbt : ∫ w, bt c (b i) w ∂cube m = (∫ u, J (-1) u ∂cube m + ∫ u, J 1 u ∂cube m) / 2 := by
    rw [← integral_add (hJ _) (hJ _), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [bt, J, mul_neg_one, mul_one, sub_eq_add_neg]
  have hinner : ∀ᵐ t ∂unif, ∫ u, (lastSet i).indicator
        (fun w => (crossings (path b w) (Set.Ioi 0) : ℝ)) (i.insertNth t u) ∂cube m
      = (1 - |t|) ^ m * ∫ u, ((crossings (path c u) (Set.Ioc 0 1) : ℝ) + J (sn t) u) ∂cube m := by
    filter_upwards [ae_abs_unif] with t ht
    have hS : MeasurableSet (Set.univ.pi fun _ : Fin m => far |t|) :=
      MeasurableSet.univ_pi fun _ => measurableSet_far _
    have h1 : ∀ u : Fin m → ℝ, (lastSet i).indicator
        (fun w => (crossings (path b w) (Set.Ioi 0) : ℝ)) (i.insertNth t u)
        = (Set.univ.pi fun _ : Fin m => far |t|).indicator
          (fun u => (crossings (path b (i.insertNth t u)) (Set.Ioi 0) : ℝ)) u := by
      intro u
      have h2 : (i.insertNth t u : Fin (m + 1) → ℝ) ∈ lastSet i
          ↔ u ∈ Set.univ.pi fun _ : Fin m => far |t| := by
        simp [lastSet]
      by_cases h : u ∈ Set.univ.pi fun _ : Fin m => far |t|
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h2.2 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h2.1 h')]
    have hmeas : Measurable fun u : Fin m → ℝ =>
        (crossings (path b (i.insertNth t u)) (Set.Ioi 0) : ℝ) :=
      (measurable_crossings b).comp ((measurable_insertNth i).comp (measurable_const.prodMk measurable_id))
    simp only [h1]
    rw [integral_indicator hS, integral_far (abs_nonneg t) ht hmeas]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_lin_ne hm hc 0] with u hu
    exact crossings_last hm hb i ht hu
  rw [integral_cube_succ' i ((integrable_crossings b).indicator (measurableSet_lastSet i)),
    integral_congr_ae hinner, integral_last_time m fun ε =>
      ∫ u, ((crossings (path c u) (Set.Ioc 0 1) : ℝ) + J ε u) ∂cube m, hG, hG,
    meanCross_eq hm hc fun e he => (hfacts e he).1]
  have h3 := integral_bt hm hc (hb.1 i) hfacts
  rw [hbt] at h3
  congr 1
  linarith

end LastKick

open LastKick

/-- Adding one kick at a random time. -/
theorem meanCross_succ {m : ℕ} (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    meanCross b = (∑ i, meanCross (others b i)) / (m + 1) + Fc b / (2 * (m + 1)) := by
  have h1 : meanCross b = ∑ i, ∫ w, (lastSet i).indicator
      (fun w => (crossings (path b w) (Set.Ioi 0) : ℝ)) w ∂cube (m + 1) := by
    rw [← integral_finsetSum _ fun i _ => (integrable_crossings b).indicator (measurableSet_lastSet i)]
    refine integral_congr_ae ?_
    filter_upwards [ae_abs_ne] with w hw
    exact (sum_lastSet hw fun w => (crossings (path b w) (Set.Ioi 0) : ℝ)).symm
  have hFc : Fc b = ∑ i, avgSign fun e =>
      if |lin (others b i) e| < b i then PC (fun j => others b i j * e j) else 0 := rfl
  rw [h1, Finset.sum_congr rfl fun i _ => integral_lastSet hm hb i, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← hFc]
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Without kicks there are no passages. -/
theorem meanCross_zero (b : Fin 0 → ℝ) : meanCross b = 0 := by
  have h : ∀ w : Fin 0 → ℝ, crossings (path b w) (Set.Ioi 0) = 0 := fun w =>
    crossings_eq_zero fun r r' => by simp [path]
  simp [meanCross, h]

/-- After a single kick the particle does not come back. -/
theorem meanCross_one (b : Fin 1 → ℝ) : meanCross b = 0 := by
  have h : ∀ w : Fin 1 → ℝ, crossings (path b w) (Set.Ioi 0) = 0 := fun w =>
    crossings_eq_zero fun r r' => by
      simp only [path, Fin.sum_univ_one]
      rw [mul_mul_mul_comm]
      exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  simp [meanCross, h]

/-- The order of the magnitudes does not matter. -/
theorem meanCross_perm (σ : Equiv.Perm (Fin N)) (b : Fin N → ℝ) :
    meanCross (fun j => b (σ j)) = meanCross b := by
  have mp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ).symm
      (cube N) (cube N) :=
    MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : Fin N => unif) σ)
  unfold meanCross
  rw [← mp.integral_comp' (fun w => (crossings (path (fun j => b (σ j)) w) (Set.Ioi 0) : ℝ))]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have : path (fun j => b (σ j)) ((MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ).symm w)
      = path b w := by
    funext r
    exact Equiv.sum_comp σ fun j => b j * sn (w j) * max (r - (1 - |w j|)) 0
  simp only [this]

end Shepp
