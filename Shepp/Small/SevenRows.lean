import Shepp.Small.Fast

/-!
# A checker that counts row by row

For six and seven magnitudes the triples of `Increments.lean` are grouped into rows: a row is a last
magnitude together with signs `s` of the others. In a row with positive sum `T` an order `r` counts if
`W r` and `W (reversed r)` are positive, and at least one of them always is. So the row contributes
`2 K - m!`, where `K` is the number of orders with `W r > 0`. Of a row and the row with all signs changed
only one contributes, so the larger one of the two bounds is enough. This makes the trees much smaller
than counting triple by triple.

Everything about one corner is again one large number (`Fast.lean`). Its digits are in blocks of `R`
digits, one digit for each row: a block for side conditions with weights, a block for `T`, one for
`b i - T`, and one block for each order. The sum over all orders, for all rows at once, is then a single
remainder modulo `2 ^ (w * R) - 1`.
-/

open Finset

namespace Shepp.Small.Fast

/-! ### More about digits -/

theorem pk_block (w R : ℕ) : ∀ (B : ℕ) (d : ℕ → ℕ),
    pk w (B * R) d = pk (w * R) B fun b => pk w R fun r => d (b * R + r)
  | 0, d => by simp [pk]
  | B + 1, d => by
    have h0 : (fun r => d (0 * R + r)) = d := by funext r; congr 1; ring
    have h1 : (fun k => pk w R fun r => d ((k + 1) * R + r))
        = fun b => pk w R fun r => d (R + (b * R + r)) := by
      funext k; congr 1; funext r; congr 1; ring
    rw [show (B + 1) * R = R + B * R by ring, pk_append, pk_block w R B]
    simp only [pk]
    rw [h0, h1]

theorem pk_low {w : ℕ} (m n : ℕ) {d : ℕ → ℕ} (h : ∀ k, d k < 2 ^ w) :
    pk w (m + n) d % 2 ^ (w * m) = pk w m d := by
  rw [pk_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt m h)]

theorem pk_add (w n : ℕ) (d e : ℕ → ℕ) : pk w n d + pk w n e = pk w n fun k => d k + e k := by
  have := pk_lin w 1 1 n d e
  simpa using this

theorem pk_zero (w n : ℕ) : pk w n (fun _ => 0) = 0 := by
  have := pk_mul w 0 n fun _ => 0
  simpa using this.symm

theorem pk_sum (w n : ℕ) (d : ℕ → ℕ → ℕ) (F : ℕ) :
    ∑ b ∈ range F, pk w n (d b) = pk w n fun k => ∑ b ∈ range F, d b k := by
  induction F with
  | zero => simp [pk_zero]
  | succ F ih => simp only [sum_range_succ, ih, pk_add]

theorem pk_lt_pred {w n : ℕ} (hn : 0 < n) {d : ℕ → ℕ} (h : ∀ k, d k + 1 < 2 ^ w) :
    pk w n d < 2 ^ (w * n) - 1 := by
  have h1 := pk_lt n h
  rw [← pk_add w n d fun _ => 1] at h1
  have h2 : 1 ≤ pk w n fun _ => 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pk]
  omega

/-- Bit `v` of every digit. -/
def bits (v N y : ℕ) : ℕ := (y &&& (2 ^ v * ones (v + 1) N)) >>> v

theorem bits_pk {v N : ℕ} {Y : ℕ → ℕ} (hY : ∀ k, Y k < 2 ^ (v + 1)) :
    bits v N (pk (v + 1) N Y) = pk (v + 1) N fun k => ((Y k).testBit v).toNat := by
  have hv : ∀ _ : ℕ, 2 ^ v * 1 < 2 ^ (v + 1) := fun _ => by
    rw [pow_succ]; have := Nat.two_pow_pos v; omega
  have e : pk (v + 1) N Y &&& pk (v + 1) N (fun _ => 2 ^ v * 1)
      = 2 ^ v * pk (v + 1) N fun k => ((Y k).testBit v).toNat := by
    rw [pk_land _ _ hY hv, min_self, pk_mul]
    refine pk_congr fun k _ => ?_
    rw [mul_one, Nat.and_two_pow, mul_comm]
  rw [bits, ones_eq v.succ_pos, pk_mul, e, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]

/-- Keep the lower `v` bits of the digits with bit `v`, and put `0` for the others. -/
def msk (v N d : ℕ) : ℕ := d &&& (bits v N d * (2 ^ v - 1))

/-- Truncated subtraction, digit by digit. -/
def mon (v N x y : ℕ) : ℕ := msk v N (x + 2 ^ v * ones (v + 1) N - y)

theorem mon_pk {v N : ℕ} {x y : ℕ → ℕ} (hx : ∀ k, x k < 2 ^ v) (hy : ∀ k, y k ≤ 2 ^ v) :
    mon v N (pk (v + 1) N x) (pk (v + 1) N y) = pk (v + 1) N fun k => x k - y k := by
  have e1 : pk (v + 1) N x + 2 ^ v * ones (v + 1) N - pk (v + 1) N y
      = pk (v + 1) N fun k => x k + 2 ^ v - y k := by
    refine Nat.sub_eq_of_eq_add ?_
    rw [ones_eq v.succ_pos, pk_mul, pk_add, pk_add]
    refine pk_congr fun k _ => ?_
    have := hy k
    omega
  have hd : ∀ k, x k + 2 ^ v - y k < 2 ^ (v + 1) := fun k => by
    have := hx k; rw [pow_succ]; omega
  have hb : ∀ k, (2 ^ v - 1) * ((x k + 2 ^ v - y k).testBit v).toNat < 2 ^ (v + 1) := fun k => by
    have := Nat.mul_le_mul_left (2 ^ v - 1) (Bool.toNat_le ((x k + 2 ^ v - y k).testBit v))
    have := Nat.two_pow_pos v
    rw [pow_succ]; omega
  rw [mon, e1, msk, bits_pk hd, mul_comm, pk_mul, pk_land _ _ hd hb, min_self]
  refine pk_congr fun k _ => ?_
  have h1 := hx k
  have h2 := hy k
  by_cases h : y k ≤ x k
  · rw [(testBit_top (hd k)).2 (by omega), Bool.toNat_true, mul_one, Nat.and_two_pow_sub_one_eq_mod,
      show x k + 2 ^ v - y k = (x k - y k) + 2 ^ v by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have : (x k + 2 ^ v - y k).testBit v = false := by
      rw [Bool.eq_false_iff]
      intro h3
      have := (testBit_top (hd k)).1 h3
      omega
    rw [this, Bool.toNat_false, mul_zero, Nat.and_zero]
    omega

/-- A `0/1` digit used as a mask. -/
theorem mask_pk {v N : ℕ} {I W : ℕ → ℕ} (hI : ∀ k, I k ≤ 1) (hW : ∀ k, W k < 2 ^ v) :
    pk (v + 1) N I * (2 ^ v - 1) &&& pk (v + 1) N W = pk (v + 1) N fun k => I k * W k := by
  rw [mul_comm, pk_mul, pk_land, min_self]
  · refine pk_congr fun k _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hI k) with h | h
    · simp [h]
    · rw [h, mul_one, one_mul, Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hW k)]
  · intro k
    have := Nat.mul_le_mul_left (2 ^ v - 1) (hI k)
    have := Nat.two_pow_pos v
    rw [pow_succ]; omega
  · intro k
    have := hW k
    rw [pow_succ]; omega

/-! ### The leaf -/

/-- Block `b` of a number with blocks of `R` digits. -/
def blk (v R b z : ℕ) : ℕ := (z >>> ((v + 1) * (b * R))) % 2 ^ ((v + 1) * R)

theorem blk_pk {v R b n : ℕ} {p : ℕ → ℕ} (hp : ∀ k, p k < 2 ^ (v + 1)) :
    blk v R b (pk (v + 1) (b * R + (R + n)) p) = pk (v + 1) R fun r => p (b * R + r) := by
  rw [blk, pk_shift _ _ hp, pk_low _ _ fun k => hp _]

/-- The numbers of orders with `W > 0`, for all rows, `0` if the row does not count. -/
def rowK (v R z : ℕ) : ℕ :=
  ((blk v R 1 z &&& blk v R 2 z) * (2 ^ v - 1))
    &&& ((z >>> ((v + 1) * (3 * R))) % (2 ^ ((v + 1) * R) - 1))

/-- The larger digit of each pair `k`, `R + k`. -/
def pairMax (v R e : ℕ) : ℕ :=
  e >>> ((v + 1) * R) + mon v R (e % 2 ^ ((v + 1) * R)) (e >>> ((v + 1) * R))

/-- The bound at a leaf, for `2 R` rows and packed weights `wt`, from the marks `z`. -/
def leafVal (v R h wt z : ℕ) : ℕ :=
  pairMax v R (mon v (2 * R) (rowK v (2 * R) z) (h * ones (v + 1) (2 * R))) % (2 ^ (v + 1) - 1)
    + ((blk v (2 * R) 0 z * (2 ^ v - 1)) &&& wt) % (2 ^ (v + 1) - 1)

/-- The number of orders with `W > 0` in the row `ρ`, `0` if the row does not count. -/
def cnt (R F : ℕ) (p : ℕ → ℕ) (ρ : ℕ) : ℕ :=
  p (1 * R + ρ) * p (2 * R + ρ) * ∑ b ∈ range F, p (3 * R + (b * R + ρ))

/-- What a leaf computes. -/
def Phi (R F h : ℕ) (W p : ℕ → ℕ) : ℕ :=
  ∑ ρ ∈ range R, max (cnt (2 * R) F p ρ - h) (cnt (2 * R) F p (R + ρ) - h)
    + ∑ ρ ∈ range (2 * R), p ρ * W ρ

theorem cnt_le {R F : ℕ} {p : ℕ → ℕ} (hp : ∀ k, p k ≤ 1) (ρ : ℕ) : cnt R F p ρ ≤ F := by
  have h1 : ∑ b ∈ range F, p (3 * R + (b * R + ρ)) ≤ ∑ _b ∈ range F, 1 :=
    sum_le_sum fun b _ => hp _
  rw [sum_const, card_range, smul_eq_mul, mul_one] at h1
  calc cnt R F p ρ ≤ 1 * 1 * F := Nat.mul_le_mul (Nat.mul_le_mul (hp _) (hp _)) h1
    _ = F := by ring

theorem rowK_pk {v R F : ℕ} (hR : 0 < R) (hF : F < 2 ^ v) {p : ℕ → ℕ} (hp : ∀ k, p k ≤ 1) :
    rowK v R (pk (v + 1) ((3 + F) * R) p) = pk (v + 1) R (cnt R F p) := by
  have hv := Nat.two_pow_pos v
  have hp' : ∀ k, p k < 2 ^ (v + 1) := fun k => by have := hp k; rw [pow_succ]; omega
  have b1 : blk v R 1 (pk (v + 1) ((3 + F) * R) p) = pk (v + 1) R fun r => p (1 * R + r) := by
    rw [show (3 + F) * R = 1 * R + (R + (1 + F) * R) by ring]; exact blk_pk hp'
  have b2 : blk v R 2 (pk (v + 1) ((3 + F) * R) p) = pk (v + 1) R fun r => p (2 * R + r) := by
    rw [show (3 + F) * R = 2 * R + (R + F * R) by ring]; exact blk_pk hp'
  have hs : ∀ r, ∑ b ∈ range F, p (3 * R + (b * R + r)) ≤ F := fun r => by
    have h1 : ∑ b ∈ range F, p (3 * R + (b * R + r)) ≤ ∑ _b ∈ range F, 1 := sum_le_sum fun b _ => hp _
    rwa [sum_const, card_range, smul_eq_mul, mul_one] at h1
  have b3 : (pk (v + 1) ((3 + F) * R) p >>> ((v + 1) * (3 * R))) % (2 ^ ((v + 1) * R) - 1)
      = pk (v + 1) R fun r => ∑ b ∈ range F, p (3 * R + (b * R + r)) := by
    rw [show (3 + F) * R = 3 * R + F * R by ring, pk_shift _ _ hp', pk_block, pk_mod, pk_sum]
    rw [pk_sum]
    exact pk_lt_pred hR fun r => by have := hs r; rw [pow_succ]; omega
  have b4 : (pk (v + 1) R fun r => p (1 * R + r)) &&& (pk (v + 1) R fun r => p (2 * R + r))
      = pk (v + 1) R fun r => p (1 * R + r) * p (2 * R + r) := by
    rw [pk_land _ _ (fun k => hp' _) (fun k => hp' _), min_self]
    refine pk_congr fun k _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hp (1 * R + k)) with h | h <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hp (2 * R + k)) with h' | h' <;>
        simp only [h, h'] <;> rfl
  rw [rowK, b1, b2, b3, b4, mask_pk]
  · rfl
  · exact fun k => (Nat.mul_le_mul (hp _) (hp _)).trans le_rfl
  · exact fun k => lt_of_le_of_lt (hs k) hF

theorem pairMax_pk {v R : ℕ} {e : ℕ → ℕ} (he : ∀ k, e k < 2 ^ v) :
    pairMax v R (pk (v + 1) (2 * R) e) = pk (v + 1) R fun k => max (e k) (e (R + k)) := by
  have he' : ∀ k, e k < 2 ^ (v + 1) := fun k => by have := he k; rw [pow_succ]; omega
  rw [two_mul, pairMax, pk_shift _ _ he', pk_low _ _ he', mon_pk he fun k => (he _).le, pk_add]
  refine pk_congr fun k _ => ?_
  rcases le_total (e k) (e (R + k)) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem leafVal_pk {v R F h : ℕ} (hR : 0 < R) (hF : F < 2 ^ v) (hh : h ≤ 2 ^ v)
    (hs : R * F < 2 ^ (v + 1) - 1 + R * h) (hhF : h ≤ F) {W : ℕ → ℕ} (hW : ∀ k, W k < 2 ^ v)
    (hWs : ∑ ρ ∈ range (2 * R), W ρ < 2 ^ (v + 1) - 1) {p : ℕ → ℕ} (hp : ∀ k, p k ≤ 1) :
    leafVal v R h (pk (v + 1) (2 * R) W) (pk (v + 1) ((3 + F) * (2 * R)) p) = Phi R F h W p := by
  have hv := Nat.two_pow_pos v
  have hp' : ∀ k, p k < 2 ^ (v + 1) := fun k => by have := hp k; rw [pow_succ]; omega
  have b0 : blk v (2 * R) 0 (pk (v + 1) ((3 + F) * (2 * R)) p) = pk (v + 1) (2 * R) p := by
    have := blk_pk (R := 2 * R) (b := 0) (n := (2 + F) * (2 * R)) hp'
    rw [show (3 + F) * (2 * R) = 0 * (2 * R) + (2 * R + (2 + F) * (2 * R)) by ring, this]
    simp only [zero_mul, zero_add]
  have hc := fun ρ => cnt_le (R := 2 * R) (F := F) hp ρ
  have h1 : h * ones (v + 1) (2 * R) = pk (v + 1) (2 * R) fun _ => h := by
    rw [ones_eq v.succ_pos, pk_mul]; simp only [mul_one]
  rw [leafVal, b0, rowK_pk (by omega) hF hp, h1,
    mon_pk (fun k => lt_of_le_of_lt (hc k) hF) (fun _ => hh),
    pairMax_pk (fun k => by have := hc k; omega), pk_mod, mask_pk hp hW, pk_mod, Phi]
  · refine lt_of_le_of_lt (sum_le_sum fun ρ _ => ?_) hWs
    simpa using Nat.mul_le_mul_right (W ρ) (hp ρ)
  · have h2 : ∑ ρ ∈ range R, max (cnt (2 * R) F p ρ - h) (cnt (2 * R) F p (R + ρ) - h)
        ≤ ∑ _ρ ∈ range R, (F - h) :=
      sum_le_sum fun ρ _ => max_le (Nat.sub_le_sub_right (hc _) _) (Nat.sub_le_sub_right (hc _) _)
    rw [sum_const, card_range, smul_eq_mul, Nat.mul_sub] at h2
    have h3 := Nat.mul_le_mul_left R hhF
    omega

theorem Phi_mono {R F h : ℕ} {W p q : ℕ → ℕ} (hpq : ∀ k, p k ≤ q k) : Phi R F h W p ≤ Phi R F h W q := by
  have hc : ∀ ρ, cnt (2 * R) F p ρ ≤ cnt (2 * R) F q ρ := fun ρ =>
    Nat.mul_le_mul (Nat.mul_le_mul (hpq _) (hpq _)) (sum_le_sum fun b _ => hpq _)
  exact Nat.add_le_add
    (sum_le_sum fun ρ _ => max_le_max (Nat.sub_le_sub_right (hc _) _) (Nat.sub_le_sub_right (hc _) _))
    (sum_le_sum fun ρ _ => Nat.mul_le_mul_right _ (hpq ρ))

/-! ### The tree -/

/-- Replace the corner `t` by `p * corner i + q * corner j`. -/
def cutL (i j p q t : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.set t (comb p q (L.getD i (0, 0)) (L.getD j (0, 0)))

/-- The check: `v + 1` bits per digit, `n` digits; `leafVal` must be at most `bound` at each leaf. -/
def goR (v n R h wt bound : ℕ) : Tree → List (ℕ × ℕ) → Bool
  | .leaf, L => Nat.ble (leafVal v R h wt (bits v n (orAll v (ones (v + 1) n) L))) bound
  | .node i j p q l r, L =>
    !(Nat.beq i j) && Nat.blt 0 p && Nat.blt 0 q &&
      Nat.blt (comb p q (L.getD i (0, 0)) (L.getD j (0, 0))).2 (2 ^ v) &&
      goR v n R h wt bound l (cutL i j p q i L) && goR v n R h wt bound r (cutL i j p q j L)

/-- Two checked subtrees give a checked tree. -/
theorem goR_node {v n R h wt bound i j p q : ℕ} {l r : Tree} {L : List (ℕ × ℕ)}
    (h1 : (!(Nat.beq i j) && Nat.blt 0 p && Nat.blt 0 q &&
      Nat.blt (comb p q (L.getD i (0, 0)) (L.getD j (0, 0))).2 (2 ^ v)) = true)
    (hl : goR v n R h wt bound l (cutL i j p q i L) = true)
    (hr : goR v n R h wt bound r (cutL i j p q j L) = true) :
    goR v n R h wt bound (.node i j p q l r) L = true := by
  rw [goR, h1, hl, hr]; rfl

open Classical in
/-- `1` where the value is positive. -/
noncomputable def psn (y : ℕ → ℝ) (k : ℕ) : ℕ := if 0 < y k then 1 else 0

/-- **Soundness of the checker.** -/
theorem Phi_le_of_goR {k v R F h bound : ℕ} (hR : 0 < R) (hF : F < 2 ^ v) (hh : h ≤ 2 ^ v)
    (hs : R * F < 2 ^ (v + 1) - 1 + R * h) (hhF : h ≤ F) {W : ℕ → ℕ} (hW : ∀ k, W k < 2 ^ v)
    (hWs : ∑ ρ ∈ range (2 * R), W ρ < 2 ^ (v + 1) - 1) (T : Tree) : ∀ S : List Corner, Good v S →
    S.length = k → T.cornersLt k = true →
    goR v ((3 + F) * (2 * R)) R h (pk (v + 1) (2 * R) W) bound T
      (S.map (enc (v + 1) ((3 + F) * (2 * R)))) = true →
    ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n) → Phi R F h W (psn fun n => ev (frm S n) x) ≤ bound := by
  induction T with
  | leaf =>
    intro S hS _ _ hg x hx
    have hg := Nat.le_of_ble_eq_true hg
    rw [ones_eq v.succ_pos, orAll_enc hS, bits_pk (yd_lt hS),
      leafVal_pk hR hF hh hs hhF hW hWs fun k => Bool.toNat_le _] at hg
    refine le_trans (Phi_mono fun n => ?_) hg
    unfold psn
    split_ifs with h0
    · rw [(yd_bit hS _).2 (exists_pos hx h0)]; rfl
    · exact Nat.zero_le _
  | node i j p q l r ihl ihr =>
    intro S hS hk hT hg x hx
    simp only [goR, cutL, getD_enc, ← enc_combD, ← List.map_set, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at hg
    obtain ⟨⟨⟨⟨⟨hij, hp⟩, hq⟩, ho⟩, hl⟩, hr⟩ := hg
    have hij : i ≠ j := Nat.ne_of_beq_eq_false hij
    simp only [Tree.cornersLt, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨hi, hj⟩, hTl⟩, hTr⟩ := hT
    have hlen : ∀ m, (frm S m).length = k := fun m => by rw [frm, List.length_map, hk]
    rcases split_cone hij hp hq hi hj hx with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
    · have := ihl _ (good_set hS i j p q i ho) (by rw [List.length_set, hk]) hTl hl y hy
      simpa only [frm_set, he _ (hlen _)] using this
    · have := ihr _ (good_set hS i j p q j ho) (by rw [List.length_set, hk]) hTr hr y hy
      simpa only [frm_set, he _ (hlen _)] using this

end Shepp.Small.Fast
