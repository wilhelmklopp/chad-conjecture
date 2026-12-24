import Shepp.Small.Increments

/-!
# A faster checker

`check` updates every coefficient of every form separately. Here all coefficients that belong to one
corner are the digits of one large natural number, in base `2 ^ w`, so that a cut is a single
operation `p * C + q * C'` on such numbers, which the kernel does with GMP. A coefficient `c` is
stored as the digit `c + o` with an offset `o` that is common to the corner. At a leaf the signs of
all coefficients are read off with additions and bitwise operations, and the weights of the items
that may be alive are added by taking a remainder modulo `2 ^ w - 1`.
-/

open Finset

namespace Shepp.Small.Fast

/-! ### Digits -/

/-- The number with the `n` digits `d 0, …, d (n - 1)` in base `2 ^ w`, `d 0` the lowest. -/
def pk (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, d => d 0 + 2 ^ w * pk w n fun k => d (k + 1)

theorem pk_congr {w : ℕ} : ∀ {n : ℕ} {d e : ℕ → ℕ}, (∀ k < n, d k = e k) → pk w n d = pk w n e
  | 0, _, _, _ => rfl
  | n + 1, d, e, h => by
    simp only [pk]
    rw [h 0 n.succ_pos, pk_congr fun k hk => h (k + 1) (Nat.succ_lt_succ hk)]

theorem pk_lin (w p q : ℕ) : ∀ (n : ℕ) (d e : ℕ → ℕ),
    p * pk w n d + q * pk w n e = pk w n fun k => p * d k + q * e k
  | 0, _, _ => by simp [pk]
  | n + 1, d, e => by simp only [pk, ← pk_lin w p q n]; ring

theorem pk_mul (w c n : ℕ) (d : ℕ → ℕ) : c * pk w n d = pk w n fun k => c * d k := by
  have := pk_lin w c 0 n d d
  simpa using this

theorem pk_append (w : ℕ) : ∀ (m n : ℕ) (d : ℕ → ℕ),
    pk w (m + n) d = pk w m d + 2 ^ (w * m) * pk w n fun k => d (m + k)
  | 0, n, d => by simp [pk]
  | m + 1, n, d => by
    have h : (fun k => d (m + 1 + k)) = fun k => d (m + k + 1) := by
      funext k; congr 1; omega
    rw [show m + 1 + n = (m + n) + 1 by omega, h]
    simp only [pk]
    rw [pk_append w m n]
    ring

theorem pk_lt {w : ℕ} : ∀ (n : ℕ) {d : ℕ → ℕ}, (∀ k, d k < 2 ^ w) → pk w n d < 2 ^ (w * n)
  | 0, _, _ => by simp [pk]
  | n + 1, d, h => by
    have h1 := pk_lt n fun k => h (k + 1)
    have h0 := h 0
    calc pk w (n + 1) d < 2 ^ w * (pk w n (fun k => d (k + 1)) + 1) := by
          simp only [pk]; rw [mul_add]; omega
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_left _ h1
      _ = _ := by rw [← pow_add]; congr 1; ring

theorem pk_shift {w : ℕ} (m n : ℕ) {d : ℕ → ℕ} (h : ∀ k, d k < 2 ^ w) :
    pk w (m + n) d >>> (w * m) = pk w n fun k => d (m + k) := by
  rw [pk_append, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (pk_lt m h), zero_add]

theorem land_digit {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (x y : ℕ) :
    (a + 2 ^ w * x) &&& (b + 2 ^ w * y) = (a &&& b) + 2 ^ w * (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [add_comm a, add_comm b, add_comm (a &&& b), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hb)]
  split_ifs <;> simp

theorem lor_digit {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (x y : ℕ) :
    (a + 2 ^ w * x) ||| (b + 2 ^ w * y) = (a ||| b) + 2 ^ w * (x ||| y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [add_comm a, add_comm b, add_comm (a ||| b), Nat.testBit_or,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow ha hb)]
  split_ifs <;> simp

theorem pk_land {w : ℕ} : ∀ (m n : ℕ) {d e : ℕ → ℕ}, (∀ k, d k < 2 ^ w) → (∀ k, e k < 2 ^ w) →
    pk w m d &&& pk w n e = pk w (min m n) fun k => d k &&& e k
  | 0, n, _, _, _, _ => by simp [pk]
  | m + 1, 0, _, _, _, _ => by simp [pk]
  | m + 1, n + 1, d, e, hd, he => by
    rw [Nat.add_min_add_right]
    simp only [pk]
    rw [land_digit (hd 0) (he 0), pk_land m n (fun k => hd _) fun k => he _]

theorem pk_lor {w : ℕ} : ∀ (n : ℕ) {d e : ℕ → ℕ}, (∀ k, d k < 2 ^ w) → (∀ k, e k < 2 ^ w) →
    pk w n d ||| pk w n e = pk w n fun k => d k ||| e k
  | 0, _, _, _, _ => by simp [pk]
  | n + 1, d, e, hd, he => by
    simp only [pk]
    rw [lor_digit (hd 0) (he 0), pk_lor n (fun k => hd _) fun k => he _]

/-- The sum of the digits is a remainder. -/
theorem pk_mod {w : ℕ} {n : ℕ} {d : ℕ → ℕ} (h : ∑ k ∈ range n, d k < 2 ^ w - 1) :
    pk w n d % (2 ^ w - 1) = ∑ k ∈ range n, d k := by
  have h1 : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
  have h2 : ∀ (n : ℕ) (d : ℕ → ℕ), pk w n d ≡ ∑ k ∈ range n, d k [MOD 2 ^ w - 1] := by
    intro n
    induction n with
    | zero => intro d; exact Nat.ModEq.refl 0
    | succ n ih =>
      intro d
      rw [sum_range_succ', add_comm _ (d 0)]
      simp only [pk]
      refine Nat.ModEq.add_left _ ?_
      have := h1.mul (ih fun k => d (k + 1))
      rwa [one_mul] at this
  rw [← Nat.mod_eq_of_lt h]
  exact h2 n d

/-- The number whose `n` digits are all `1`. -/
def ones (w n : ℕ) : ℕ := (2 ^ (w * n) - 1) / (2 ^ w - 1)

theorem ones_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : ones w n = pk w n fun _ => 1 := by
  have h1 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h : ∀ n, (2 ^ w - 1) * pk w n (fun _ => 1) + 1 = 2 ^ (w * n) := by
    intro n
    induction n with
    | zero => simp [pk]
    | succ n ih =>
      simp only [pk]
      rw [mul_add w, mul_one, pow_add, ← ih]
      obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]
      ring
  rw [ones, ← h n, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)

/-- The number with the digits in the list, the lowest first. -/
def pkL (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 2 ^ w * pkL w l

theorem pkL_eq (w : ℕ) : ∀ l : List ℕ, pkL w l = pk w l.length fun k => l.getD k 0
  | [] => rfl
  | d :: l => by simp [pkL, pk, pkL_eq w l]

theorem pkL_append (w : ℕ) : ∀ a b : List ℕ, pkL w (a ++ b) = pkL w a + 2 ^ (w * a.length) * pkL w b
  | [], b => by simp [pkL]
  | d :: a, b => by
    simp only [List.cons_append, pkL, pkL_append w a b, List.length_cons]
    ring

/-- Blocks of equal length can be packed one by one. -/
theorem pkL_flatMap {α : Type*} (w n : ℕ) (f : α → List ℕ) : ∀ l : List α,
    (∀ a ∈ l, (f a).length = n) → pkL w (l.flatMap f) = pkL (w * n) (l.map fun a => pkL w (f a))
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, pkL_append, h a List.mem_cons_self,
      pkL_flatMap w n f l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

theorem pkL_replicate {w : ℕ} (hw : 0 < w) (n a : ℕ) :
    pkL w (List.replicate n a) = a * ones w n := by
  rw [ones_eq hw]
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, pkL, pk, ih]; ring

/-! ### The checker -/

/-- The digits of all corners, shifted so that bit `v` is set exactly for positive coefficients. The
entries of `L` are the packed corners with their offsets. -/
def orAll (v u : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: L => (a.1 + (2 ^ v - 1 - a.2) * u) ||| orAll v u L

/-- Bit `v` of the digit `k` is set if all four forms of the item `k` have a positive
coefficient. -/
def aliveBits (v N y : ℕ) : ℕ :=
  y &&& (y >>> ((v + 1) * N)) &&& (y >>> ((v + 1) * (2 * N))) &&& (y >>> ((v + 1) * (3 * N)))
    &&& (2 ^ v * ones (v + 1) N)

/-- The total weight of the items marked in `z`. -/
def count (v wt z : ℕ) : ℕ := ((z - z >>> v) &&& wt) % (2 ^ (v + 1) - 1)

/-- The new corner. -/
def comb (p q : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ := (p * a.1 + q * b.1, p * a.2 + q * b.2)

/-- The check: `v + 1` bits per digit, `N` items with four forms each, packed weights `wt`. -/
def go (v N wt bound : ℕ) : Tree → List (ℕ × ℕ) → Bool
  | .leaf, L => Nat.ble (count v wt (aliveBits v N (orAll v (ones (v + 1) (4 * N)) L))) bound
  | .node i j p q l r, L =>
    !(Nat.beq i j) && Nat.blt 0 p && Nat.blt 0 q &&
      Nat.blt (comb p q (L.getD i (0, 0)) (L.getD j (0, 0))).2 (2 ^ v) &&
      go v N wt bound l (L.set i (comb p q (L.getD i (0, 0)) (L.getD j (0, 0)))) &&
      go v N wt bound r (L.set j (comb p q (L.getD i (0, 0)) (L.getD j (0, 0))))

/-! ### Soundness -/

/-- The digits of a corner for all forms, with the offset. -/
abbrev Corner := (ℕ → ℕ) × ℕ

/-- The packed corner. -/
def enc (w n : ℕ) (a : Corner) : ℕ × ℕ := (pk w n a.1, a.2)

/-- The offsets are small, and the digits at most twice the offsets. -/
def Good (v : ℕ) (S : List Corner) : Prop := ∀ a ∈ S, a.2 < 2 ^ v ∧ ∀ k, a.1 k ≤ 2 * a.2

/-- The `k`-th form. -/
def frm (S : List Corner) (k : ℕ) : List ℤ := S.map fun a => (a.1 k : ℤ) - a.2

/-- The digits of `orAll`. -/
def yd (v : ℕ) : List Corner → ℕ → ℕ
  | [], _ => 0
  | a :: S, k => (a.1 k + (2 ^ v - 1 - a.2)) ||| yd v S k

theorem yd_lt {v : ℕ} : ∀ {S : List Corner}, Good v S → ∀ k, yd v S k < 2 ^ (v + 1)
  | [], _, _ => by simp [yd]
  | a :: S, h, k => by
    have h1 := h a List.mem_cons_self
    have h2 := h1.2 k
    refine Nat.or_lt_two_pow ?_ (yd_lt (fun b hb => h b (List.mem_cons_of_mem _ hb)) k)
    rw [pow_succ]; omega

theorem orAll_enc {v n : ℕ} : ∀ {S : List Corner}, Good v S →
    orAll v (pk (v + 1) n fun _ => 1) (S.map (enc (v + 1) n)) = pk (v + 1) n (yd v S)
  | [], _ => by
    have := pk_mul (v + 1) 0 n fun _ => 0
    simpa [orAll, yd] using this
  | a :: S, h => by
    have h' : Good v S := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h1 := h a List.mem_cons_self
    have e := pk_lin (v + 1) 1 (2 ^ v - 1 - a.2) n a.1 fun _ => 1
    simp only [one_mul, mul_one] at e
    simp only [List.map_cons, orAll, enc]
    rw [e]
    have := orAll_enc (n := n) h'
    rw [this, pk_lor n (fun k => ?_) (yd_lt h')]
    · rfl
    · have h2 := h1.2 k
      rw [pow_succ]; omega

theorem testBit_top {v e : ℕ} (h : e < 2 ^ (v + 1)) : e.testBit v = true ↔ 2 ^ v ≤ e := by
  constructor
  · exact Nat.ge_two_pow_of_testBit
  · intro h1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [pow_succ] at h
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
    rfl

theorem yd_bit {v : ℕ} : ∀ {S : List Corner}, Good v S → ∀ k,
    ((yd v S k).testBit v = true ↔ ∃ a ∈ S, a.2 < a.1 k)
  | [], _, _ => by simp [yd]
  | a :: S, h, k => by
    have h1 := h a List.mem_cons_self
    have h2 := h1.2 k
    have h3 : a.1 k + (2 ^ v - 1 - a.2) < 2 ^ (v + 1) := by rw [pow_succ]; omega
    simp only [yd, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp,
      yd_bit (fun b hb => h b (List.mem_cons_of_mem _ hb)) k, testBit_top h3]
    refine or_congr ?_ Iff.rfl
    omega

/-- `1` if all four forms of the item `k` have a positive coefficient. -/
def aliveDigit (v N : ℕ) (Y : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Y k).testBit v && (Y (N + k)).testBit v && (Y (2 * N + k)).testBit v
    && (Y (3 * N + k)).testBit v).toNat

theorem aliveBits_pk {v N : ℕ} {Y : ℕ → ℕ} (hY : ∀ k, Y k < 2 ^ (v + 1)) :
    aliveBits v N (pk (v + 1) (4 * N) Y) = 2 ^ v * pk (v + 1) N (aliveDigit v N Y) := by
  have s1 : pk (v + 1) (4 * N) Y >>> ((v + 1) * N) = pk (v + 1) (3 * N) fun k => Y (N + k) := by
    rw [show 4 * N = N + 3 * N by ring]; exact pk_shift _ _ hY
  have s2 : pk (v + 1) (4 * N) Y >>> ((v + 1) * (2 * N))
      = pk (v + 1) (2 * N) fun k => Y (2 * N + k) := by
    rw [show 4 * N = 2 * N + 2 * N by ring]; exact pk_shift _ _ hY
  have s3 : pk (v + 1) (4 * N) Y >>> ((v + 1) * (3 * N)) = pk (v + 1) N fun k => Y (3 * N + k) := by
    rw [show 4 * N = 3 * N + N by ring]; exact pk_shift _ _ hY
  have hv : ∀ _ : ℕ, 2 ^ v * 1 < 2 ^ (v + 1) := fun _ => by
    rw [pow_succ]; have := Nat.two_pow_pos v; omega
  have a1 : ∀ k, Y k &&& Y (N + k) < 2 ^ (v + 1) := fun k => Nat.and_lt_two_pow _ (hY _)
  have a2 : ∀ k, Y k &&& Y (N + k) &&& Y (2 * N + k) < 2 ^ (v + 1) :=
    fun k => Nat.and_lt_two_pow _ (hY _)
  have a3 : ∀ k, Y k &&& Y (N + k) &&& Y (2 * N + k) &&& Y (3 * N + k) < 2 ^ (v + 1) :=
    fun k => Nat.and_lt_two_pow _ (hY _)
  unfold aliveBits
  rw [s1, s2, s3, ones_eq v.succ_pos, pk_mul, pk_mul, pk_land _ _ hY fun k => hY _,
    pk_land _ _ a1 fun k => hY _, pk_land _ _ a2 fun k => hY _, pk_land _ _ a3 hv,
    show min (min (min (min (4 * N) (3 * N)) (2 * N)) N) N = N by omega]
  refine pk_congr fun k _ => ?_
  rw [mul_one, Nat.and_two_pow, aliveDigit]
  simp only [Nat.testBit_and]
  rw [mul_comm]

theorem count_pk {v N : ℕ} {I W : ℕ → ℕ} (hI : ∀ k, I k ≤ 1) (hW : ∀ k, W k < 2 ^ v)
    (hs : ∑ k ∈ range N, W k < 2 ^ (v + 1) - 1) :
    count v (pk (v + 1) N W) (2 ^ v * pk (v + 1) N I) = ∑ k ∈ range N, I k * W k := by
  have e1 : 2 ^ v * pk (v + 1) N I - (2 ^ v * pk (v + 1) N I) >>> v
      = pk (v + 1) N fun k => (2 ^ v - 1) * I k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos v), ← pk_mul,
      Nat.sub_mul, one_mul]
  have hv := Nat.two_pow_pos v
  have e2 : pk (v + 1) N (fun k => (2 ^ v - 1) * I k) &&& pk (v + 1) N W
      = pk (v + 1) N fun k => I k * W k := by
    rw [pk_land, min_self]
    · refine pk_congr fun k _ => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hI k) with h | h
      · simp [h]
      · rw [h, mul_one, one_mul, Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hW k)]
    · intro k
      have := Nat.mul_le_mul_left (2 ^ v - 1) (hI k)
      rw [pow_succ]; omega
    · intro k
      have := hW k
      rw [pow_succ]; omega
  rw [count, e1, e2]
  refine pk_mod (lt_of_le_of_lt (sum_le_sum fun k _ => ?_) hs)
  simpa using Nat.mul_le_mul_right (W k) (hI k)

open Classical in
/-- Total weight of the items whose four forms are positive at `x`. -/
noncomputable def val (N : ℕ) (W : ℕ → ℕ) (S : List Corner) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range N, (W k : ℝ) * if 0 < ev (frm S k) x ∧ 0 < ev (frm S (N + k)) x ∧
    0 < ev (frm S (2 * N + k)) x ∧ 0 < ev (frm S (3 * N + k)) x then 1 else 0

theorem exists_pos {S : List Corner} {k : ℕ} {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (h : 0 < ev (frm S k) x) : ∃ a ∈ S, a.2 < a.1 k := by
  by_contra hn
  push Not at hn
  have : ∀ (S : List Corner) (x : ℕ → ℝ), (∀ n, 0 ≤ x n) → (∀ a ∈ S, a.1 k ≤ a.2) →
      ev (frm S k) x ≤ 0 := by
    intro S
    induction S with
    | nil => intro x _ _; simp [frm, ev]
    | cons a S ih =>
      intro x hx h
      have h1 := ih (fun n => x (n + 1)) (fun n => hx _) fun b hb => h b (List.mem_cons_of_mem _ hb)
      have h2 : ((a.1 k : ℤ) - a.2 : ℤ) ≤ 0 := by have := h a List.mem_cons_self; omega
      have h3 : (((a.1 k : ℤ) - a.2 : ℤ) : ℝ) * x 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) (hx 0)
      simp only [frm, List.map_cons, ev] at h1 h3 ⊢
      linarith
  exact absurd h (not_lt.2 (this S x hx hn))

/-- What a leaf proves. -/
theorem val_le_of_leaf {v N bound : ℕ} {W : ℕ → ℕ} (hW : ∀ k, W k < 2 ^ v)
    (hs : ∑ k ∈ range N, W k < 2 ^ (v + 1) - 1) {S : List Corner} (hS : Good v S)
    (h : go v N (pk (v + 1) N W) bound .leaf (S.map (enc (v + 1) (4 * N))) = true)
    {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) : val N W S x ≤ bound := by
  classical
  have h := Nat.le_of_ble_eq_true h
  rw [ones_eq v.succ_pos, orAll_enc hS, aliveBits_pk (yd_lt hS),
    count_pk (I := aliveDigit v N (yd v S)) (fun k => Bool.toNat_le _) hW hs] at h
  refine le_trans ?_ (Nat.cast_le.2 h)
  push_cast
  refine sum_le_sum fun k _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  split_ifs with h1
  · obtain ⟨h1, h2, h3, h4⟩ := h1
    have b1 := (yd_bit hS _).2 (exists_pos hx h1)
    have b2 := (yd_bit hS _).2 (exists_pos hx h2)
    have b3 := (yd_bit hS _).2 (exists_pos hx h3)
    have b4 := (yd_bit hS _).2 (exists_pos hx h4)
    simp [aliveDigit, b1, b2, b3, b4]
  · exact Nat.cast_nonneg _

/-- The new corner, by digits. -/
def combD (p q : ℕ) (a b : Corner) : Corner := (fun k => p * a.1 k + q * b.1 k, p * a.2 + q * b.2)

theorem enc_combD (w n p q : ℕ) (a b : Corner) :
    enc w n (combD p q a b) = comb p q (enc w n a) (enc w n b) := by
  simp only [enc, combD, comb, pk_lin]

theorem getD_enc (w n : ℕ) (S : List Corner) (i : ℕ) :
    (S.map (enc w n)).getD i (0, 0) = enc w n (S.getD i (fun _ => 0, 0)) := by
  have h : enc w n (fun _ => 0, 0) = (0, 0) := by
    have := pk_mul w 0 n fun _ => 0
    simp only [zero_mul] at this
    simp [enc, ← this]
  rw [← h, List.getD_map]

theorem put_eq_set (a : ℤ) : ∀ (t : ℕ) (l : List ℤ), put a t l = l.set t a
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | t + 1, c :: l => by simp [put, put_eq_set a t l]

theorem frm_set (S : List Corner) (i j p q t k : ℕ) :
    frm (S.set t (combD p q (S.getD i (fun _ => 0, 0)) (S.getD j (fun _ => 0, 0)))) k
      = put (p * (frm S k).getD i 0 + q * (frm S k).getD j 0) t (frm S k) := by
  have h : ∀ i, (frm S k).getD i 0
      = ((S.getD i (fun _ => 0, 0)).1 k : ℤ) - (S.getD i (fun _ => 0, 0)).2 := by
    intro i
    have := List.getD_map (l := S) (n := i) (d := ((fun _ => 0, 0) : Corner))
      (fun a : Corner => (a.1 k : ℤ) - a.2)
    simpa [frm] using this
  rw [put_eq_set, h, h, frm, List.map_set]
  congr 1
  simp only [combD]
  push_cast; ring

/-- A point of the cone lies in one of the two parts. -/
theorem split_cone {k i j p q : ℕ} (hij : i ≠ j) (hp : 0 < p) (hq : 0 < q) (hi : i < k) (hj : j < k)
    {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    (∃ y : ℕ → ℝ, (∀ n, 0 ≤ y n) ∧ ∀ f : List ℤ, f.length = k →
      ev (put (p * f.getD i 0 + q * f.getD j 0) i f) y = ev f x) ∨
    (∃ y : ℕ → ℝ, (∀ n, 0 ≤ y n) ∧ ∀ f : List ℤ, f.length = k →
      ev (put (p * f.getD i 0 + q * f.getD j 0) j f) y = ev f x) := by
  have aux : ∀ {i j p q : ℕ}, i ≠ j → 0 < q → (p : ℝ) * x j ≤ q * x i →
      ∀ n, 0 ≤ Function.update (Function.update x i (x i - p * (x j / q))) j (x j / q) n := by
    intro i j p q hij hq hc n
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    by_cases h1 : n = j
    · subst h1; rw [Function.update_self]; exact div_nonneg (hx _) hq'.le
    · rw [Function.update_of_ne h1]
      by_cases h2 : n = i
      · subst h2
        rw [Function.update_self, sub_nonneg, mul_div_assoc', div_le_iff₀ hq']
        linarith
      · rw [Function.update_of_ne h2]; exact hx n
  rcases le_total ((p : ℝ) * x j) (q * x i) with hc | hc
  · exact Or.inr ⟨_, aux hij hq hc, fun f hf => ev_split hij (by rw [hf]; exact hj) hq x⟩
  · refine Or.inl ⟨_, aux hij.symm hp hc, fun f hf => ?_⟩
    rw [add_comm]
    exact ev_split hij.symm (by rw [hf]; exact hi) hp x

theorem good_set {v : ℕ} {S : List Corner} (hS : Good v S) (i j p q t : ℕ)
    (h : (combD p q (S.getD i (fun _ => 0, 0)) (S.getD j (fun _ => 0, 0))).2 < 2 ^ v) :
    Good v (S.set t (combD p q (S.getD i (fun _ => 0, 0)) (S.getD j (fun _ => 0, 0)))) := by
  have hd : ∀ i k, (S.getD i (fun _ => 0, 0)).1 k ≤ 2 * (S.getD i (fun _ => 0, 0)).2 := by
    intro i k
    by_cases hi : i < S.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (hS _ (List.getElem_mem hi)).2 k
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      exact Nat.zero_le _
  intro a ha
  rcases List.mem_or_eq_of_mem_set ha with ha | rfl
  · exact hS a ha
  · refine ⟨h, fun k => ?_⟩
    have h1 := Nat.mul_le_mul_left p (hd i k)
    have h2 := Nat.mul_le_mul_left q (hd j k)
    simp only [combD]
    linarith

/-- **Soundness of the checker.** -/
theorem val_le_of_go {k v N bound : ℕ} {W : ℕ → ℕ} (hW : ∀ k, W k < 2 ^ v)
    (hs : ∑ k ∈ range N, W k < 2 ^ (v + 1) - 1) (T : Tree) : ∀ S : List Corner, Good v S →
    S.length = k → T.cornersLt k = true →
    go v N (pk (v + 1) N W) bound T (S.map (enc (v + 1) (4 * N))) = true →
    ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n) → val N W S x ≤ bound := by
  induction T with
  | leaf => intro S hS _ _ h x hx; exact val_le_of_leaf hW hs hS h hx
  | node i j p q l r ihl ihr =>
    intro S hS hk hT h x hx
    simp only [go, getD_enc, ← enc_combD, ← List.map_set, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨hij, hp⟩, hq⟩, ho⟩, hl⟩, hr⟩ := h
    have hij : i ≠ j := Nat.ne_of_beq_eq_false hij
    simp only [Tree.cornersLt, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨hi, hj⟩, hTl⟩, hTr⟩ := hT
    have hlen : ∀ m, (frm S m).length = k := fun m => by rw [frm, List.length_map, hk]
    rcases split_cone hij hp hq hi hj hx with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
    · have := ihl _ (good_set hS i j p q i ho) (by rw [List.length_set, hk]) hTl hl y hy
      simpa only [val, frm_set, he _ (hlen _)] using this
    · have := ihr _ (good_set hS i j p q j ho) (by rw [List.length_set, hk]) hTr hr y hy
      simpa only [val, frm_set, he _ (hlen _)] using this

/-! ### Lists of items -/

/-- The digit of the form `φ` of an item at the corner `c`. -/
def dig (o c φ : ℕ) (it : Item) : ℕ := ((it.2.getD φ []).getD c 0 + (o : ℤ)).toNat

/-- The digits at the corner `c`: all first forms, then all second forms, and so on. -/
def digs (o : ℕ) (L : List Item) (c : ℕ) : List ℕ :=
  (List.range 4).flatMap fun φ => L.map (dig o c φ)

/-- Every item has four forms with `k` coefficients of absolute value at most `o`. -/
def Shape (k o : ℕ) (L : List Item) : Prop :=
  ∀ it ∈ L, it.2.length = 4 ∧ ∀ f ∈ it.2, f.length = k ∧ ∀ a ∈ f, |a| ≤ (o : ℤ)

theorem length_digs (o : ℕ) (L : List Item) (c : ℕ) : (digs o L c).length = 4 * L.length := by
  simp only [digs, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]

theorem getD_flatMap {α : Type*} {n : ℕ} (f : α → List ℕ) :
    ∀ (l : List α) (φ k : ℕ) (hφ : φ < l.length), (∀ a ∈ l, (f a).length = n) → k < n →
      (l.flatMap f).getD (φ * n + k) 0 = (f l[φ]).getD k 0
  | [], _, _, hφ, _, _ => by simp at hφ
  | a :: l, 0, k, _, h, hk => by
    rw [List.flatMap_cons, zero_mul, zero_add,
      List.getD_append _ _ _ _ (by rw [h a List.mem_cons_self]; exact hk)]
    rfl
  | a :: l, φ + 1, k, hφ, h, hk => by
    have ha := h a List.mem_cons_self
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [ha, add_mul]; omega), ha,
      show (φ + 1) * n + k - n = φ * n + k by rw [add_mul]; omega,
      getD_flatMap f l φ k (by simpa using hφ) (fun b hb => h b (List.mem_cons_of_mem _ hb)) hk]
    rfl

theorem getD_digs (o : ℕ) (L : List Item) (c φ k : ℕ) (hφ : φ < 4) (hk : k < L.length) :
    (digs o L c).getD (φ * L.length + k) 0 = dig o c φ L[k] := by
  rw [digs, getD_flatMap (n := L.length) _ _ _ _ (by simpa using hφ) (by simp) hk]
  simp [hk]

/-- The corners at the root of the tree. -/
def rootS (k o : ℕ) (L : List Item) : List Corner :=
  (List.range k).map fun c => (fun n => (digs o L c).getD n 0, o)

theorem coeff_bound {k o : ℕ} {L : List Item} (hL : Shape k o L) {it : Item} (hit : it ∈ L)
    (φ c : ℕ) :
    |(it.2.getD φ []).getD c 0| ≤ (o : ℤ) := by
  have h := (hL it hit).2
  by_cases hφ : φ < it.2.length
  · rw [List.getD_eq_getElem _ _ hφ]
    have h1 := h _ (List.getElem_mem hφ)
    by_cases hc : c < it.2[φ].length
    · rw [List.getD_eq_getElem _ _ hc]
      exact h1.2 _ (List.getElem_mem hc)
    · rw [List.getD_eq_default _ _ (not_lt.1 hc)]; simp
  · rw [List.getD_eq_default _ _ (not_lt.1 hφ)]; simp

theorem good_rootS {k v o : ℕ} {L : List Item} (hL : Shape k o L) (ho : o < 2 ^ v) :
    Good v (rootS k o L) := by
  intro a ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
  refine ⟨ho, fun n => ?_⟩
  by_cases hn : n < (digs o L c).length
  · have hm := List.getElem_mem hn
    simp only [digs, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨φ, _, it, hit, he⟩ := hm
    have h1 := abs_le.1 (coeff_bound hL hit φ c)
    simp only [List.getD_eq_getElem _ _ hn]
    have he' : (digs o L c)[n] = dig o c φ it := he.symm
    rw [he', dig]
    omega
  · simp only [List.getD_eq_default _ _ (not_lt.1 hn)]
    exact Nat.zero_le _

theorem frm_rootS {k o : ℕ} {L : List Item} (hL : Shape k o L) {φ n : ℕ} (hφ : φ < 4)
    (hn : n < L.length) : frm (rootS k o L) (φ * L.length + n) = L[n].2.getD φ [] := by
  have hit := hL _ (List.getElem_mem hn)
  have hφ' : φ < L[n].2.length := by rw [hit.1]; exact hφ
  have hlen : (L[n].2.getD φ []).length = k := by
    rw [List.getD_eq_getElem _ _ hφ']
    exact (hit.2 _ (List.getElem_mem hφ')).1
  apply List.ext_getElem
  · rw [hlen]; simp [frm, rootS]
  · intro c h1 h2
    have h3 := abs_le.1 (coeff_bound hL (List.getElem_mem hn) φ c)
    simp only [frm, rootS, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    rw [getD_digs o L c φ n hφ hn, dig, Int.toNat_of_nonneg (by linarith),
      List.getD_eq_getElem _ _ h2]
    ring

open Classical in
theorem weight_eq_sum (x : ℕ → ℝ) : ∀ L : List Item, weight x L = ∑ k ∈ range L.length,
    ((L.map Prod.fst).getD k 0 : ℝ) * if ∀ f ∈ (L.getD k (0, [])).2, 0 < ev f x then 1 else 0
  | [] => by simp [weight]
  | (w, fs) :: L => by
    rw [List.length_cons, sum_range_succ', weight, weight_eq_sum x L, add_comm]
    simp

theorem weight_eq_val {k o : ℕ} {L : List Item} (hL : Shape k o L) (x : ℕ → ℝ) :
    weight x L = val L.length (fun n => (L.map Prod.fst).getD n 0) (rootS k o L) x := by
  classical
  rw [weight_eq_sum, val]
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.1 hn
  have e0 := frm_rootS hL (φ := 0) (by norm_num) hn
  have e1 := frm_rootS hL (φ := 1) (by norm_num) hn
  have e2 := frm_rootS hL (φ := 2) (by norm_num) hn
  have e3 := frm_rootS hL (φ := 3) (by norm_num) hn
  rw [zero_mul, zero_add] at e0
  rw [one_mul] at e1
  rw [e0, e1, e2, e3, List.getD_eq_getElem _ _ hn]
  have h4 := (hL _ (List.getElem_mem hn)).1
  congr 1
  generalize L[n].2 = fs at h4
  match fs, h4 with
  | [a, b, c, d], _ => simp

/-- **A successful check bounds the weight of a list of items.** -/
theorem weight_le_of_go {k v w o bound : ℕ} (hv : w = v + 1) {L : List Item} (hL : Shape k o L)
    (ho : o < 2 ^ v) (hw : ∀ it ∈ L, it.1 < 2 ^ v) (hs : (L.map Prod.fst).sum < 2 ^ w - 1)
    (T : Tree)
    (hT : T.cornersLt k = true)
    (h : go v L.length (pkL w (L.map Prod.fst)) bound T
      ((List.range k).map fun c => (pkL w (digs o L c), o)) = true)
    {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) : weight x L ≤ bound := by
  subst hv
  rw [weight_eq_val hL]
  have hsum : ∀ l : List ℕ, ∑ n ∈ range l.length, l.getD n 0 = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons, sum_range_succ', List.sum_cons, ← ih, add_comm]; simp
  refine val_le_of_go (k := k) (v := v) (fun n => ?_) ?_ T _ (good_rootS hL ho)
    (by simp [rootS]) hT ?_ x hx
  · by_cases hn : n < (L.map Prod.fst).length
    · rw [List.getD_eq_getElem _ _ hn]
      obtain ⟨it, hit, he⟩ := List.mem_map.1 (List.getElem_mem hn)
      rw [← he]; exact hw it hit
    · rw [List.getD_eq_default _ _ (not_lt.1 hn)]; exact Nat.two_pow_pos v
  · have := hsum (L.map Prod.fst)
    rw [List.length_map] at this
    rw [this]; exact hs
  · rw [pkL_eq, List.length_map] at h
    convert h using 2
    rw [rootS, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp, enc, pkL_eq, length_digs]

end Shepp.Small.Fast
