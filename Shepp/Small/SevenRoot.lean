import Shepp.Small.DegreeFive
import Shepp.Small.SevenRows

/-!
# The rows of the increment, and the corners at the root

There are `m + 1` magnitudes and `2 R` rows, `R = (m + 1) * Q`, `Q = 2 ^ (m - 1)`. Row `ρ < R` has the last
magnitude `ρ / Q` and signs given by the binary digits of `ρ % Q`, with sign `1` for the largest of
the others; row `R + ρ` has the opposite signs. `rootN` computes the packed corners at the root of the
tree, and `Fd_le_of_Phi` says what a bound for `Phi` at the root means for the increment `Fd b`.
-/

open Finset

namespace Shepp.Small.Fast

/-! ### All orders -/

theorem ins_append (x : ℤ) (c : List ℤ) : ∀ a : List ℤ, ins x a.length (a ++ c) = a ++ x :: c
  | [] => by cases c <;> rfl
  | y :: a => by simp [ins, ins_append x c a]

theorem mem_orders : ∀ (m : ℕ) (l : List ℤ), l.Perm ((List.range m).map fun n : ℕ => (n : ℤ) + 1) →
    l ∈ orders m
  | 0, l, h => by simpa [orders] using h
  | m + 1, l, h => by
    rw [List.range_succ, List.map_append, List.map_singleton] at h
    have h1 : ((m : ℤ) + 1) ∈ l := h.mem_iff.2 (by simp)
    obtain ⟨a, c, rfl⟩ := List.append_of_mem h1
    have h2 : (a ++ c).Perm ((List.range m).map fun n : ℕ => (n : ℤ) + 1) :=
      (List.perm_middle.symm.trans (h.trans (List.perm_append_singleton _ _))).cons_inv
    have h3 := h2.length_eq
    simp only [List.length_append, List.length_map, List.length_range] at h3
    simp only [orders, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a ++ c, mem_orders m _ h2, a.length, by omega, ins_append _ _ _⟩

theorem orders_complete (m : ℕ) : OrdersComplete m := by
  intro σ
  refine mem_orders m _ ?_
  have h := Equiv.Perm.ofFn_comp_perm σ fun j : Fin m => ((j : ℕ) : ℤ) + 1
  refine List.Perm.trans h (List.Perm.of_eq ?_)
  apply List.ext_getElem <;> simp

theorem card_orders : ∀ m : ℕ, (orders m).length = m.factorial
  | 0 => rfl
  | m + 1 => by
    simp only [orders, List.length_flatMap, List.length_map, List.length_range, List.map_const',
      List.sum_replicate, smul_eq_mul, card_orders m, Nat.factorial_succ]
    ring

/-- A sum over the list of orders is a sum over all permutations. -/
theorem sum_orders_eq (m : ℕ) (g : List ℤ → ℝ) : ((orders m).map g).sum
    = ∑ σ : Equiv.Perm (Fin m), g (List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1)) := by
  set key := fun σ : Equiv.Perm (Fin m) => List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1) with hkey
  have h1 : ((univ : Finset (Equiv.Perm (Fin m))).toList.map key).Nodup :=
    (Finset.nodup_toList _).map rank_injective
  have h2 : ((univ : Finset (Equiv.Perm (Fin m))).toList.map key).Subperm (orders m) := by
    refine List.subperm_of_subset h1 fun l hl => ?_
    obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hl
    exact orders_complete m σ
  have h3 := h2.perm_of_length_le (by
    rw [card_orders, List.length_map, Finset.length_toList, card_univ, Fintype.card_perm,
      Fintype.card_fin])
  rw [← (h3.map g).sum_eq, List.map_map, Finset.sum_map_toList]
  rfl

theorem sum_orders_rev (m : ℕ) (g : List ℤ → ℝ) :
    ((orders m).map fun r => g (rev m r)).sum = ((orders m).map g).sum := by
  rw [sum_orders_eq, sum_orders_eq, ← Equiv.sum_comp (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin m)))]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  rw [rev, List.map_ofFn]
  congr 1
  funext j
  have := (σ j).isLt
  simp only [Function.comp, Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  omega

/-! ### Sums -/

theorem sum_list_range (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sum_getD {α : Type*} (g : α → ℝ) (d : α) : ∀ l : List α,
    ∑ b ∈ range l.length, g (l.getD b d) = (l.map g).sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD g d l, add_comm]
    simp

theorem sum_range_blocks (B : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    ∑ n ∈ range (a * B), f n = ∑ i ∈ range a, ∑ t ∈ range B, f (i * B + t) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem ev_map_range (x : ℕ → ℝ) : ∀ (k : ℕ) (f : ℕ → ℤ),
    ev ((List.range k).map f) x = ∑ c ∈ range k, (f c : ℝ) * x c := by
  intro k
  induction k generalizing x with
  | zero => intro f; simp [ev]
  | succ k ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ev, ih, sum_range_succ', add_comm]
    rfl

/-! ### Rows -/

/-- The last magnitude of a row. -/
def rIdx (Q R ρ : ℕ) : ℕ := ρ % R / Q

/-- The sign of the `j`-th of the other magnitudes. -/
def rSgn (m Q R ρ j : ℕ) : Bool := (Nat.beq (j + 1) m || Nat.testBit (ρ % Q) j) == Nat.blt ρ R

/-- The place of the `j`-th of the others. -/
def place (i j : ℕ) : ℕ := bif Nat.blt j i then j else j + 1

/-- The signs of a row. -/
def rowS (m Q R ρ : ℕ) : List ℤ := (List.range m).map fun j => zs (rSgn m Q R ρ j)

/-- The rank of the `j`-th of the others in an order. -/
def rk (r : List ℤ) (j : ℕ) : ℕ := (r.getD j 0).toNat

/-- The coefficient at the corner `c` of the `j`-th of the others, plus one. -/
def s01 (m Q R c j ρ : ℕ) : ℕ :=
  bif Nat.ble c (place (rIdx Q R ρ) j) then bif rSgn m Q R ρ j then 2 else 0 else 1

/-- `∑ j < m, f j`. -/
def sm (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sm f m + f m

theorem sm_eq (f : ℕ → ℕ) (m : ℕ) : sm f m = ∑ j ∈ range m, f j := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sm, ih, sum_range_succ]

/-- `1` if `c ≤ i`. -/
def le1 (c i : ℕ) : ℕ := bif Nat.ble c i then 1 else 0

/-- Digits for `b j - 2 * b i` with `ρ = i * (m + 1) + j`, offset `o`. -/
def dD (m o c ρ : ℕ) : ℕ := le1 c (ρ % (m + 1)) + o - 2 * le1 c (ρ / (m + 1))

/-- All digits at the corner `c`, with offset `o`: block 0 the side conditions, block 1 the sums `T`,
block 2 `b i - T`, then one block for each order. -/
def dgt (m Q R o c n : ℕ) : ℕ :=
  match n / (2 * R) with
  | 0 => dD m o c (n % (2 * R))
  | 1 => ∑ j ∈ range m, s01 m Q R c j (n % (2 * R)) + (o - m)
  | 2 => le1 c (rIdx Q R (n % (2 * R))) + (o + m) - ∑ j ∈ range m, s01 m Q R c j (n % (2 * R))
  | b + 3 => ∑ j ∈ range m, rk ((orders m).getD b []) j * s01 m Q R c j (n % (2 * R))

/-- The corners at the root. -/
def rowC (m Q R o : ℕ) : List Corner := (List.range (m + 1)).map fun c => (dgt m Q R o c, o)

/-! ### Packing the root -/

/-- Packing by halves. -/
def pkB (w : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => pkL w l
  | d + 1, l => pkB w d (l.take (l.length / 2)) + 2 ^ (w * (l.length / 2)) * pkB w d (l.drop (l.length / 2))

theorem pkB_eq (w : ℕ) : ∀ (d : ℕ) (l : List ℕ), pkB w d l = pkL w l
  | 0, _ => rfl
  | d + 1, l => by
    have h := pkL_append w (l.take (l.length / 2)) (l.drop (l.length / 2))
    rw [List.take_append_drop, List.length_take, min_eq_left (Nat.div_le_self _ _)] at h
    rw [pkB, pkB_eq w d, pkB_eq w d, h]

/-- Packed values of a function. -/
def pkF (w n : ℕ) (f : ℕ → ℕ) : ℕ := pkB w 4 ((List.range n).map f)

theorem pkF_eq (w n : ℕ) (f : ℕ → ℕ) : pkF w n f = pk w n f := by
  rw [pkF, pkB_eq, pkL_eq, List.length_map, List.length_range]
  refine pk_congr fun k hk => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- Packed ranks of the `j`-th of the others, one digit in base `2 ^ W` for each order. -/
def numP (W m j : ℕ) : ℕ := pkB W 5 ((orders m).map fun r => rk r j)

/-- The packed corner `c` at the root. -/
def rootN (w m Q R o c : ℕ) : ℕ :=
  pkF w (2 * R) (dD m o c) + 2 ^ (w * (2 * R)) *
    (sm (fun j => pkF w (2 * R) (s01 m Q R c j)) m + (o - m) * ones w (2 * R) + 2 ^ (w * (2 * R)) *
      (pkF w (2 * R) (fun ρ => le1 c (rIdx Q R ρ)) + (o + m) * ones w (2 * R)
          - sm (fun j => pkF w (2 * R) (s01 m Q R c j)) m + 2 ^ (w * (2 * R)) *
        sm (fun j => numP (w * (2 * R)) m j * pkF w (2 * R) (s01 m Q R c j)) m))

theorem s01_le (m Q R c j ρ : ℕ) : s01 m Q R c j ρ ≤ 2 := by
  unfold s01
  cases Nat.ble c (place (rIdx Q R ρ) j) <;> cases rSgn m Q R ρ j <;> simp

theorem sum_s01_le (m Q R c ρ : ℕ) : ∑ j ∈ range m, s01 m Q R c j ρ ≤ 2 * m := by
  have := sum_le_sum fun j (_ : j ∈ range m) => s01_le m Q R c j ρ
  simp only [sum_const, card_range, smul_eq_mul] at this
  omega

theorem dgt_block {m Q R o c b ρ : ℕ} (hρ : ρ < 2 * R) : dgt m Q R o c (b * (2 * R) + ρ) =
    match b with
    | 0 => dD m o c ρ
    | 1 => ∑ j ∈ range m, s01 m Q R c j ρ + (o - m)
    | 2 => le1 c (rIdx Q R ρ) + (o + m) - ∑ j ∈ range m, s01 m Q R c j ρ
    | b + 3 => ∑ j ∈ range m, rk ((orders m).getD b []) j * s01 m Q R c j ρ := by
  have h1 : (b * (2 * R) + ρ) / (2 * R) = b := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hρ, zero_add]
  have h2 : (b * (2 * R) + ρ) % (2 * R) = ρ := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
  rw [dgt, h1, h2]

theorem rootN_eq {w m Q R o c : ℕ} (hw : 0 < w) (ho : m ≤ o) :
    rootN w m Q R o c = pk w ((3 + m.factorial) * (2 * R)) (dgt m Q R o c) := by
  have hc : ∀ b, (pk w (2 * R) fun r => dgt m Q R o c (b * (2 * R) + r)) = pk w (2 * R) fun ρ =>
      match b with
      | 0 => dD m o c ρ
      | 1 => ∑ j ∈ range m, s01 m Q R c j ρ + (o - m)
      | 2 => le1 c (rIdx Q R ρ) + (o + m) - ∑ j ∈ range m, s01 m Q R c j ρ
      | b + 3 => ∑ j ∈ range m, rk ((orders m).getD b []) j * s01 m Q R c j ρ :=
    fun b => pk_congr fun ρ hρ => dgt_block hρ
  have h1 : ∀ a, a * ones w (2 * R) = pk w (2 * R) fun _ => a := fun a => by
    rw [ones_eq hw, pk_mul]; simp only [mul_one]
  have h2 : sm (fun j => pk w (2 * R) (s01 m Q R c j)) m
      = pk w (2 * R) fun ρ => ∑ j ∈ range m, s01 m Q R c j ρ := by rw [sm_eq, pk_sum]
  have h3 : sm (fun j => numP (w * (2 * R)) m j * pk w (2 * R) (s01 m Q R c j)) m
      = pk (w * (2 * R)) m.factorial fun b => pk w (2 * R) fun ρ =>
        ∑ j ∈ range m, rk ((orders m).getD b []) j * s01 m Q R c j ρ := by
    have e : ∀ j, numP (w * (2 * R)) m j * pk w (2 * R) (s01 m Q R c j)
        = pk (w * (2 * R)) m.factorial fun b => pk w (2 * R) fun ρ =>
          rk ((orders m).getD b []) j * s01 m Q R c j ρ := by
      intro j
      rw [numP, pkB_eq, pkL_eq, List.length_map, card_orders, mul_comm, pk_mul]
      refine pk_congr fun b hb => ?_
      have hb' : b < (orders m).length := by rw [card_orders]; exact hb
      rw [List.getD_eq_getElem _ _ (by simpa using hb'), List.getD_eq_getElem _ _ hb', List.getElem_map,
        mul_comm, pk_mul]
    rw [sm_eq, sum_congr rfl fun j _ => e j, pk_sum]
    simp only [pk_sum]
  rw [pk_block, show 3 + m.factorial = m.factorial + 1 + 1 + 1 by ring]
  simp only [pk, hc]
  rw [rootN]
  simp only [pkF_eq]
  rw [h1, h1, h2, h3, pk_add, pk_add]
  congr 5
  refine Nat.sub_eq_of_eq_add ?_
  rw [pk_add]
  refine pk_congr fun ρ _ => ?_
  have := sum_s01_le m Q R c ρ
  omega

/-- The packed corners at the root, with offsets. -/
def rootL (w m Q R o : ℕ) : List (ℕ × ℕ) := (List.range (m + 1)).map fun c => (rootN w m Q R o c, o)

theorem rootL_eq {w m Q R o : ℕ} (hw : 0 < w) (ho : m ≤ o) :
    rootL w m Q R o = (rowC m Q R o).map (enc w ((3 + m.factorial) * (2 * R))) := by
  rw [rootL, rowC, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  rw [Function.comp, enc, rootN_eq hw ho]

/-! ### Tables

The small numbers in `rootN` are the same for every part of the certificate, so they are computed once and
written down. -/

/-- `rootN` with tables: `P` the ranks by place, `S` the packed `s01`, `D` and `A` the packed side
conditions and `le1`. -/
def rootT (w m R o : ℕ) (P S : List (List ℕ)) (D A : List ℕ) (c : ℕ) : ℕ :=
  D.getD c 0 + 2 ^ (w * (2 * R)) *
    (sm (fun j => (S.getD c []).getD j 0) m + (o - m) * ones w (2 * R) + 2 ^ (w * (2 * R)) *
      (A.getD c 0 + (o + m) * ones w (2 * R) - sm (fun j => (S.getD c []).getD j 0) m
        + 2 ^ (w * (2 * R)) *
          sm (fun j => pkB (w * (2 * R)) 5 (P.getD j []) * (S.getD c []).getD j 0) m))

/-- The tables are correct. -/
def TablesOK (w m Q R o : ℕ) (P S : List (List ℕ)) (D A : List ℕ) : Prop :=
  (∀ j < m, P.getD j [] = (orders m).map fun r => rk r j) ∧
  (∀ c < m + 1, ∀ j < m, (S.getD c []).getD j 0 = pkF w (2 * R) (s01 m Q R c j)) ∧
  (∀ c < m + 1, D.getD c 0 = pkF w (2 * R) (dD m o c)) ∧
  ∀ c < m + 1, A.getD c 0 = pkF w (2 * R) fun ρ => le1 c (rIdx Q R ρ)

theorem rootL_tables {w m Q R o : ℕ} {P S : List (List ℕ)} {D A : List ℕ}
    (h : TablesOK w m Q R o P S D A) :
    ((List.range (m + 1)).map fun c => (rootT w m R o P S D A c, o)) = rootL w m Q R o := by
  obtain ⟨hP, hS, hD, hA⟩ := h
  refine List.map_congr_left fun c hc => ?_
  have hc := List.mem_range.1 hc
  have e1 : sm (fun j => (S.getD c []).getD j 0) m = sm (fun j => pkF w (2 * R) (s01 m Q R c j)) m := by
    rw [sm_eq, sm_eq]; exact sum_congr rfl fun j hj => hS c hc j (mem_range.1 hj)
  have e2 : sm (fun j => pkB (w * (2 * R)) 5 (P.getD j []) * (S.getD c []).getD j 0) m
      = sm (fun j => numP (w * (2 * R)) m j * pkF w (2 * R) (s01 m Q R c j)) m := by
    rw [sm_eq, sm_eq]
    exact sum_congr rfl fun j hj => by rw [hS c hc j (mem_range.1 hj), hP j (mem_range.1 hj), numP]
  rw [rootT, rootN, e1, e2, hD c hc, hA c hc]

/-! ### Conditions that are checked for each `m` -/

/-- The rows contain every last magnitude with all signs, in opposite pairs. -/
def RowsOK (m Q R : ℕ) : Prop :=
  R = (m + 1) * Q ∧ (m + 1) * (m + 1) ≤ 2 * R ∧
  (∀ i < m + 1, (signs m).Perm ((List.range Q).map (fun t => rowS m Q R (i * Q + t))
    ++ (List.range Q).map fun t => rowS m Q R (R + (i * Q + t)))) ∧
  (∀ i < m + 1, ∀ t < Q, rIdx Q R (i * Q + t) = i) ∧
  ∀ ρ < R, rIdx Q R (R + ρ) = rIdx Q R ρ ∧ rowS m Q R (R + ρ) = (rowS m Q R ρ).map fun a => -a

/-- The ranks are nonnegative with sum `o`. -/
def OrdersOK (m o : ℕ) : Prop := ∀ r ∈ orders m, r.length = m ∧ (∀ j < m, 0 ≤ r.getD j 0) ∧ sm (rk r) m = o

theorem le1_le (c i : ℕ) : le1 c i ≤ 1 := by unfold le1; cases Nat.ble c i <;> simp

theorem good_rowC {v m Q R o : ℕ} (hov : o < 2 ^ v) (ho : m + 1 ≤ o) (hO : OrdersOK m o) :
    Good v (rowC m Q R o) := by
  intro a ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
  refine ⟨hov, fun n => ?_⟩
  simp only [dgt]
  have hs := sum_s01_le m Q R c (n % (2 * R))
  split
  · have := le1_le c (n % (2 * R) % (m + 1))
    rw [dD]; omega
  · omega
  · have := le1_le c (rIdx Q R (n % (2 * R)))
    omega
  · rename_i b _
    have h1 : ∑ j ∈ range m, rk ((orders m).getD b []) j * s01 m Q R c j (n % (2 * R))
        ≤ ∑ j ∈ range m, rk ((orders m).getD b []) j * 2 :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (s01_le _ _ _ _ _ _)
    rw [← sum_mul, ← sm_eq (rk _)] at h1
    by_cases hb : b < (orders m).length
    · rw [List.getD_eq_getElem _ _ hb] at h1 ⊢
      rw [(hO _ (List.getElem_mem hb)).2.2] at h1
      omega
    · rw [List.getD_eq_default _ _ (not_lt.1 hb)]
      simp [rk]

/-! ### Values of the forms -/

section Values

variable {m : ℕ} (b : Fin (m + 1) → ℝ)

/-- The values `∑ s j * (others of b) j`. -/
noncomputable def tv (i : ℕ) (s : List ℤ) : ℝ := ev s fun j => if j < i then ext b j else ext b (j + 1)

theorem place_eq (i j : ℕ) : ext b (place i j) = if j < i then ext b j else ext b (j + 1) := by
  unfold place
  by_cases h : j < i
  · have h' : Nat.blt j i = true := by rw [Nat.blt_eq]; exact h
    rw [h', ite_eq_left h]; rfl
  · have h' : Nat.blt j i = false := by rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact h
    rw [h', ite_eq_right h]; rfl

theorem place_le {i j : ℕ} (hj : j < m) : place i j ≤ m := by
  unfold place
  cases Nat.blt j i <;> simp <;> omega

theorem sum_le1 {p : ℕ} (hp : p ≤ m) :
    ∑ c ∈ range (m + 1), (le1 c p : ℝ) * diffs b c = ext b p := by
  rw [← sum_diffs, ← sum_subset (range_subset_range.2 (by omega : p + 1 ≤ m + 1))]
  · refine sum_congr rfl fun c hc => ?_
    have : Nat.ble c p = true := by
      rw [Nat.ble_eq]; have := mem_range.1 hc; omega
    simp [le1, this]
  · intro c _ hc
    have : Nat.ble c p = false := by
      rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; intro h
      exact hc (mem_range.2 (by omega))
    simp [le1, this]

theorem s01_cast (Q R c j ρ : ℕ) : (s01 m Q R c j ρ : ℝ)
    = 1 + (zs (rSgn m Q R ρ j) : ℝ) * le1 c (place (rIdx Q R ρ) j) := by
  unfold s01 le1
  cases Nat.ble c (place (rIdx Q R ρ) j) <;> cases rSgn m Q R ρ j <;> norm_num [zs]

/-- The value of a combination of the others with ranks `r`. -/
theorem sum_ranks (Q R ρ : ℕ) (r : ℕ → ℕ) :
    ∑ c ∈ range (m + 1), ((∑ j ∈ range m, r j * s01 m Q R c j ρ : ℕ) - (∑ j ∈ range m, r j : ℕ) : ℝ)
        * diffs b c
      = ∑ j ∈ range m, (zs (rSgn m Q R ρ j) : ℝ) * r j * ext b (place (rIdx Q R ρ) j) := by
  have h1 : ∀ c, ((∑ j ∈ range m, r j * s01 m Q R c j ρ : ℕ) - (∑ j ∈ range m, r j : ℕ) : ℝ) * diffs b c
      = ∑ j ∈ range m, (zs (rSgn m Q R ρ j) : ℝ) * r j
          * (le1 c (place (rIdx Q R ρ) j) * diffs b c) := by
    intro c
    push_cast
    rw [← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [s01_cast]; ring
  rw [sum_congr rfl fun c _ => h1 c, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, sum_le1 b (place_le (mem_range.1 hj))]

theorem ev_zip (B : ℕ → ℝ) : ∀ (m : ℕ) (f : ℕ → ℤ) (r : List ℤ), r.length = m →
    ev (List.zipWith (· * ·) ((List.range m).map f) r) B
      = ∑ j ∈ range m, (f j : ℝ) * (r.getD j 0 : ℤ) * B j := by
  intro m
  induction m generalizing B with
  | zero => intro f r _; simp [ev]
  | succ m ih =>
    intro f r hr
    match r, hr with
    | a :: r, hr =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.zipWith_cons_cons, ev,
        ih _ _ _ (by simpa using hr), sum_range_succ', add_comm]
      simp

theorem ev_root (Q R o n : ℕ) (x : ℕ → ℝ) : ev (frm (rowC m Q R o) n) x
    = ∑ c ∈ range (m + 1), ((dgt m Q R o c n : ℝ) - o) * x c := by
  rw [frm, rowC, List.map_map, show ((fun a : Corner => ((a.1 n : ℕ) : ℤ) - (a.2 : ℤ)) ∘
    fun c => ((dgt m Q R o c, o) : Corner)) = fun c => ((dgt m Q R o c n : ℕ) : ℤ) - (o : ℤ) from rfl,
    ev_map_range]
  refine sum_congr rfl fun c _ => ?_
  push_cast; ring

theorem val_T {Q R o ρ : ℕ} (ho : m ≤ o) (hρ : ρ < 2 * R) :
    ev (frm (rowC m Q R o) (1 * (2 * R) + ρ)) (diffs b) = tv b (rIdx Q R ρ) (rowS m Q R ρ) := by
  rw [ev_root, tv, rowS, ev_map_range]
  simp only [dgt_block hρ]
  have h := sum_ranks b Q R ρ fun _ => 1
  simp only [one_mul, Nat.cast_one, mul_one, sum_const, card_range, smul_eq_mul] at h
  simp only [← place_eq]
  rw [← h]
  refine sum_congr rfl fun c _ => ?_
  push_cast [Nat.cast_sub ho]; ring

theorem val_A {Q R o ρ : ℕ} (ho : m ≤ o) (hρ : ρ < 2 * R) (hi : rIdx Q R ρ ≤ m) :
    ev (frm (rowC m Q R o) (2 * (2 * R) + ρ)) (diffs b)
      = ext b (rIdx Q R ρ) - tv b (rIdx Q R ρ) (rowS m Q R ρ) := by
  rw [← val_T b ho hρ, ev_root, ev_root, ← sum_le1 b hi, ← sum_sub_distrib]
  simp only [dgt_block hρ]
  refine sum_congr rfl fun c _ => ?_
  have h1 := sum_s01_le m Q R c ρ
  rw [Nat.cast_sub (by omega)]
  push_cast [Nat.cast_sub ho]; ring

theorem val_W {Q R o ρ d : ℕ} (hO : OrdersOK m o) (hρ : ρ < 2 * R) (hd : d < (orders m).length) :
    ev (frm (rowC m Q R o) (3 * (2 * R) + (d * (2 * R) + ρ))) (diffs b)
      = tv b (rIdx Q R ρ) (List.zipWith (· * ·) (rowS m Q R ρ) ((orders m).getD d [])) := by
  obtain ⟨h1, h2, h3⟩ := hO _ (List.getElem_mem hd)
  rw [← List.getD_eq_getElem _ [] hd] at h1 h2 h3
  rw [show 3 * (2 * R) + (d * (2 * R) + ρ) = (d + 3) * (2 * R) + ρ by ring, ev_root, tv, rowS,
    ev_zip _ _ _ _ h1]
  simp only [dgt_block hρ]
  have h := sum_ranks b Q R ρ (rk ((orders m).getD d []))
  rw [← sm_eq (rk _), h3] at h
  rw [h]
  refine sum_congr rfl fun j hj => ?_
  rw [place_eq]
  congr 2
  have h4 : ((rk ((orders m).getD d []) j : ℕ) : ℤ) = ((orders m).getD d []).getD j 0 :=
    Int.toNat_of_nonneg (h2 j (mem_range.1 hj))
  exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h4

theorem val_D {Q R o i j : ℕ} (ho : 2 ≤ o) (hi : i < m + 1) (hj : j < m + 1)
    (hR : (m + 1) * (m + 1) ≤ 2 * R) :
    ev (frm (rowC m Q R o) (i * (m + 1) + j)) (diffs b) = ext b j - 2 * ext b i := by
  have hρ : i * (m + 1) + j < 2 * R := by
    have := Nat.mul_le_mul_right (m + 1) (Nat.lt_succ_iff.1 hi)
    have e : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by ring
    omega
  have h1 : (i * (m + 1) + j) / (m + 1) = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  have h2 : (i * (m + 1) + j) % (m + 1) = j := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [ev_root, ← sum_le1 b (Nat.lt_succ_iff.1 hi), ← sum_le1 b (Nat.lt_succ_iff.1 hj), mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  have h3 : dgt m Q R o c (i * (m + 1) + j) = le1 c j + o - 2 * le1 c i := by
    have := dgt_block (m := m) (Q := Q) (o := o) (c := c) (b := 0) hρ
    rw [zero_mul, zero_add] at this
    rw [this, dD, h1, h2]
  have h4 := le1_le c i
  rw [h3, Nat.cast_sub (by omega)]
  push_cast; ring

/-! ### The count in a row -/

theorem tv_neg (i : ℕ) (s : List ℤ) : tv b i (s.map fun a => -a) = -tv b i s := by
  unfold tv
  generalize (fun j => if j < i then ext b j else ext b (j + 1)) = B
  induction s generalizing B with
  | nil => simp [ev]
  | cons a s ih => simp only [List.map_cons, ev, ih]; push_cast; ring

theorem tv_rev (i : ℕ) : ∀ (s r : List ℤ) (B : ℕ → ℝ), s.length = r.length →
    ev (List.zipWith (· * ·) s r) B + ev (List.zipWith (· * ·) s (rev m r)) B = (m + 1) * ev s B
  | [], [], B, _ => by simp [ev]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: s, c :: r, B, h => by
    have := tv_rev i s r (fun n => B (n + 1)) (by simpa using h)
    simp only [rev, List.map_cons, List.zipWith_cons_cons, ev] at this ⊢
    push_cast
    linarith

theorem ev_forms {i : ℕ} (a : ℤ) {l : List ℤ} (hl : i ≤ l.length) :
    ev (sfx (ins a i l)) (diffs b) = a * ext b i + tv b i l := by
  rw [ev_sfx_diffs, ev_ins _ _ _ _ hl]; rfl

open Classical in
/-- At most one of an order and its reverse fails if the sum is positive. -/
theorem ind_le {i : ℕ} (hi : i ≤ m) {s r : List ℤ} (hs : s.length = m) (hr : r.length = m) :
    ind (diffs b) (forms m i s r) ≤ if 0 < tv b i s ∧ 0 < ext b i - tv b i s then
      (if 0 < tv b i (List.zipWith (· * ·) s r) then (1 : ℝ) else 0)
        + (if 0 < tv b i (List.zipWith (· * ·) s (rev m r)) then 1 else 0) - 1 else 0 := by
  have hsum := tv_rev (m := m) i s r (fun j => if j < i then ext b j else ext b (j + 1)) (by rw [hs, hr])
  change tv b i _ + tv b i _ = (m + 1) * tv b i s at hsum
  have h2 : List.zipWith (· * ·) s (rev m r)
      = List.zipWith (fun a c => a * ((m : ℤ) + 1 - c)) s r := by
    rw [rev, List.zipWith_map_right]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold ind forms
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [ev_forms b _ (by omega), ev_forms b _ (by rw [List.length_map]; omega),
    ev_forms b _ (by simp [hs, hr, hi]), ev_forms b _ (by simp [hs, hr, hi]), ← h2, tv_neg]
  push_cast
  simp only [zero_mul, zero_add, one_mul, ← sub_eq_add_neg]
  by_cases h : 0 < tv b i s ∧ 0 < ext b i - tv b i s
  · have h3 : 0 < (m + 1 : ℝ) * tv b i s := mul_pos hm h.1
    rw [ite_eq_left h]
    split_ifs <;> first | (exfalso; linarith) | (exfalso; tauto) | norm_num
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]

/-- All orders of a row. -/
noncomputable def rowN (i : ℕ) (s : List ℤ) : ℝ := ((orders m).map fun r => ind (diffs b) (forms m i s r)).sum

open Classical in
theorem rowN_le {i : ℕ} (hi : i ≤ m) {s : List ℤ} (hs : s.length = m) :
    rowN b i s ≤ if 0 < tv b i s ∧ 0 < ext b i - tv b i s then
      2 * ((orders m).map fun r => if 0 < tv b i (List.zipWith (· * ·) s r) then (1 : ℝ) else 0).sum
        - m.factorial else 0 := by
  have h1 : rowN b i s ≤ _ := List.sum_le_sum fun r hr => ind_le b hi hs (length_orders r hr)
  refine h1.trans (le_of_eq ?_)
  split_ifs with h
  · have e : ∀ (l : List (List ℤ)) (f g : List ℤ → ℝ), (l.map fun r => f r + g r - 1).sum
        = (l.map f).sum + (l.map g).sum - l.length := by
      intro l f g
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
    rw [e, sum_orders_rev m fun r => if 0 < tv b i (List.zipWith (· * ·) s r) then (1 : ℝ) else 0,
      card_orders]
    ring
  · simp

theorem length_rowS (Q R ρ : ℕ) : (rowS m Q R ρ).length = m := by simp [rowS]

/-- The rows and what the checker counts. -/
theorem rowN_le_cnt {Q R o h ρ : ℕ} (ho : m ≤ o) (hO : OrdersOK m o) (hh : m.factorial = 2 * h)
    (hρ : ρ < 2 * R) (hi : rIdx Q R ρ ≤ m) :
    rowN b (rIdx Q R ρ) (rowS m Q R ρ) ≤ 2 * ((cnt (2 * R) m.factorial
      (psn fun n => ev (frm (rowC m Q R o) n) (diffs b)) ρ - h : ℕ) : ℝ) := by
  classical
  refine (rowN_le b hi (length_rowS Q R ρ)).trans ?_
  split_ifs with h1
  · have hT : psn (fun n => ev (frm (rowC m Q R o) n) (diffs b)) (1 * (2 * R) + ρ) = 1 := by
      rw [psn, val_T b ho hρ, ite_eq_left h1.1]
    have hA : psn (fun n => ev (frm (rowC m Q R o) n) (diffs b)) (2 * (2 * R) + ρ) = 1 := by
      rw [psn, val_A b ho hρ hi, ite_eq_left h1.2]
    have hK : ((∑ d ∈ range m.factorial, psn (fun n => ev (frm (rowC m Q R o) n) (diffs b))
        (3 * (2 * R) + (d * (2 * R) + ρ)) : ℕ) : ℝ) = ((orders m).map fun r =>
          if 0 < tv b (rIdx Q R ρ) (List.zipWith (· * ·) (rowS m Q R ρ) r) then (1 : ℝ) else 0).sum := by
      rw [← sum_getD _ [], card_orders]
      push_cast
      refine sum_congr rfl fun d hd => ?_
      rw [psn, val_W b hO hρ (by rw [card_orders]; exact mem_range.1 hd)]
      split_ifs <;> simp
    rw [cnt, hT, hA, one_mul, one_mul, ← hK, hh]
    set K := ∑ d ∈ range (2 * h), psn (fun n => ev (frm (rowC m Q R o) n) (diffs b))
      (3 * (2 * R) + (d * (2 * R) + ρ))
    have : (K : ℝ) ≤ ((K - h : ℕ) : ℝ) + h := by 
      have : K ≤ (K - h) + h := by omega
      exact_mod_cast this
    push_cast
    linarith
  · positivity

/-! ### The main estimate -/

/-- The weight of the side condition `ρ`. -/
def wtD (m κ ρ : ℕ) : ℕ :=
  bif Nat.blt (ρ / (m + 1)) (ρ % (m + 1)) then κ * (m - 1 - ρ / (m + 1)) else 0

open Classical in
/-- What a bound for `Phi` at the root says about `Fd`. -/
theorem Fd_le_of_Phi {Q R o h κ bound : ℕ} (hoo : 2 ≤ o) (ho : m ≤ o) (hO : OrdersOK m o)
    (hR : RowsOK m Q R) (hh : m.factorial = 2 * h)
    (hΦ : Phi R m.factorial h (wtD m κ) (psn fun n => ev (frm (rowC m Q R o) n) (diffs b)) ≤ bound) :
    Fd b * (2 ^ m * m.factorial) + 4 * ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      (wtD m κ (i * (m + 1) + j) : ℝ) * (if 0 < ext b j - 2 * ext b i then 1 else 0) ≤ 4 * bound := by
  obtain ⟨hRQ, hkk, hperm, hidx, hneg⟩ := hR
  set p := psn fun n => ev (frm (rowC m Q R o) n) (diffs b) with hp
  have hF := Fd_mul_le (orders_complete m) b
  rw [weight_items] at hF
  -- pairs of rows
  have hpair : ∀ ρ < R, rIdx Q R ρ ≤ m → rowN b (rIdx Q R ρ) (rowS m Q R ρ)
      + rowN b (rIdx Q R ρ) (rowS m Q R (R + ρ))
      ≤ 2 * ((max (cnt (2 * R) m.factorial p ρ - h) (cnt (2 * R) m.factorial p (R + ρ) - h) : ℕ) : ℝ) := by
    intro ρ hρ hi
    have a1 := rowN_le_cnt b ho hO hh (Q := Q) (R := R) (ρ := ρ) (by omega) hi
    have a2 := rowN_le_cnt b ho hO hh (Q := Q) (R := R) (ρ := R + ρ) (by omega)
      (by rw [(hneg ρ hρ).1]; exact hi)
    rw [(hneg ρ hρ).1] at a2
    have b1 := rowN_le b hi (length_rowS Q R ρ)
    have b2 := rowN_le b hi (length_rowS Q R (R + ρ))
    have c1 : ((cnt (2 * R) m.factorial p ρ - h : ℕ) : ℝ)
        ≤ ((max (cnt (2 * R) m.factorial p ρ - h) (cnt (2 * R) m.factorial p (R + ρ) - h) : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_left _ _)
    have c2 : ((cnt (2 * R) m.factorial p (R + ρ) - h : ℕ) : ℝ)
        ≤ ((max (cnt (2 * R) m.factorial p ρ - h) (cnt (2 * R) m.factorial p (R + ρ) - h) : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_right _ _)
    rcases le_or_gt (tv b (rIdx Q R ρ) (rowS m Q R ρ)) 0 with ht | ht
    · rw [ite_eq_right fun h' => absurd h'.1 (not_lt.2 ht)] at b1
      linarith
    · rw [ite_eq_right fun h' => ?_] at b2
      · linarith
      · have := h'.1
        rw [(hneg ρ hρ).2, tv_neg] at this
        linarith
  -- all rows
  have hrows : ((List.range (m + 1)).map fun i => ((signs m).map fun s =>
      ((orders m).map fun r => ind (diffs b) (forms m i s r)).sum).sum).sum
      ≤ 2 * ((∑ ρ ∈ range R, max (cnt (2 * R) m.factorial p ρ - h)
        (cnt (2 * R) m.factorial p (R + ρ) - h) : ℕ) : ℝ) := by
    rw [sum_list_range]
    push_cast [hRQ]
    rw [sum_range_blocks, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    rw [((hperm i hi).map _).sum_eq, List.map_append, List.sum_append, List.map_map, List.map_map,
      sum_list_range, sum_list_range, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun t ht => ?_
    have ht := mem_range.1 ht
    have hx := hidx i hi t ht
    have hlt : i * Q + t < R := by
      rw [hRQ]
      calc i * Q + t < (i + 1) * Q := by rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have := hpair (i * Q + t) hlt (by rw [hx]; omega)
    rw [hx] at this
    push_cast [← hRQ] at this ⊢
    exact this
  -- side conditions
  have hside : ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      (wtD m κ (i * (m + 1) + j) : ℝ) * (if 0 < ext b j - 2 * ext b i then 1 else 0)
      ≤ ((∑ ρ ∈ range (2 * R), p ρ * wtD m κ ρ : ℕ) : ℝ) := by
    have e1 : ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
        (wtD m κ (i * (m + 1) + j) : ℝ) * (if 0 < ext b j - 2 * ext b i then 1 else 0)
        = ∑ ρ ∈ range ((m + 1) * (m + 1)), ((p ρ * wtD m κ ρ : ℕ) : ℝ) := by
      rw [sum_range_blocks]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [hp, psn, val_D b hoo (mem_range.1 hi) (mem_range.1 hj) hkk]
      split_ifs <;> simp
    rw [e1]
    push_cast
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hkk) fun _ _ _ => by positivity
  have hb : ((∑ ρ ∈ range R, max (cnt (2 * R) m.factorial p ρ - h)
      (cnt (2 * R) m.factorial p (R + ρ) - h) : ℕ) : ℝ)
      + ((∑ ρ ∈ range (2 * R), p ρ * wtD m κ ρ : ℕ) : ℝ) ≤ bound := by exact_mod_cast hΦ
  linarith

end Values

end Shepp.Small.Fast
