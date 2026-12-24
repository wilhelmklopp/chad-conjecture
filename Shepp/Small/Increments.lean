import Shepp.Small.Checker

/-!
# The increment `Fd b` as a finite count

For magnitudes `b 0 ≤ … ≤ b m` the number `2 ^ m * m! * Fd b` counts triples of a last magnitude, signs
and an order of the others, each described by four linear forms in `b`. In the variables
`b 0, b 1 - b 0, b 2 - b 1, …` the ordered magnitudes are the cone of all `x ≥ 0`, so the checker
applies.
-/

open Finset

namespace Shepp.Small

/-- Insert `a` at place `i`. -/
def ins (a : ℤ) : ℕ → List ℤ → List ℤ
  | 0, l => a :: l
  | _ + 1, [] => [a]
  | i + 1, c :: l => c :: ins a i l

/-- Suffix sums: the coefficients in the variables `b 0, b 1 - b 0, …`. -/
def sfx : List ℤ → List ℤ
  | [] => []
  | c :: l => (c + (sfx l).headD 0) :: sfx l

/-- All sign vectors of length `m`. -/
def signs : ℕ → List (List ℤ)
  | 0 => [[]]
  | m + 1 => (signs m).flatMap fun l => [1 :: l, (-1) :: l]

/-- All orders of `1, …, m`. -/
def orders : ℕ → List (List ℤ)
  | 0 => [[]]
  | m + 1 => (orders m).flatMap fun l => (List.range (m + 1)).map fun i => ins ((m : ℤ) + 1) i l

/-- The four forms of a triple: sum `T` of the others, `b i - T`, position `W`, and `(m+1) T - W`. -/
def forms (m i : ℕ) (s r : List ℤ) : List (List ℤ) :=
  [sfx (ins 0 i s), sfx (ins 1 i (s.map fun a => -a)), sfx (ins 0 i (List.zipWith (· * ·) s r)),
    sfx (ins 0 i (List.zipWith (fun a c => a * ((m : ℤ) + 1 - c)) s r))]

/-- All triples for `m + 1` magnitudes. -/
def items (m : ℕ) : List Item :=
  (List.range (m + 1)).flatMap fun i => (signs m).flatMap fun s =>
    (orders m).map fun r => (1, forms m i s r)

/-! ### Values of the lists -/

theorem ev_ofFn : ∀ {m : ℕ} (f : Fin m → ℤ) (B : ℕ → ℝ),
    ev (List.ofFn f) B = ∑ j : Fin m, (f j : ℝ) * B j
  | 0, f, B => by simp [ev]
  | m + 1, f, B => by
    rw [List.ofFn_succ, ev, ev_ofFn, Fin.sum_univ_succ]
    simp

theorem ev_ins (a : ℤ) : ∀ (i : ℕ) (l : List ℤ) (B : ℕ → ℝ), i ≤ l.length →
    ev (ins a i l) B = a * B i + ev l fun j => if j < i then B j else B (j + 1)
  | 0, l, B, _ => by simp [ins, ev]
  | i + 1, [], B, h => by simp at h
  | i + 1, c :: l, B, h => by
    simp only [ins, ev]
    rw [ev_ins a i l _ (by simpa using h)]
    simp only [Nat.zero_lt_succ, ite_true, Nat.add_lt_add_iff_right]
    ring

theorem headD_sfx (l : List ℤ) : (sfx l).headD 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [sfx, List.headD_cons, ih, List.sum_cons]

theorem ev_add_const (l : List ℤ) (B : ℕ → ℝ) (c : ℝ) :
    ev l (fun j => c + B j) = l.sum * c + ev l B := by
  induction l generalizing B with
  | nil => simp [ev]
  | cons a l ih =>
    simp only [ev, List.sum_cons]
    rw [ih fun n => B (n + 1)]
    push_cast; ring

theorem ev_sfx (l : List ℤ) (x : ℕ → ℝ) :
    ev (sfx l) x = ev l fun j => ∑ t ∈ range (j + 1), x t := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    simp only [sfx, ev, headD_sfx, ih]
    have : (fun n => ∑ t ∈ range (n + 1 + 1), x t)
        = fun n => x 0 + ∑ t ∈ range (n + 1), x (t + 1) := by
      funext n; rw [sum_range_succ', add_comm]
    rw [this, ev_add_const]
    simp; ring

theorem length_ins (a : ℤ) : ∀ (i : ℕ) (l : List ℤ), (ins a i l).length = l.length + 1
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: l => by simp [ins, length_ins a i l]

theorem length_sfx (l : List ℤ) : (sfx l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [sfx, ih]

theorem length_signs {m : ℕ} : ∀ s ∈ signs m, s.length = m := by
  induction m with
  | zero => intro s hs; simp [signs] at hs; simp [hs]
  | succ m ih =>
    intro s hs
    simp only [signs, List.mem_flatMap] at hs
    obtain ⟨l, hl, hs⟩ := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [ih l hl]

theorem length_orders {m : ℕ} : ∀ r ∈ orders m, r.length = m := by
  induction m with
  | zero => intro s hs; simp [orders] at hs; simp [hs]
  | succ m ih =>
    intro s hs
    simp only [orders, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨l, hl, i, _, rfl⟩ := hs
    rw [length_ins, ih l hl]

theorem length_forms {m i : ℕ} {s r : List ℤ} (hs : s.length = m) (hr : r.length = m) :
    ∀ f ∈ forms m i s r, f.length = m + 1 := by
  intro f hf
  simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    simp [length_sfx, length_ins, hs, hr]

theorem length_items {m : ℕ} : ∀ it ∈ items m, ∀ f ∈ it.2, f.length = m + 1 := by
  intro it hit
  simp only [items, List.mem_flatMap, List.mem_map] at hit
  obtain ⟨i, _, s, hs, r, hr, rfl⟩ := hit
  exact length_forms (length_signs s hs) (length_orders r hr)

/-! ### Weights of lists -/

open Classical in
/-- `1` if all forms are positive. -/
noncomputable def ind (x : ℕ → ℝ) (fs : List (List ℤ)) : ℝ := if ∀ f ∈ fs, 0 < ev f x then 1 else 0

theorem ind_nonneg (x : ℕ → ℝ) (fs : List (List ℤ)) : 0 ≤ ind x fs := by
  unfold ind; split_ifs <;> norm_num

theorem weight_append (x : ℕ → ℝ) (L M : List Item) :
    weight x (L ++ M) = weight x L + weight x M := by
  induction L with
  | nil => simp [weight]
  | cons it L ih =>
    obtain ⟨w, fs⟩ := it
    simp only [List.cons_append, weight, ih]; ring

theorem weight_flatMap {α : Type*} (x : ℕ → ℝ) (L : List α) (F : α → List Item) :
    weight x (L.flatMap F) = (L.map fun a => weight x (F a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, weight_append, ih, List.map_cons, List.sum_cons]

theorem weight_map {α : Type*} (x : ℕ → ℝ) (L : List α) (F : α → List (List ℤ)) :
    weight x (L.map fun a => (1, F a)) = (L.map fun a => ind x (F a)).sum := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, weight, ih, List.sum_cons, ind, Nat.cast_one]

/-- A sum over a type is at most the sum over a list that contains the images of all elements. -/
theorem sum_le_list_sum {X Y : Type*} [Fintype X] [DecidableEq Y] (key : X → Y)
    (hkey : Function.Injective key) (L : List Y) (hL : ∀ a, key a ∈ L) (g : Y → ℝ)
    (hg : ∀ y, 0 ≤ g y) : ∑ a, g (key a) ≤ (L.map g).sum := by
  have aux : ∀ (L : List Y) (S : Finset Y), (∀ y ∈ S, y ∈ L) → ∑ y ∈ S, g y ≤ (L.map g).sum := by
    intro L
    induction L with
    | nil =>
      intro S hS
      have : S = ∅ := eq_empty_of_forall_notMem fun y hy => by simpa using hS y hy
      simp [this]
    | cons c L ih =>
      intro S hS
      have h1 := ih (S.erase c) fun y hy => by
        have := hS y (mem_of_mem_erase hy)
        exact (List.mem_cons.1 this).resolve_left (ne_of_mem_erase hy)
      rw [List.map_cons, List.sum_cons]
      by_cases hc : c ∈ S
      · rw [← add_sum_erase S g hc]; linarith
      · rw [erase_eq_of_notMem hc] at h1
        linarith [hg c]
  rw [← sum_image (f := g) fun a _ b _ h => hkey h]
  refine aux L _ fun y hy => ?_
  obtain ⟨a, _, rfl⟩ := mem_image.1 hy
  exact hL a

/-! ### The count -/

/-- The integer sign of a Boolean. -/
def zs (e : Bool) : ℤ := if e then 1 else -1

theorem cast_zs (e : Bool) : (zs e : ℝ) = sg e := by cases e <;> simp [zs, sg]

theorem mem_signs : ∀ {m : ℕ} (e : Fin m → Bool), List.ofFn (fun j => zs (e j)) ∈ signs m
  | 0, _ => by simp [signs]
  | m + 1, e => by
    rw [List.ofFn_succ]
    simp only [signs, List.mem_flatMap]
    refine ⟨_, mem_signs fun j => e j.succ, ?_⟩
    cases h : e 0 <;> simp [zs]

theorem zs_injective {m : ℕ} :
    Function.Injective fun e : Fin m → Bool => List.ofFn fun j => zs (e j) := by
  intro e e' h
  have h' := List.ofFn_injective h
  funext j
  have := congrFun h' j
  revert this
  cases e j <;> cases e' j <;> simp [zs]

theorem rank_injective {m : ℕ} :
    Function.Injective fun σ : Equiv.Perm (Fin m) => List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1) := by
  intro σ τ h
  have h' := List.ofFn_injective h
  ext j
  have := congrFun h' j
  omega

/-- The magnitudes continued to all indices. -/
def ext {m : ℕ} (b : Fin (m + 1) → ℝ) (n : ℕ) : ℝ := b ⟨min n m, by omega⟩

/-- The variables `b 0, b 1 - b 0, …`. -/
def diffs {m : ℕ} (b : Fin (m + 1) → ℝ) : ℕ → ℝ
  | 0 => ext b 0
  | n + 1 => ext b (n + 1) - ext b n

theorem sum_diffs {m : ℕ} (b : Fin (m + 1) → ℝ) (j : ℕ) :
    ∑ t ∈ range (j + 1), diffs b t = ext b j := by
  induction j with
  | zero => simp [diffs]
  | succ j ih => rw [sum_range_succ, ih, diffs]; ring

theorem diffs_nonneg {m : ℕ} {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (hmono : Monotone b) :
    ∀ n, 0 ≤ diffs b n := by
  intro n
  cases n with
  | zero => exact (hb _).le
  | succ n =>
    refine sub_nonneg.2 (hmono ?_)
    rw [Fin.mk_le_mk]
    omega

theorem ext_others {m : ℕ} (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (j : Fin m) :
    (if (j : ℕ) < i then ext b j else ext b (j + 1)) = others b i j := by
  unfold ext others
  have hj := j.isLt
  split_ifs with h
  · congr 1
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact h)]
    ext; simp
  · congr 1
    rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simpa using h)]
    ext; simp

/-- The value of an inserted list. -/
theorem ev_form {m : ℕ} (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (a : ℤ) (f : Fin m → ℤ) :
    ev (sfx (ins a i (List.ofFn f))) (diffs b) = a * b i + ∑ j, (f j : ℝ) * others b i j := by
  rw [ev_sfx]
  simp only [sum_diffs]
  rw [ev_ins _ _ _ _ (by rw [List.length_ofFn]; omega), ev_ofFn]
  simp only [ext_others]
  congr 2
  unfold ext
  congr 1
  ext; simp; omega

theorem zipWith_ofFn {m : ℕ} (F : ℤ → ℤ → ℤ) (f g : Fin m → ℤ) :
    List.zipWith F (List.ofFn f) (List.ofFn g) = List.ofFn fun j => F (f j) (g j) := by
  apply List.ext_getElem <;> simp

/-- If the event of a triple with positive sum occurs, its four forms are positive. -/
theorem ind_forms {m : ℕ} (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (e : Fin m → Bool)
    (σ : Equiv.Perm (Fin m)) (h1 : 0 < ∑ j, others b i j * sg (e j))
    (h2 : ∑ j, others b i j * sg (e j) < b i)
    (h3 : |lin (fun j => others b i j * sg (e j)) (wt σ)| < ∑ j, others b i j * sg (e j)) :
    ind (diffs b) (forms m i (List.ofFn fun j => zs (e j))
      (List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1))) = 1 := by
  classical
  set T := ∑ j, others b i j * sg (e j) with hT
  set W := ∑ j, others b i j * sg (e j) * (((σ j : ℕ) : ℝ) + 1) with hW
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlin : lin (fun j => others b i j * sg (e j)) (wt σ) * (m + 1) = 2 * W - (m + 1) * T := by
    rw [lin, sum_mul, hW, hT, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [wt]; field_simp; ring
  rw [abs_lt] at h3
  have h4 := mul_lt_mul_of_pos_right h3.1 hm
  have h5 := mul_lt_mul_of_pos_right h3.2 hm
  rw [hlin] at h4 h5
  rw [ind, ite_eq_left]
  intro f hf
  simp only [forms, List.mem_cons, List.not_mem_nil, or_false, List.map_ofFn, zipWith_ofFn] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rw [ev_form]
    have : ∑ j, ((zs (e j) : ℤ) : ℝ) * others b i j = T :=
      sum_congr rfl fun j _ => by rw [cast_zs]; ring
    rw [this]; simpa using h1
  · rw [ev_form]
    have : ∑ j, ((((fun a : ℤ => -a) ∘ fun j => zs (e j)) j : ℤ) : ℝ) * others b i j = -T := by
      rw [hT, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [Function.comp]
      push_cast
      rw [cast_zs]; ring
    rw [this]; push_cast; linarith
  · rw [ev_form]
    have : ∑ j, ((zs (e j) * (((σ j : ℕ) : ℤ) + 1) : ℤ) : ℝ) * others b i j = W := by
      refine sum_congr rfl fun j _ => ?_
      push_cast
      rw [cast_zs]; ring
    rw [this]; push_cast; linarith
  · rw [ev_form]
    have : ∑ j, ((zs (e j) * ((m : ℤ) + 1 - (((σ j : ℕ) : ℤ) + 1)) : ℤ) : ℝ) * others b i j
        = (m + 1) * T - W := by
      rw [hT, hW, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      rw [cast_zs]; ring
    rw [this]; push_cast; linarith

/-- The orders in the list are all orders. -/
def OrdersComplete (m : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), List.ofFn (fun j => (((σ j : ℕ) : ℤ) + 1)) ∈ orders m

/-- `Fd` is bounded by the weight of all triples. -/
theorem Fd_mul_le {m : ℕ} (hord : OrdersComplete m) (b : Fin (m + 1) → ℝ) :
    Fd b * (2 ^ m * m.factorial) ≤ 2 * weight (diffs b) (items m) := by
  classical
  set A : Fin (m + 1) → (Fin m → Bool) → Equiv.Perm (Fin m) → ℝ := fun i e σ =>
    ind (diffs b) (forms m i (List.ofFn fun j => zs (e j)) (List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1)))
    with hA
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  -- `Fd` as a triple sum
  have e1 : Fd b * (2 ^ m * m.factorial) = ∑ i, ∑ e : Fin m → Bool, ∑ σ : Equiv.Perm (Fin m),
      if |lin (others b i) fun j => sg (e j)| < b i ∧
        |lin (fun j => others b i j * sg (e j)) (wt σ)| < |∑ j, others b i j * sg (e j)|
      then (1 : ℝ) else 0 := by
    unfold Fd
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold avgSign
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : |lin (others b i) fun j => sg (e j)| < b i
    · simp only [h, true_and, ite_true]
      unfold PD avgPerm
      rw [div_mul_cancel₀ _ hf.ne']
    · simp [h]
  -- each event has a positive sum after a change of all signs, if necessary
  have e2 : ∀ i (e : Fin m → Bool) σ,
      (if |lin (others b i) fun j => sg (e j)| < b i ∧
        |lin (fun j => others b i j * sg (e j)) (wt σ)| < |∑ j, others b i j * sg (e j)|
      then (1 : ℝ) else 0) ≤ A i e σ + A i (fun j => !e j) σ := by
    intro i e σ
    have h01 := ind_nonneg (diffs b) (forms m i (List.ofFn fun j => zs (e j))
      (List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1)))
    have h02 := ind_nonneg (diffs b) (forms m i (List.ofFn fun j => zs (!e j))
      (List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1)))
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have h1' : |∑ j, others b i j * sg (e j)| < b i := h1
      rcases lt_trichotomy 0 (∑ j, others b i j * sg (e j)) with h0 | h0 | h0
      · rw [abs_of_pos h0] at h1' h2
        have := ind_forms b i e σ h0 h1' h2
        simp only [hA]
        linarith
      · rw [← h0, abs_zero] at h2
        exact absurd h2 (not_lt.2 (abs_nonneg _))
      · rw [abs_of_neg h0] at h1' h2
        have hs : ∀ j, others b i j * sg (!e j) = -(others b i j * sg (e j)) := by
          intro j; cases e j <;> simp [sg]
        have hsum : ∑ j, others b i j * sg (!e j) = -∑ j, others b i j * sg (e j) := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => hs j
        have := ind_forms b i (fun j => !e j) σ (by rw [hsum]; linarith) (by rw [hsum]; exact h1')
          (by
            rw [hsum]
            refine lt_of_eq_of_lt ?_ h2
            rw [← abs_neg]
            congr 1
            unfold lin
            rw [← sum_neg_distrib]
            exact sum_congr rfl fun j _ => by dsimp only; rw [hs]; ring)
        simp only [hA]
        linarith
    · simp only [hA]
      linarith
  have e3 : ∀ i, ∑ e : Fin m → Bool, ∑ σ, A i (fun j => !e j) σ = ∑ e, ∑ σ, A i e σ := by
    intro i
    refine Fintype.sum_bijective (fun (e : Fin m → Bool) j => !e j) ?_ _ _ fun _ => rfl
    exact Function.Involutive.bijective fun e => by funext j; simp
  have e4 : ∑ i, ∑ e, ∑ σ, A i e σ ≤ weight (diffs b) (items m) := by
    have w1 : weight (diffs b) (items m) = ((List.range (m + 1)).map fun i =>
        ((signs m).map fun s => ((orders m).map fun r =>
          ind (diffs b) (forms m i s r)).sum).sum).sum := by
      simp only [items, weight_flatMap, weight_map]
    rw [w1]
    have hsum0 : ∀ i s, 0 ≤ ((orders m).map fun r => ind (diffs b) (forms m i s r)).sum := fun i s =>
      List.sum_nonneg fun y hy => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 hy; exact ind_nonneg _ _
    calc ∑ i, ∑ e, ∑ σ, A i e σ
        ≤ ∑ i : Fin (m + 1), ((signs m).map fun s => ((orders m).map fun r =>
          ind (diffs b) (forms m i s r)).sum).sum := by
          refine sum_le_sum fun i _ => ?_
          refine le_trans (sum_le_sum fun e _ => ?_) (sum_le_list_sum
            (fun e : Fin m → Bool => List.ofFn fun j => zs (e j)) zs_injective (signs m) mem_signs
            (fun s => ((orders m).map fun r => ind (diffs b) (forms m i s r)).sum) (hsum0 i))
          exact sum_le_list_sum (fun σ : Equiv.Perm (Fin m) =>
            List.ofFn fun j => (((σ j : ℕ) : ℤ) + 1)) rank_injective (orders m) hord
            (fun r => ind (diffs b) (forms m i _ r)) fun r => ind_nonneg _ _
      _ ≤ _ := by
          refine sum_le_list_sum (fun i : Fin (m + 1) => (i : ℕ)) Fin.val_injective _
            (fun i => List.mem_range.2 i.isLt)
            (fun i => ((signs m).map fun s => ((orders m).map fun r =>
              ind (diffs b) (forms m i s r)).sum).sum) fun i => ?_
          exact List.sum_nonneg fun y hy => by
            obtain ⟨s, _, rfl⟩ := List.mem_map.1 hy; exact hsum0 i s
  rw [e1]
  calc _ ≤ ∑ i, ∑ e, ∑ σ, (A i e σ + A i (fun j => !e j) σ) :=
        sum_le_sum fun i _ => sum_le_sum fun e _ => sum_le_sum fun σ _ => e2 i e σ
    _ = 2 * ∑ i, ∑ e, ∑ σ, A i e σ := by
        simp only [sum_add_distrib, e3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by norm_num)

/-- A bound for the weight of all triples gives `Fd b ≤ 1` for all ordered magnitudes. -/
theorem Fd_le_one_of_weight {m bound : ℕ} (hord : OrdersComplete m)
    (hbound : 2 * bound = 2 ^ m * m.factorial)
    (h : ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n) → weight x (items m) ≤ bound) {b : Fin (m + 1) → ℝ}
    (hb : ∀ j, 0 < b j) (hmono : Monotone b) : Fd b ≤ 1 := by
  have h1 := Fd_mul_le hord b
  have h2 := h (diffs b) (diffs_nonneg hb hmono)
  have h3 : (2 : ℝ) * bound = 2 ^ m * m.factorial := by exact_mod_cast hbound
  have h4 : (0 : ℝ) < 2 ^ m * m.factorial := by
    have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    positivity
  refine le_of_mul_le_mul_right ?_ h4
  linarith

/-- A successful check gives `Fd b ≤ 1` for all ordered magnitudes. -/
theorem Fd_le_one_of_check {m bound : ℕ} (hord : OrdersComplete m)
    (hbound : 2 * bound = 2 ^ m * m.factorial) (T : Tree) (hT : T.cornersLt (m + 1) = true)
    (h : check bound T (items m) = true) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j)
    (hmono : Monotone b) : Fd b ≤ 1 :=
  Fd_le_one_of_weight hord hbound (weight_le_of_check T (items m) hT h length_items) hb hmono

end Shepp.Small
