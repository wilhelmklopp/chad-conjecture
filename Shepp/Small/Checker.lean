import Shepp.Ceiling.Comparison

/-!
# A checker for finitely many linear inequalities on a cone

A linear form in nonnegative variables `x 0, x 1, …` is the list of its coefficients. An `Item` is a
list of forms with a weight; it is *alive* at `x` if all its forms are positive there. `check` proves
that the total weight of the alive items is at most `bound` for all `x ≥ 0`: a tree cuts the cone of
all `x ≥ 0` into smaller cones by replacing one corner by a point on an edge, items with a form whose
coefficients are all `≤ 0` are dropped, and at each leaf the rest is counted.
-/

open Finset

namespace Shepp.Small

/-- Value of the form with the given coefficients. -/
def ev : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: l, x => c * x 0 + ev l fun n => x (n + 1)

/-- A weighted list of forms. -/
abbrev Item := ℕ × List (List ℤ)

/-- How the cone is cut: `node i j p q` puts the new corner `p * corner i + q * corner j`. -/
inductive Tree
  | leaf : Tree
  | node (i j p q : ℕ) (l r : Tree) : Tree

/-- Replace the `t`-th entry by `a`. -/
def put (a : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, _ :: l => a :: l
  | t + 1, c :: l => c :: put a t l

/-- Some coefficient is positive. -/
def hasPos : List ℤ → Bool
  | [] => false
  | c :: l => decide (0 < c) || hasPos l

/-- All forms have a positive coefficient. -/
def mayLive : List (List ℤ) → Bool
  | [] => true
  | f :: l => hasPos f && mayLive l

/-- New coefficients of all items, those that cannot be alive dropped. -/
def cut (i j p q t : ℕ) : List Item → List Item
  | [] => []
  | (w, fs) :: L =>
    let gs := fs.map fun f => put (p * f.getD i 0 + q * f.getD j 0) t f
    if mayLive gs then (w, gs) :: cut i j p q t L else cut i j p q t L

def total : List Item → ℕ
  | [] => 0
  | (w, _) :: L => w + total L

def check (bound : ℕ) : Tree → List Item → Bool
  | .leaf, L => decide (total L ≤ bound)
  | .node i j p q l r, L =>
    decide (i ≠ j) && decide (0 < p) && decide (0 < q)
      && check bound l (cut i j p q i L) && check bound r (cut i j p q j L)

open Classical in
/-- Weight of the items that are alive at `x`. -/
noncomputable def weight (x : ℕ → ℝ) : List Item → ℝ
  | [] => 0
  | (w, fs) :: L => (if ∀ f ∈ fs, 0 < ev f x then (w : ℝ) else 0) + weight x L

theorem ev_nonpos {f : List ℤ} (h : hasPos f = false) : ∀ {x : ℕ → ℝ}, (∀ n, 0 ≤ x n) → ev f x ≤ 0 := by
  induction f with
  | nil => intro x _; exact le_rfl
  | cons c l ih =>
    intro x hx
    simp only [hasPos, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
    have h1 : (c : ℝ) * x 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.1) (hx 0)
    have h2 := ih h.2 (x := fun n => x (n + 1)) fun n => hx _
    simp only [ev]
    linarith

theorem mayLive_of_alive {fs : List (List ℤ)} {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (h : ∀ f ∈ fs, 0 < ev f x) : mayLive fs = true := by
  induction fs with
  | nil => rfl
  | cons f l ih =>
    simp only [mayLive, Bool.and_eq_true]
    refine ⟨?_, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩
    by_contra hf
    have := ev_nonpos (Bool.eq_false_iff.2 hf) hx
    exact absurd (h f List.mem_cons_self) (not_lt.2 this)

/-- The value after changing one coefficient. -/
theorem ev_put (a : ℤ) (f : List ℤ) : ∀ (t : ℕ) (x : ℕ → ℝ), t < f.length →
    ev (put a t f) x = ev f x + (a - f.getD t 0) * x t := by
  induction f with
  | nil => intro t x h; simp at h
  | cons c l ih =>
    intro t x h
    cases t with
    | zero => simp [put, ev]; ring
    | succ t =>
      simp only [put, ev, List.length_cons, Nat.add_lt_add_iff_right] at h ⊢
      rw [ih t _ h]
      simp; ring

/-- The value after changing one variable. -/
theorem ev_update (f : List ℤ) : ∀ (t : ℕ) (x : ℕ → ℝ) (y : ℝ),
    ev f (Function.update x t y) = ev f x + f.getD t 0 * (y - x t) := by
  induction f with
  | nil => intro t x y; simp [ev]
  | cons c l ih =>
    intro t x y
    cases t with
    | zero =>
      have : (fun n => Function.update x 0 y (n + 1)) = fun n => x (n + 1) := by
        funext n; simp
      simp only [ev, this, Function.update_self]
      simp; ring
    | succ t =>
      have : (fun n => Function.update x (t + 1) y (n + 1))
          = Function.update (fun n => x (n + 1)) t y := by
        funext n
        by_cases h : n = t
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]
      simp only [ev, this, ih]
      rw [Function.update_of_ne (by omega)]
      simp; ring

/-- Moving weight from the corners `i`, `j` to the new corner, which replaces corner `t = j`. -/
theorem ev_split {f : List ℤ} {i j : ℕ} (hij : i ≠ j) (hj : j < f.length) {p q : ℕ} (hq : 0 < q)
    (x : ℕ → ℝ) :
    ev (put (p * f.getD i 0 + q * f.getD j 0) j f)
      (Function.update (Function.update x i (x i - p * (x j / q))) j (x j / q)) = ev f x := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [ev_put _ _ _ _ hj, ev_update, ev_update, Function.update_self,
    Function.update_of_ne hij.symm]
  push_cast
  field_simp
  ring

theorem weight_cut {i j p q t : ℕ} {x y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n) (L : List Item)
    (h : ∀ it ∈ L, ∀ f ∈ it.2,
      ev (put (p * f.getD i 0 + q * f.getD j 0) t f) y = ev f x) :
    weight x L ≤ weight y (cut i j p q t L) := by
  classical
  induction L with
  | nil => exact le_rfl
  | cons it L ih =>
    obtain ⟨w, fs⟩ := it
    have ih' := ih fun it hit => h it (List.mem_cons_of_mem _ hit)
    have h0 := h (w, fs) List.mem_cons_self
    have hiff : (∀ f ∈ fs, 0 < ev f x)
        ↔ ∀ g ∈ fs.map (fun f => put (p * f.getD i 0 + q * f.getD j 0) t f), 0 < ev g y := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun f hf => by rw [h0 f hf]
    simp only [cut, weight]
    split_ifs with h1 h2 h2
    · simp only [weight]
      rw [ite_eq_left (hiff.1 h1)]
      linarith
    · exact absurd (mayLive_of_alive hy (hiff.1 h1)) h2
    · simp only [weight]
      rw [ite_eq_right fun h3 => h1 (hiff.2 h3)]
      linarith
    · linarith

theorem weight_le_total (x : ℕ → ℝ) (L : List Item) : weight x L ≤ total L := by
  classical
  induction L with
  | nil => simp [weight, total]
  | cons it L ih =>
    obtain ⟨w, fs⟩ := it
    simp only [weight, total]
    push_cast
    have : (if ∀ f ∈ fs, 0 < ev f x then (w : ℝ) else 0) ≤ w := by
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg w
    linarith

theorem length_put (a : ℤ) (t : ℕ) (f : List ℤ) : (put a t f).length = f.length := by
  induction f generalizing t with
  | nil => cases t <;> rfl
  | cons c l ih => cases t <;> simp [put, ih]

theorem length_cut {k i j p q t : ℕ} {L : List Item} (h : ∀ it ∈ L, ∀ f ∈ it.2, f.length = k) :
    ∀ it ∈ cut i j p q t L, ∀ f ∈ it.2, f.length = k := by
  induction L with
  | nil => intro it hit; simp [cut] at hit
  | cons it L ih =>
    obtain ⟨w, fs⟩ := it
    have ih' := ih fun it hit => h it (List.mem_cons_of_mem _ hit)
    intro it hit
    simp only [cut] at hit
    split_ifs at hit with h1
    · rcases List.mem_cons.1 hit with rfl | hit
      · intro f hf
        simp only [List.mem_map] at hf
        obtain ⟨g, hg, rfl⟩ := hf
        rw [length_put]
        exact h (w, fs) List.mem_cons_self g hg
      · exact ih' it hit
    · exact ih' it hit

/-- All corner numbers in the tree are below `k`. -/
def Tree.cornersLt (k : ℕ) : Tree → Bool
  | .leaf => true
  | .node i j _ _ l r => decide (i < k) && decide (j < k) && l.cornersLt k && r.cornersLt k

/-- **Soundness of the checker.** -/
theorem weight_le_of_check {k bound : ℕ} (T : Tree) : ∀ (L : List Item), T.cornersLt k = true →
    check bound T L = true → (∀ it ∈ L, ∀ f ∈ it.2, f.length = k) →
    ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n) → weight x L ≤ bound := by
  induction T with
  | leaf =>
    intro L _ h _ x _
    simp only [check, decide_eq_true_eq] at h
    exact (weight_le_total x L).trans (by exact_mod_cast h)
  | node i j p q l r ihl ihr =>
    intro L hb h hlen x hx
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Tree.cornersLt, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨hij, hp⟩, hq⟩, hl⟩, hr⟩ := h
    obtain ⟨⟨⟨hik, hjk⟩, hbl⟩, hbr⟩ := hb
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rcases le_total (p * x j) (q * x i) with hc | hc
    · -- the new corner replaces corner `j`
      have hy : ∀ n, 0 ≤ Function.update (Function.update x i (x i - p * (x j / q))) j
          (x j / q) n := by
        intro n
        by_cases h1 : n = j
        · subst h1; rw [Function.update_self]; exact div_nonneg (hx _) hq'.le
        · rw [Function.update_of_ne h1]
          by_cases h2 : n = i
          · subst h2
            rw [Function.update_self, sub_nonneg, mul_div_assoc', div_le_iff₀ hq']
            linarith
          · rw [Function.update_of_ne h2]; exact hx n
      refine (weight_cut (p := p) (q := q) (i := i) (j := j) (t := j) hy L fun it hit f hf => ?_).trans
        (ihr _ hbr hr (length_cut hlen) _ hy)
      exact ev_split hij (by rw [hlen it hit f hf]; exact hjk) hq x
    · -- the new corner replaces corner `i`
      have hy : ∀ n, 0 ≤ Function.update (Function.update x j (x j - q * (x i / p))) i
          (x i / p) n := by
        intro n
        by_cases h1 : n = i
        · subst h1; rw [Function.update_self]; exact div_nonneg (hx _) hp'.le
        · rw [Function.update_of_ne h1]
          by_cases h2 : n = j
          · subst h2
            rw [Function.update_self, sub_nonneg, mul_div_assoc', div_le_iff₀ hp']
            linarith
          · rw [Function.update_of_ne h2]; exact hx n
      refine (weight_cut (p := p) (q := q) (i := i) (j := j) (t := i) hy L fun it hit f hf => ?_).trans
        (ihl _ hbl hl (length_cut hlen) _ hy)
      rw [add_comm]
      exact ev_split (Ne.symm hij) (by rw [hlen it hit f hf]; exact hik) hp x

end Shepp.Small
