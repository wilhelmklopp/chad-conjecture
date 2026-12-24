import Shepp.Exponents.Regimes

/-!
# Rows of cells

`Good kind s0 s1 a0 a1`: the main inequality holds for all magnitudes of this kind whose coordinates lie in
the rectangle. The rectangles are checked by the kernel (`good_of_check`) and joined here.
-/

namespace Shepp.Eval

/-- The main inequality for all magnitudes of a kind with coordinates in a rectangle. -/
def Good (kind s0 s1 a0 a1 : ℕ) : Prop :=
  ∀ (m : ℕ) (b : Fin (m + 3) → ℝ), Generic b → Antitone b → ∀ p q : ℝ, Fits kind b p q →
    re s0 ≤ p → p ≤ re s1 → re a0 ≤ q → q ≤ re a1 → MainIneq b

/-- The check of a cell of any kind. -/
def cellOf (kind s0 s1 a0 : ℕ) (z : Cell) : Bool :=
  match kind with
  | 5 => cellB true s0 s1 a0 z
  | 6 => cellB false s0 s1 a0 z
  | k => cellK k s0 s1 a0 z

/-- The check of a row of cells from `a0` to `a1`. -/
def checkRow (kind s0 s1 a0 a1 : ℕ) (l : List Cell) : Bool :=
  Nat.ble 1 kind && (Nat.ble kind 6 && (!l.isEmpty && (Nat.beq (rowEnd a0 l) a1 && rowOK (cellOf kind s0 s1) a0 l)))

theorem cellOf_sound {kind s0 s1 a0 : ℕ} {z : Cell} (h1 : 1 ≤ kind) (h6 : kind ≤ 6)
    (h : cellOf kind s0 s1 a0 z = true) : Good kind s0 s1 a0 z.a1 := by
  intro m b hb hanti p q hf hs hs' ha ha'
  interval_cases kind
  · exact cellK_sound (kind := 1) (by norm_num) h hb hanti hf hs hs' ha ha'
  · exact cellK_sound (kind := 2) (by norm_num) h hb hanti hf hs hs' ha ha'
  · exact cellK_sound (kind := 3) (by norm_num) h hb hanti hf hs hs' ha ha'
  · exact cellK_sound (kind := 4) (by norm_num) h hb hanti hf hs hs' ha ha'
  · exact cell5_sound h hb hanti hf hs hs' ha ha'
  · exact cell6_sound h hb hanti hf hs hs' ha ha'

theorem Good.joinA {kind s0 s1 a0 a1 a2 : ℕ} (h : Good kind s0 s1 a0 a1) (h' : Good kind s0 s1 a1 a2) :
    Good kind s0 s1 a0 a2 := fun m b hb hanti p q hf hs hs' ha ha' =>
  (le_total q (re a1)).elim (fun g => h m b hb hanti p q hf hs hs' ha g)
    fun g => h' m b hb hanti p q hf hs hs' g ha'

theorem good_of_check {kind s0 s1 a0 a1 : ℕ} {l : List Cell} (h : checkRow kind s0 s1 a0 a1 l = true) :
    Good kind s0 s1 a0 a1 := by
  rw [checkRow, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h1, h6, hl, he, hr⟩ := h
  obtain rfl : rowEnd a0 l = a1 := Nat.eq_of_beq_eq_true he
  clear he
  induction l generalizing a0 with
  | nil => exact absurd hl (by simp)
  | cons z l ih =>
    rw [rowOK, Bool.and_eq_true] at hr
    have g := cellOf_sound h1 h6 hr.1
    cases l with
    | nil => exact g
    | cons z' l => exact g.joinA (ih (by simp) hr.2)

/-- The main inequality for all magnitudes of a kind with first coordinate between `s0` and `s1` and a
condition `C` on both coordinates. -/
def Cov (kind : ℕ) (C : ℝ → ℝ → Prop) (s0 s1 : ℕ) : Prop :=
  ∀ (m : ℕ) (b : Fin (m + 3) → ℝ), Generic b → Antitone b → ∀ p q : ℝ, Fits kind b p q → C p q →
    re s0 ≤ p → p ≤ re s1 → MainIneq b

theorem Cov.join {kind s0 s1 s2 : ℕ} {C : ℝ → ℝ → Prop} (h : Cov kind C s0 s1) (h' : Cov kind C s1 s2) :
    Cov kind C s0 s2 := fun m b hb hanti p q hf hC hs hs' =>
  (le_total p (re s1)).elim (fun g => h m b hb hanti p q hf hC hs g)
    fun g => h' m b hb hanti p q hf hC g hs'

/-- `1 ≤ q ≤ 3` -/
def CA (_ q : ℝ) : Prop := 1 ≤ q ∧ q ≤ 3
/-- `1 ≤ q ≤ 5/4 p` -/
def CB (p q : ℝ) : Prop := 1 ≤ q ∧ q ≤ 5 / 4 * p
/-- `p ≤ q`, and `q` between two bounds -/
def CC (A E : ℕ) (p q : ℝ) : Prop := p ≤ q ∧ re A ≤ q ∧ q ≤ re E

theorem Good.covA {kind s0 s1 a0 a1 : ℕ} (h : Good kind s0 s1 a0 a1) (h0 : a0 = 1048576) (h1 : a1 = 3145728) :
    Cov kind CA s0 s1 := fun m b hb hanti p q hf hC hs hs' => by
  subst h0 h1
  exact h m b hb hanti p q hf hs hs' (by rw [show re 1048576 = 1 from re_SC]; exact hC.1)
    (by rw [show re 3145728 = 3 by norm_num [re]]; exact hC.2)

theorem Good.covB {kind s0 s1 a0 a1 : ℕ} (h : Good kind s0 s1 a0 a1) (h0 : a0 = 1048576) (h1 : 5 * s1 ≤ 4 * a1) :
    Cov kind CB s0 s1 := fun m b hb hanti p q hf hC hs hs' => by
  subst h0
  refine h m b hb hanti p q hf hs hs' (by rw [show re 1048576 = 1 from re_SC]; exact hC.1) ?_
  have h2 : (5 * s1 : ℝ) ≤ 4 * a1 := by exact_mod_cast h1
  have h3 : 5 * re s1 ≤ 4 * re a1 := by unfold re; linarith
  linarith [hC.2]

theorem Good.covC {kind s0 s1 a0 a1 A : ℕ} (h : Good kind s0 s1 a0 a1) (h0 : a0 ≤ s0 ∨ a0 ≤ A) :
    Cov kind (CC A a1) s0 s1 := fun m b hb hanti p q hf hC hs hs' => by
  refine h m b hb hanti p q hf hs hs' ?_ hC.2.2
  rcases h0 with h0 | h0
  · exact ((re_le h0).trans hs).trans hC.1
  · exact (re_le h0).trans hC.2.1

end Shepp.Eval
