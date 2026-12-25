import Shepp.TheoremE.Zeros

/-!
# The gaps, for heights on two very different levels

`J` is the set of places with `|u l| ≤ q`. There the heights are `h - D l`, where the `D l` are
separated by large factors; elsewhere they are much lower. Then all other points lie far below the
line through each pair of neighbouring records.
-/

open Finset

namespace Shepp.Lower

variable {m : ℕ}

/-- The hypotheses on the heights `c`, kept together. -/
structure TwoLevels (c u D : Fin (m + 1) → ℝ) (q h B : ℝ) : Prop where
  hm : 256 ≤ m
  hB : 8 ≤ B
  hc : ∀ l, |u l| ≤ q → c l = h - D l
  hD : ∀ l, |u l| ≤ q → 1 ≤ D l ∧ D l ≤ B
  hsep : ∀ i l, |u i| ≤ q → |u l| ≤ q → |u i| < |u l| → Real.exp (m + 2) * D i ≤ D l
  hlow : ∀ l, q < |u l| → -B ≤ c l ∧ c l ≤ B ∧ c l ≤ h - ((m : ℝ) + 2) ^ 2 * B

theorem TwoLevels.rev {c u D : Fin (m + 1) → ℝ} {q h B : ℝ} (H : TwoLevels c u D q h B) :
    TwoLevels (c ∘ Fin.rev) (u ∘ Fin.rev) (D ∘ Fin.rev) q h B where
  hm := H.hm
  hB := H.hB
  hc l := H.hc (Fin.rev l)
  hD l := H.hD (Fin.rev l)
  hsep i l := H.hsep (Fin.rev i) (Fin.rev l)
  hlow l := H.hlow (Fin.rev l)

theorem cast_rev (l : Fin (m + 1)) : ((Fin.rev l : ℕ) : ℝ) = m - ((l : ℕ) : ℝ) := by
  have h1 : (Fin.rev l : ℕ) + (l : ℕ) = m := by
    rw [Fin.val_rev]; have := l.isLt; omega
  have h2 : ((Fin.rev l : ℕ) : ℝ) + ((l : ℕ) : ℝ) = m := by exact_mod_cast h1
  linarith

theorem gap_of_rev {c : Fin (m + 1) → ℝ} {g : ℝ} {i j : Fin (m + 1)} (hij : i < j)
    (h : Gap (c ∘ Fin.rev) g (Fin.rev j, Fin.rev i)) : Gap c g (i, j) := by
  intro l hli hlj
  simp only at hli hlj ⊢
  have h1 := h (Fin.rev l) (fun e => hlj (Fin.rev_injective e)) (fun e => hli (Fin.rev_injective e))
  have hk : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≠ 0 := by have := cast_lt hij; linarith
  have h2 : ypt (c ∘ Fin.rev) (Fin.rev j, Fin.rev i) = -ypt c (i, j) := by
    simp only [ypt, Function.comp, Fin.rev_rev, cast_rev]
    have e : (m : ℝ) - ((i : ℕ) : ℝ) - (m - ((j : ℕ) : ℝ)) = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by ring
    rw [e]
    ring
  have h3 := line_snd c (p := (i, j)) hij
  rw [h2] at h1
  simp only [Function.comp, Fin.rev_rev, cast_rev] at h1 h3
  linarith

theorem le_exp_sq (hm : 256 ≤ m) : 16 * (m : ℝ) ^ 2 ≤ Real.exp (m + 2) := by
  have hm' : (256 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := Real.pow_div_factorial_le_exp (m : ℝ) (by linarith) 3
  have h2 : Real.exp (m : ℝ) ≤ Real.exp (m + 2) := Real.exp_le_exp.2 (by linarith)
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h1
  have h4 : 0 ≤ (m : ℝ) ^ 2 * (m - 96) := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- Two records to the right of the global minimum. -/
theorem TwoLevels.gap_inner {c u D : Fin (m + 1) → ℝ} {q h B : ℝ} (H : TwoLevels c u D q h B)
    {i j : Fin (m + 1)} (hij : i < j) (hi : |u i| ≤ q) (hj : |u j| ≤ q) (huij : |u i| < |u j|)
    (hjmin : ∀ l, i < l → l ≠ j → |u j| < |u l|) : Gap c (8 * m) (i, j) := by
  have hm : (256 : ℝ) ≤ m := by exact_mod_cast H.hm
  have hR := le_exp_sq H.hm
  set R := Real.exp ((m : ℝ) + 2)
  have hRm : 4096 * (m : ℝ) ≤ R := by nlinarith
  have hij' := cast_lt hij
  have hle : ∀ l : Fin (m + 1), ((l : ℕ) : ℝ) ≤ m := fun l => by
    exact_mod_cast Nat.lt_succ_iff.1 l.isLt
  have h0 : ∀ l : Fin (m + 1), (0 : ℝ) ≤ ((l : ℕ) : ℝ) := fun l => Nat.cast_nonneg _
  obtain ⟨hDi, -⟩ := H.hD i hi
  obtain ⟨hDj, hDjB⟩ := H.hD j hj
  have hDij := H.hsep i j hi hj huij
  have hline := line_snd c (p := (i, j)) hij
  simp only at hline
  rw [H.hc i hi, H.hc j hj] at hline
  intro l hli hlj
  simp only at hli hlj ⊢
  rw [H.hc i hi]
  set y := ypt c (i, j)
  set k := ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) with hk
  have hk1 : 1 ≤ k := by linarith
  have hkm : k ≤ m := by linarith [hle j, h0 i]
  have hyk : y * k = D j - D i := by linarith
  have hDD : D i ≤ D j := by nlinarith
  have hy0 : 0 ≤ y := by
    by_contra hc
    push Not at hc
    nlinarith
  have hyD : y ≤ D j := by nlinarith
  have hym : D j - D i ≤ y * m := by nlinarith
  have hB := H.hB
  rcases le_or_gt |u l| q with hl | hl
  · rw [H.hc l hl]
    rcases lt_or_gt_of_ne hli with hlt | hlt
    · have hlt' := cast_lt hlt
      have h1 := (H.hD l hl).1
      have h2 : y * 1 ≤ y * (((i : ℕ) : ℝ) - ((l : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hy0
      have h3 : (R - 1 - m) * 1 ≤ (R - 1 - m) * D i := mul_le_mul_of_nonneg_left hDi (by linarith)
      have h4 : 0 ≤ (y - D i - 8 * m) * m := by nlinarith
      have h5 : 0 ≤ y - D i - 8 * m := nonneg_of_mul_nonneg_left h4 (by linarith)
      linarith
    · have hlt' := cast_lt hlt
      have h1 := H.hsep j l hj hl (hjmin l hlt hlj)
      have h2 : y * (((l : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤ D j * m :=
        mul_le_mul hyD (by linarith [hle l, h0 i]) (by linarith) (by linarith)
      have h3 : (R - 1 - m) * 1 ≤ (R - 1 - m) * D j := mul_le_mul_of_nonneg_left hDj (by linarith)
      linarith
  · have h1 := (H.hlow l hl).2.2
    have h2 : y * (((l : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤ B * m := by
      calc _ ≤ y * m := mul_le_mul_of_nonneg_left (by linarith [hle l, h0 i]) hy0
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : (8 : ℝ) * m ≤ B * m := mul_le_mul_of_nonneg_right hB (by linarith)
    have h4 : 0 ≤ (m : ℝ) ^ 2 * B := by positivity
    have h5 : 0 ≤ (m : ℝ) * B := by positivity
    nlinarith

/-- The pair that consists of the place `0` and the first element of `J`. -/
theorem TwoLevels.gap_left {c u D : Fin (m + 1) → ℝ} {q h B : ℝ} (H : TwoLevels c u D q h B)
    {j : Fin (m + 1)} (hij : 0 < j) (hj : |u j| ≤ q) (hlt : ∀ l, l < j → q < |u l|) :
    Gap c (8 * m) (0, j) := by
  have hm : (256 : ℝ) ≤ m := by exact_mod_cast H.hm
  have hij' := cast_lt hij
  have hle : ∀ l : Fin (m + 1), ((l : ℕ) : ℝ) ≤ m := fun l => by
    exact_mod_cast Nat.lt_succ_iff.1 l.isLt
  have hz : (((0 : Fin (m + 1)) : ℕ) : ℝ) = 0 := by simp
  obtain ⟨hDj, hDjB⟩ := H.hD j hj
  obtain ⟨h01, h02, h03⟩ := H.hlow 0 (hlt 0 hij)
  have hline := line_snd c (p := (0, j)) hij
  simp only at hline
  rw [H.hc j hj] at hline
  rw [hz] at hline hij'
  intro l hl0 hlj
  simp only at hl0 hlj ⊢
  rw [hz]
  set y := ypt c (0, j)
  have hB := H.hB
  have hjm := hle j
  have hsj : (m : ℝ) * ((m + 4) * B) ≤ -y * ((j : ℕ) : ℝ) := by nlinarith
  have hs0 : 0 ≤ -y := by
    by_contra hc
    push Not at hc
    have : 0 ≤ (m : ℝ) * ((m + 4) * B) := by positivity
    nlinarith
  have hs : (m + 4) * B ≤ -y := by
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < m)
    calc _ ≤ -y * ((j : ℕ) : ℝ) := hsj
      _ ≤ -y * m := mul_le_mul_of_nonneg_left hjm hs0
      _ = _ := by ring
  have hmB : (m : ℝ) * 8 ≤ m * B := mul_le_mul_of_nonneg_left hB (by linarith)
  rcases lt_or_gt_of_ne hlj with hl | hl
  · have h1 := (H.hlow l (hlt l hl)).2.1
    have h2 := cast_lt (lt_of_le_of_ne (Fin.zero_le l) (Ne.symm hl0))
    rw [hz] at h2
    have h3 : -y * 1 ≤ -y * ((l : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hs0
    linarith
  · have h2 := cast_lt hl
    have h3 : -y * 1 ≤ -y * (((l : ℕ) : ℝ) - ((j : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    have h4 : c l ≤ h := by
      rcases le_or_gt |u l| q with h' | h'
      · rw [H.hc l h']; linarith [(H.hD l h').1]
      · have := (H.hlow l h').2.2
        have : 0 ≤ ((m : ℝ) + 2) ^ 2 * B := by positivity
        linarith
    linarith

/-- The places `0` and `m` together with the records. -/
noncomputable def verts (q : ℝ) (u : Fin (m + 1) → ℝ) : Finset (Fin (m + 1)) :=
  insert 0 (insert (Fin.last m) (suf q u ∪ pre q u))

theorem mem_verts {q : ℝ} {u : Fin (m + 1) → ℝ} {l : Fin (m + 1)} :
    l ∈ verts q u ↔ l = 0 ∨ l = Fin.last m ∨ (|u l| ≤ q ∧ ∀ i, l < i → |u l| < |u i|) ∨
      (|u l| ≤ q ∧ ∀ i, i < l → |u l| < |u i|) := by
  simp only [verts, suf, pre, mem_insert, mem_union, mem_filter, mem_univ, true_and]

theorem mem_verts_rev {q : ℝ} {u : Fin (m + 1) → ℝ} {l : Fin (m + 1)} (h : l ∈ verts q u) :
    Fin.rev l ∈ verts q (u ∘ Fin.rev) := by
  rw [mem_verts] at h ⊢
  simp only [Function.comp, Fin.rev_rev]
  rcases h with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; left; simp
  · left; simp
  · right; right; right
    exact ⟨h1, fun i hi => h2 _ (Fin.lt_rev_iff.1 hi)⟩
  · right; right; left
    exact ⟨h1, fun i hi => h2 _ (Fin.rev_lt_iff.1 hi)⟩

theorem mem_nbrs_rev {q : ℝ} {u : Fin (m + 1) → ℝ} {i j : Fin (m + 1)}
    (h : (i, j) ∈ nbrs (verts q u)) :
    (Fin.rev j, Fin.rev i) ∈ nbrs (verts q (u ∘ Fin.rev)) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_nbrs h
  simp only at h1 h2 h3 h4
  simp only [nbrs, mem_filter, mem_product]
  refine ⟨⟨mem_verts_rev h2, mem_verts_rev h1⟩, Fin.rev_lt_rev.2 h3, ?_⟩
  rintro k hk ⟨h5, h6⟩
  have h7 := mem_verts_rev hk
  have e : (u ∘ Fin.rev) ∘ Fin.rev = u := by funext l; simp
  rw [e] at h7
  exact h4 _ h7 ⟨Fin.lt_rev_iff.1 h6, Fin.rev_lt_iff.1 h5⟩

/-- The pairs that need no reflection. `t` is the place of the minimum. -/
theorem TwoLevels.gap_half {c u D : Fin (m + 1) → ℝ} {q h B : ℝ} (H : TwoLevels c u D q h B)
    (hinj : ∀ i l, i ≠ l → |u i| ≠ |u l|) {t : Fin (m + 1)} (htq : |u t| ≤ q)
    (ht : ∀ l, |u t| ≤ |u l|) {i j : Fin (m + 1)} (hp : (i, j) ∈ nbrs (verts q u))
    (hcase : q < |u i| ∨ (|u i| ≤ q ∧ |u j| ≤ q ∧ t ≤ i)) : Gap c (8 * m) (i, j) := by
  obtain ⟨hiV, hjV, hij, hno⟩ := mem_nbrs hp
  simp only at hiV hjV hij hno
  have hts : ∀ l, l ≠ t → |u t| < |u l| := fun l hl => lt_of_le_of_ne (ht l) (hinj t l hl.symm)
  have htV : t ∈ verts q u := mem_verts.2 (Or.inr (Or.inr (Or.inl ⟨htq, fun l hl => hts l hl.ne'⟩)))
  have hilast : i ≠ Fin.last m := fun e => absurd (e ▸ hij) (not_lt.2 (Fin.le_last j))
  have hj0 : j ≠ 0 := fun e => absurd (e ▸ hij) (not_lt.2 (Fin.zero_le i))
  rcases hcase with hi | ⟨hi, hj, hti⟩
  · have hi0 : i = 0 := by
      rcases mem_verts.1 hiV with h1 | h1 | h1 | h1
      · exact h1
      · exact absurd h1 hilast
      · exact absurd h1.1 (not_le.2 hi)
      · exact absurd h1.1 (not_le.2 hi)
    subst hi0
    have hbelow : ∀ l, l < j → q < |u l| := by
      intro l hl
      by_contra hc
      push Not at hc
      obtain ⟨r, hr, hrmin⟩ := (univ.filter fun l => |u l| ≤ q).exists_min_image id
        ⟨l, by simp [hc]⟩
      simp only [mem_filter, mem_univ, true_and, id] at hr hrmin
      have hrV : r ∈ verts q u := mem_verts.2 (Or.inr (Or.inr (Or.inr ⟨hr, fun k hk => by
        refine lt_of_le_of_lt hr ?_
        by_contra hc'
        exact absurd (hrmin k (not_lt.1 hc')) (not_le.2 hk)⟩)))
      refine hno r hrV ⟨lt_of_le_of_ne (Fin.zero_le r) ?_, (hrmin l hc).trans_lt hl⟩
      rintro rfl
      exact absurd hr (not_le.2 hi)
    have hj : |u j| ≤ q := by
      rcases mem_verts.1 hjV with h1 | h1 | h1 | h1
      · exact absurd h1 hj0
      · have h2 : ¬ t < j := fun h => absurd htq (not_le.2 (hbelow t h))
        have h3 : t = j := le_antisymm (h1 ▸ Fin.le_last t) (not_lt.1 h2)
        exact h3 ▸ htq
      · exact h1.1
      · exact h1.1
    exact H.gap_left hij hj hbelow
  · -- records to the right of `t` come from `suf`
    have hsuf : ∀ l, l ∈ verts q u → t ≤ l → l ≠ Fin.last m → ∀ r, l < r → |u l| < |u r| := by
      intro l hl htl hlast r hr
      rcases eq_or_lt_of_le htl with h1 | h1
      · subst h1; exact hts r hr.ne'
      rcases mem_verts.1 hl with h2 | h2 | h2 | h2
      · exact absurd (h2 ▸ h1) (not_lt.2 (Fin.zero_le t))
      · exact absurd h2 hlast
      · exact h2.2 r hr
      · exact absurd (h2.2 t h1) (not_lt.2 (ht l))
    refine H.gap_inner hij hi hj (hsuf i hiV hti hilast j hij) ?_
    obtain ⟨r, hr, hrmin⟩ := (univ.filter fun l => i < l).exists_min_image (fun l => |u l|)
      ⟨j, by simp [hij]⟩
    simp only [mem_filter, mem_univ, true_and] at hr hrmin
    have hrs : ∀ l, i < l → l ≠ r → |u r| < |u l| := fun l hl hne =>
      lt_of_le_of_ne (hrmin l hl) (hinj r l hne.symm)
    have hrV : r ∈ verts q u := mem_verts.2 (Or.inr (Or.inr (Or.inl
      ⟨(hrmin j hij).trans hj, fun l hl => hrs l (hr.trans hl) hl.ne'⟩)))
    have hjr : j = r := by
      by_contra hne
      have h1 : j < r := lt_of_le_of_ne (not_lt.1 fun h => hno r hrV ⟨hr, h⟩) hne
      have h2 := hsuf j hjV (hti.trans hij.le)
        (fun e => absurd (e ▸ h1) (not_lt.2 (Fin.le_last r))) r h1
      exact absurd h2 (not_lt.2 (hrmin j hij))
    subst hjr
    exact hrs

/-- **G4.** -/
theorem gap_two_levels {c u : Fin (m + 1) → ℝ} {q h B : ℝ} {D : Fin (m + 1) → ℝ} (hm : 256 ≤ m)
    (hB : 8 ≤ B) (hJ : ∃ l, |u l| ≤ q)
    (hc : ∀ l, |u l| ≤ q → c l = h - D l) (hD : ∀ l, |u l| ≤ q → 1 ≤ D l ∧ D l ≤ B)
    (hsep : ∀ i l, |u i| ≤ q → |u l| ≤ q → |u i| < |u l| → Real.exp (m + 2) * D i ≤ D l)
    (hinj : ∀ i l, i ≠ l → |u i| ≠ |u l|)
    (hlow : ∀ l, q < |u l| → -B ≤ c l ∧ c l ≤ B ∧ c l ≤ h - ((m : ℝ) + 2) ^ 2 * B) :
    ∀ p ∈ nbrs (insert 0 (insert (Fin.last m) (suf q u ∪ pre q u))), Gap c (8 * m) p := by
  rintro ⟨i, j⟩ hp
  have H : TwoLevels c u D q h B := ⟨hm, hB, hc, hD, hsep, hlow⟩
  have hp' : (i, j) ∈ nbrs (verts q u) := hp
  obtain ⟨-, -, hij, hno⟩ := mem_nbrs hp'
  simp only at hij hno
  obtain ⟨t, -, ht⟩ := univ.exists_min_image (fun l => |u l|) ⟨0, mem_univ _⟩
  replace ht : ∀ l, |u t| ≤ |u l| := fun l => ht l (mem_univ l)
  obtain ⟨l₀, hl₀⟩ := hJ
  have htq : |u t| ≤ q := (ht l₀).trans hl₀
  have htV : t ∈ verts q u := mem_verts.2 (Or.inr (Or.inr (Or.inl
    ⟨htq, fun l hl => lt_of_le_of_ne (ht l) (hinj t l hl.ne)⟩)))
  by_cases hcase : q < |u i| ∨ (|u i| ≤ q ∧ |u j| ≤ q ∧ t ≤ i)
  · exact H.gap_half hinj htq ht hp' hcase
  refine gap_of_rev hij (H.rev.gap_half (t := Fin.rev t) ?_ ?_ ?_ (mem_nbrs_rev hp') ?_)
  · intro k l hkl
    exact hinj _ _ (Fin.rev_injective.ne hkl)
  · simpa using htq
  · intro l
    simpa using ht (Fin.rev l)
  · simp only [Function.comp, Fin.rev_rev]
    push Not at hcase
    obtain ⟨hi, h2⟩ := hcase
    rcases le_or_gt |u j| q with hj | hj
    · right
      refine ⟨hj, hi, Fin.rev_le_rev.2 ?_⟩
      by_contra hc'
      exact hno t htV ⟨h2 hi hj, not_le.1 hc'⟩
    · left; exact hj

end Shepp.Lower
