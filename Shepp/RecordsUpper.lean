import Shepp.Records

/-! # Upper bound for the expected number of sign changes along the records -/

open MeasureTheory Finset

namespace Shepp

variable {n : ℕ}

/-- A nonempty set has at most `#S - 1` pairs of neighbours. -/
lemma card_nbrs_add_one_le {S : Finset (Fin (n + 1))} (hS : S.Nonempty) : #(nbrs S) + 1 ≤ #S := by
  have h : #(nbrs S) ≤ #(S.erase (S.min' hS)) := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      simp only [nbrs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      refine mem_erase.2 ⟨?_, hp.1.2⟩
      exact ((S.min'_le _ hp.1.1).trans_lt hp.2.1).ne'
    · intro p hp p' hp' h
      simp only [nbrs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp hp'
      refine Prod.ext ?_ h
      rcases lt_trichotomy p.1 p'.1 with h1 | h1 | h1
      · exact absurd ⟨h1, h ▸ hp'.2.1⟩ (hp.2.2 _ hp'.1.1)
      · exact h1
      · exact absurd ⟨h1, h ▸ hp.2.1⟩ (hp'.2.2 _ hp.1.1)
  rw [card_erase_of_mem (S.min'_mem hS)] at h
  have := hS.card_pos
  omega

section

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {q ε : ℝ} (G : Set (Fin (n + 1) → ℝ))

/-- A place is the lowest of its window with probability at most one over the window's size. -/
lemma card_mul_measureReal_recSet_le (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (W : Finset (Fin (n + 1))) {j : Fin (n + 1)} (hj : j ∈ W) :
    (#W : ℝ) * (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W j) ≤ 1 := by
  have hsum : (#W : ℝ) * (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W j)
      = ∑ i ∈ W, (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W i) := by
    rw [sum_congr rfl fun i hi => measureReal_recSet_swap ν G hG hperm W hi hj, sum_const,
      nsmul_eq_mul]
  have hdisj : Set.PairwiseDisjoint (↑W) fun i => G ∩ recSet q W i := by
    intro i hi i' hi' hne
    refine Set.disjoint_left.2 ?_
    rintro u ⟨_, h1⟩ ⟨_, h2⟩
    exact lt_asymm (h1.2 i' hi' hne.symm) (h2.2 i hi hne)
  rw [hsum, ← measureReal_biUnion_finset (μ := Measure.pi fun _ : Fin (n + 1) => ν) hdisj
    (fun i _ => hG.inter (measurableSet_recSet q W i))]
  exact measureReal_le_one

variable [ν.IsNegInvariant] (φ : ℝ → ℝ)

/-- One side (suffix or prefix records) of the upper bound. -/
lemma side_bound_le (hφ : Measurable φ) (hodd : ∀ x, φ (-x) = -φ x) (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (hflip : ∀ j, ∀ u ∈ G, Function.update u j (-u j) ∈ G)
    (hne : ∀ u ∈ G, ∀ l, φ (u l) ≠ 0)
    (hε : (Measure.pi fun _ : Fin (n + 1) => ν).real Gᶜ ≤ ε)
    (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1))) (W : Fin (n + 1) → Finset (Fin (n + 1)))
    (hW : ∀ j, j ∈ W j) (hS : ∀ j u, j ∈ S u ↔ u ∈ recSet q (W j) j)
    (hSne : ∀ u ∈ G, (S u).Nonempty)
    (e : Equiv.Perm (Fin (n + 1))) (hcard : ∀ j, #(W j) = (e j : ℕ) + 1) :
    ∫ u in G, (signChanges (S u) (φ ∘ u) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν)
        + ∫ u in G, (signChanges (S u) (alt (φ ∘ u)) : ℝ)
          ∂(Measure.pi fun _ : Fin (n + 1) => ν)
      ≤ ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1 + ε := by
  have hSset : ∀ j, {v | j ∈ S v} = recSet q (W j) j := fun j => Set.ext fun u => hS j u
  have hSm : ∀ j, MeasurableSet {u | j ∈ S u} := fun j => by
    rw [hSset]; exact measurableSet_recSet q _ j
  have hSf : ∀ j u, S (Function.update u j (-u j)) = S u := by
    intro j u
    ext i
    rw [hS, hS, flip_mem_recSet]
  have hA := two_mul_integral_signChanges ν G φ hφ hodd hG hflip hne S hSm hSf
    (fun _ => 1) (fun _ => one_ne_zero) (fun u => φ ∘ u) (fun u l => by simp)
  have hB := two_mul_integral_signChanges ν G φ hφ hodd hG hflip hne S hSm hSf
    (fun l => (-1) ^ (l : ℕ)) (fun l => pow_ne_zero _ (by norm_num))
    (fun u => alt (φ ∘ u)) (fun u l => by simp [alt])
  have hSint := integrable_card ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G) S hSm
  have hNint := integrable_card ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G)
    (fun u => nbrs (S u)) (measurableSet_mem_nbrs S hSm)
  have hmono : ∫ u in G, ((#(nbrs (S u)) : ℝ) + 1) ∂(Measure.pi fun _ : Fin (n + 1) => ν)
      ≤ ∫ u in G, (#(S u) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
    setIntegral_mono_on (hNint.add (integrable_const 1)) hSint hG
      (fun u hu => by exact_mod_cast card_nbrs_add_one_le (hSne u hu))
  rw [integral_add hNint (integrable_const 1), setIntegral_const, smul_eq_mul, mul_one] at hmono
  have hcount : ∫ u in G, (#(S u) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν)
      ≤ ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) := by
    rw [setIntegral_card _ S hSm, ← Fin.sum_univ_eq_sum_range (fun s => 1 / ((s : ℝ) + 1)),
      ← Equiv.sum_comp e (fun j => 1 / (((j : ℕ) : ℝ) + 1))]
    refine sum_le_sum fun j _ => ?_
    have h := card_mul_measureReal_recSet_le ν (q := q) G hG hperm (W j) (hW j)
    rw [hcard] at h
    push_cast at h
    rw [hSset, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hG1 : 1 - ε ≤ (Measure.pi fun _ : Fin (n + 1) => ν).real G := by
    have := probReal_add_probReal_compl (μ := Measure.pi fun _ : Fin (n + 1) => ν) hG
    linarith
  linarith

end

/-- The counterpart of `le_integral_signChanges` when every place is allowed to be a record
(`|u l| ≤ q` on `G`). -/
theorem integral_signChanges_le (ν : Measure ℝ) [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hodd : ∀ x, φ (-x) = -φ x) {q ε : ℝ}
    (G : Set (Fin (n + 1) → ℝ)) (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (hflip : ∀ j, ∀ u ∈ G, Function.update u j (-u j) ∈ G)
    (hne : ∀ u ∈ G, ∀ l, φ (u l) ≠ 0) (hGq : ∀ u ∈ G, ∀ l, |u l| ≤ q)
    (hε : (Measure.pi fun _ : Fin (n + 1) => ν).real Gᶜ ≤ ε) :
    Integrable (fun u => ((signChanges (suf q u) (φ ∘ u) + signChanges (suf q u) (alt (φ ∘ u))
          + signChanges (pre q u) (φ ∘ u) + signChanges (pre q u) (alt (φ ∘ u)) : ℕ) : ℝ))
        ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G) ∧
    ∫ u in G, ((signChanges (suf q u) (φ ∘ u) + signChanges (suf q u) (alt (φ ∘ u))
          + signChanges (pre q u) (φ ∘ u) + signChanges (pre q u) (alt (φ ∘ u)) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin (n + 1) => ν)
      ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1 + ε) := by
  have hsufS : ∀ (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ),
      j ∈ suf q u ↔ u ∈ recSet q (Ici j) j := by
    intro j u
    simp only [suf, recSet, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_Ici]
    exact and_congr_right fun _ => ⟨fun h l hl hne => h l (lt_of_le_of_ne hl (Ne.symm hne)),
      fun h l hl => h l hl.le hl.ne'⟩
  have hpreS : ∀ (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ),
      j ∈ pre q u ↔ u ∈ recSet q (Iic j) j := by
    intro j u
    simp only [pre, recSet, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_Iic]
    exact and_congr_right fun _ => ⟨fun h l hl hne => h l (lt_of_le_of_ne hl hne),
      fun h l hl => h l hl.le hl.ne⟩
  have h1 := side_bound_le ν G φ hφ hodd hG hperm hflip hne hε (suf q)
    (fun j => Ici j) (fun j => by simp) hsufS
    (fun u hu => ⟨Fin.last n, by
      simp only [suf, mem_filter, mem_univ, true_and]
      exact ⟨hGq u hu _, fun l hl => absurd hl (Fin.le_last l).not_gt⟩⟩)
    Fin.revPerm (fun j => by rw [Fin.card_Ici, Fin.revPerm_apply, Fin.val_rev]; omega)
  have h2 := side_bound_le ν G φ hφ hodd hG hperm hflip hne hε (pre q)
    (fun j => Iic j) (fun j => by simp) hpreS
    (fun u hu => ⟨0, by
      simp only [pre, mem_filter, mem_univ, true_and]
      exact ⟨hGq u hu _, fun l hl => absurd hl (Fin.zero_le l).not_gt⟩⟩)
    (Equiv.refl _) (fun j => by rw [Fin.card_Iic]; rfl)
  have msuf : ∀ j, MeasurableSet {u : Fin (n + 1) → ℝ | j ∈ suf q u} := fun j => by
    have e : {u : Fin (n + 1) → ℝ | j ∈ suf q u} = recSet q (Ici j) j :=
      Set.ext fun u => hsufS j u
    rw [e]; exact measurableSet_recSet q _ j
  have mpre : ∀ j, MeasurableSet {u : Fin (n + 1) → ℝ | j ∈ pre q u} := fun j => by
    have e : {u : Fin (n + 1) → ℝ | j ∈ pre q u} = recSet q (Iic j) j :=
      Set.ext fun u => hpreS j u
    rw [e]; exact measurableSet_recSet q _ j
  have ia := integrable_signChanges ν G φ hφ (suf q) msuf (fun _ => 1) (fun u => φ ∘ u)
    (fun u l => by simp)
  have ib := integrable_signChanges ν G φ hφ (suf q) msuf (fun l => (-1) ^ (l : ℕ))
    (fun u => alt (φ ∘ u)) (fun u l => by simp [alt])
  have ic := integrable_signChanges ν G φ hφ (pre q) mpre (fun _ => 1) (fun u => φ ∘ u)
    (fun u l => by simp)
  have id' := integrable_signChanges ν G φ hφ (pre q) mpre (fun l => (-1) ^ (l : ℕ))
    (fun u => alt (φ ∘ u)) (fun u l => by simp [alt])
  simp only [Nat.cast_add]
  refine ⟨((ia.add ib).add ic).add id', ?_⟩
  have e1 := integral_add ((ia.add ib).add ic) id'
  have e2 := integral_add (ia.add ib) ic
  have e3 := integral_add ia ib
  simp only [Pi.add_apply] at e1 e2 e3
  linarith

end Shepp
