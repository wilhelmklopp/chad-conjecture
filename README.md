# Real zeros of random polynomials: the constant 2, checked in Lean

Let μ be a probability law on the reals, a_0, …, a_n independent with law μ, and N_n the number of
distinct real zeros of a_0 + a_1 x + … + a_n x^n. Write H_m = 1 + 1/2 + … + 1/m.

## What is proved

"Atomless" means P(a_0 = t) = 0 for every t.

| | Statement | Lean name |
|---|---|---|
| S | There is **one** symmetric law with a density such that, for every c < 2, E N_n ≥ c log n for infinitely many n. | `exists_law_frequently_ge` |
| U | There is one constant C such that E N_n ≤ 2(H_{n+1} − 1) + C for **every** symmetric atomless law and every n ≥ 1. | `exists_harmonic_ceiling` |
| | So the largest value of limsup E N_n / log n over symmetric atomless laws is exactly 2, and it is attained. | `isGreatest_limsup` |
| | Shepp's conjecture (Moscow Math. J. 10 (2010), p. 809), read as "for every law and ε > 0, E N_n ≤ (1 + ε) log n for all large n", is false, even for symmetric laws with a density. | `not_shepp_conjecture` |
| E | The exact bound E N_n ≤ 2(H_{n+1} − 1), without C, for **n ≤ 6** and every symmetric atomless law: 1, 5/3, 13/6, 77/30, 29/10, 223/70 for n = 1, …, 6. | `expectedZeros_le_two_harmonic_six` |
| B | For each n and c < 2(H_{n+1} − 1) some symmetric law with a density has E N_n > c. For the coefficients ± exp(−e^{MU}), U uniform on [0, 1], E N_n → 2(H_{n+1} − 1) as M → ∞. | `exists_law_gt`, `tendsto_expectedZeros_singleLaw` |
| X | **Random exponents.** For arbitrary a_1, …, a_N > 0, independent fair signs ε_i and independent T_i, uniform on [0, 1], the mean number of positive zeros of Σ ε_i a_i x^{T_i}, counted with multiplicity, is at most 1/2 + 1/3 + … + 1/N, for every N; no smaller bound holds for all a. Almost surely all positive zeros are simple. | `expectedRootsMult_le_harmonic`, `exists_lt_expectedRootsMult`, `ae_simple_roots` |
| R | **Random signs.** For coefficients ±1, independent and fair, the mean number of real zeros is at most 2(H_{n+1} − 1) for **every** n, also if they are counted with multiplicity. | `signs_mean_roots_le`, `expectedZeros_signLaw_le` |
| K | **One kick against all the others.** M kicks of arbitrary sizes come in random order at the times 0, 1, …, M − 1, exactly one of them, the i-th, in the negative direction. Summed over i, the mean number of changes of side of the particle is at most 2(H_M − 1). | `Graded.graded_one` |

The first two in Lean (`Shepp/Main.lean`, `Shepp/Ceiling/Main.lean`):

```lean
theorem exists_law_frequently_ge :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ μ ≪ volume ∧
      ∀ c < 2, ∃ᶠ n : ℕ in atTop, c * Real.log n ≤ expectedZeros μ n

theorem exists_harmonic_ceiling : ∃ C : ℝ, ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ x, μ {x} = 0) →
    μ.map (fun x => -x) = μ → ∀ n : ℕ, 1 ≤ n →
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) + C
```

`expectedZeros` and `realZeros` (`Shepp/Defs.lean`) are the only definitions of our own in these
statements. That `expectedZeros` is a true expectation, the same for every iid sequence with law μ, is
proved in `integrable_ncard_realZeros` and `expectedZeros_eq_integral`.
Own definitions in the other rows: X `expectedRootsMult` (`Shepp/Exponents/Simple.lean`), with `sg` for the
sign and `unitLaw` for the uniform law; K `posAt`, `oneNeg` (`Shepp/Graded.lean`), `crossings`
(`Shepp/Exponents/Basic.lean`) and `avgPerm`. Row R uses Mathlib's `Polynomial.roots`.

## What is not proved

- The exact bound E N_n ≤ 2(H_{n+1} − 1), without C, for all symmetric atomless laws and n ≥ 7. It is a
  conjecture; row R is a special law, and rows X and K are related statements.
- A value for C. The accompanying paper has 30; Lean only has "some C".
- Anything about non-symmetric laws in the upper bound, or about laws with atoms other than fair signs ±1
  (row R).
- For Shepp's conjecture: the readings "for infinitely many n" and "whenever the limit exists" are not
  refuted.
- In all rows but X and R zeros are counted without multiplicity. For atomless laws multiple zeros have
  probability zero, so nothing is lost, but this remark is formalised only for random exponents.

## How to check it

Install [elan](https://github.com/leanprover/elan), then in this directory:

```sh
lake exe cache get                 # downloads Mathlib, prebuilt (about 8 GB on disk)
lake build                         # checks every proof (a few minutes)
lake env lean CheckAxioms.lean     # lists the axioms used
```

The last command should show only `propext`, `Classical.choice` and `Quot.sound`, Lean's standard
axioms, for every theorem. What is left to trust: that the statements and definitions say what you
think, Lean's kernel, and the prebuilt Mathlib files. To drop the last one, use a fresh clone, skip the
first command and run `LAKE_ARTIFACT_CACHE=false lake build --no-cache` (hours; not tried here).

Lean 4.37.1, Mathlib v4.37.1 (exact commit in `lake-manifest.json`). `PROOF.md` describes the proofs.

## Who wrote it

The Lean code and these texts were written by AI systems, and no human has checked them line by line. A
human reader should check the statements and the definitions; the proofs are checked by Lean's kernel.

## Licence

Apache License 2.0, the licence of Mathlib. See `LICENSE`.
