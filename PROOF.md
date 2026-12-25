# Notes on the proofs

How the proofs in this repository go. The statements and their scope are in `README.md`. "The paper" is
the accompanying paper with its supplement; the proof of Theorems S and B there follows this one.

## Theorems S and B (`Shepp/`)

Coefficients live on wildly different scales, so that the records of |a_l|, read from the right and from
the left, decide where the real zeros are.

- `Law.lean`: one variable x, uniform on [−1, 1], gives a coefficient. Block k is
  cut(k+1) < |x| ≤ cut(k), and there the coefficient is sign(x) · exp(H_k − exp(M_k |x|)). The heights H_k
  grow so fast that lower blocks are negligible in the degree where block k is used.
- `Zeros.lean`: for each record there is a point where its term outweighs all others together. Sign
  changes between neighbouring records give zeros by the intermediate value theorem.
- `Records.lean`: the place j is a record inside the block with probability at least
  (1 − (1−q)^s − ε)/s, with s the number of places from j to the end, q the probability of block k or
  higher and ε that of the bad event. Sum over s and use Σ (1−q)^s/s ≤ log(1/q). Changing the sign of
  one coefficient shows that each pair of neighbouring records has opposite signs half of the time.
- `Block.lean`: the resulting bound for one degree. `Main.lean`: the theorems.
- `Upper.lean`, `RecordsUpper.lean`, `TheoremB.lean`: the matching upper bound for the laws of Theorem B, by
  Rolle's theorem between neighbouring records.
- `Measurability.lean`: the number of distinct zeros is a measurable function of the coefficients.

## Theorem U (`Shepp/Ceiling/`)

The coefficients act as kicks at times 0, 1, 2, … on a particle at rest. By Descartes' rule for
P(x)/(1−x)² the zeros in (0, 1) are at most the passages of the particle through 0, and the other zeros
are reduced to these by symmetry. For fixed magnitudes in random order with random signs, the passages
are compared with those for kicks at independent uniform times.

- `Descartes.lean`, `Reduction.lean`: from random polynomials to fixed magnitudes.
- `Increment.lean`: adding the k-th kick raises the mean number of passages by F^d/(2k). The final
  induction (`Main.lean`) adds one kick at a time.
- `Continuous.lean`: for uniform times the increment is F^c/(2k), and for each set b of k ≥ 2 magnitudes
  without a rational linear relation
  F^c = 4 E|S|f(S) + 2 (k g(b) − Σ_i g(b without b_i)), where S = Σ ±b_j, f is the density of Σ b_j U_j
  with U_j uniform on [−1, 1], and g is the probability of a passage after time 1. The last two terms
  telescope.
- `Key.lean`: E|S|f(S) ≤ 1/4. If P(|Σ_{j≠i} b_j U_j| ≤ b_i) ≥ 1/2 for some i this follows from
  log-concavity. Otherwise a second-moment argument on the slice Σ b_j U_j = 0 is used, which needs
  f(0)·‖b‖ ≤ 0.7 (`DensityBound.lean`, by Fourier inversion; the paper quotes Ball's theorem).
- `Density.lean`, `Slice.lean`: these densities are even, unimodal and log-concave, and the slice can be
  computed with any coordinate.
- `Coupling.lean`, `Insertion.lean`, `Swap.lean`, `SmallEntries.lean`, `Comparison.lean`: the comparison
  F^d ≤ F^c + C k^(−1/24). A magnitude that is not small is inserted at a random place; if all are small,
  neighbouring places are swapped. For small magnitudes the mean of |Z|, Z = Σ b_j U_j, is bounded by
  (2/3) f(0) Σ b_j² / (1 − 2ρ f(0)), with ρ the largest magnitude and 2ρ f(0) < 1, by integration by parts
  and log-concavity. The paper's supplement follows the same steps with explicit constants, which gives 30.

## The exact bound for n ≤ 6 (`Shepp/Small/`)

By the increment formula it is enough, for n ≤ 4, that F^d(b) ≤ 1 for every set b of at most five
magnitudes. For six magnitudes this fails; there F^d(b) + 2 A(b) ≤ 3 is used, with A(b) the mean of F^d over
the three-element subsets of b (`Fd_six_le` in `DegreeFive.lean`).

F^d(b) counts triples (last magnitude, signs, order of the others), each given by four linear
inequalities in b. `Checker.lean` proves a small checker correct: the cone of ordered magnitudes is cut
along edges into simplicial cones; at each leaf the triples with a form that is ≤ 0 at all corners are
dropped and the rest is counted. `Fast.lean` does the same with all coefficients at one corner packed into
one large natural number, which makes the check fast enough for five and six magnitudes. The trees in
`Certificates.lean` and `CertificateSix.lean` (2, 12, 219 and 1,861 leaves for three to six magnitudes)
were found by a search outside Lean and are not trusted: the checkers are evaluated by Lean's kernel
(`decide +kernel`, no extra axiom). Each of the two files takes well under a minute.

For seven magnitudes (`DegreeSix.lean`) the bounds are F^d(b) ≤ 1 + c D(b) with D(b) the mean of 1 − F^d over the
three-element subsets, c = 1/2 for six and 7/4 for seven magnitudes; D(b) has a closed form, a sum over the pairs
with b_j < 2 b_i. The checker (`SevenRows.lean`, `SevenRoot.lean`) counts, for every choice of the last kick and
of the signs, the orders whose position has the wrong sign on the whole cone. All counts at one corner are packed
into one natural number. The trees (`CertificateSeven*.lean`, 707 and 3,801 leaves) were found by an untrusted
search; the kernel needs about two minutes for them.

### The constant 89 (`Explicit*.lean`)

The comparison F^d ≤ F^c + error is done again with explicit errors: the range of the partial sums in random order,
the exact variance of the coupling, a sharp variance for the swaps, and three ranges for the number of kicks. The
induction starts at six kicks, where the exact bound is known.

### The constant 27 (`Sharp*.lean`)

The same comparison with better estimates; the paper's proof by hand gives 30. The swap argument is applied with a weight that cancels the linear
part of the conditional variance (`SharpWeighted.lean`, with Stein's equation for |y| in `SharpStein.lean`); the density of the
sums is at most 0.77 divided by the norm (`SharpDensity.lean`); the range enters on one side only. Then 27 = 1 + 2 · 12.95 (rounded
up): 4.972 for 7 to 64 kicks, 7.884 for 64 to 2^40, from a table of 131 rows whose rational inequalities the kernel checks
(`SharpTable.lean`), and less than 0.08 beyond that (`SharpEnd.lean`).

## Hull edges and the lower limit (`Shepp/Hull/`, `Shepp/TheoremE/`)

- `Hull/`: a rising edge starts and ends at a record; its mean number is estimated by an integral over the line through
  the two points (`MainEstimate.lean`), and suitable degrees make it at most (1 + o(1)) log n / 2 (`Degrees.lean`).
- `TheoremE/`: for the law of row S and the degrees 8 deg(k)² log₂ deg(k) one block decides; every zero belongs to a pair of
  neighbouring records, with at most two real zeros each, and there are few records.

## Zeros against hull edges (`Shepp/TheoremD/`)

A real zero lies near an edge of the hull of the points (j, log|a_j|). The expected number of zeros that an edge gets is
estimated by an integral over all lines (`EdgeIntegral.lean`, `Charge.lean`); fair signs give the factor 1/2 (`Half.lean`).
Edges whose line has a low intercept are few: one more point on each side turns them into records (`Intercept.lean`).
`Example.lean` gives a law that satisfies the assumptions.

## Gaussian coefficients and multiplicity (`Shepp/Gauss/`)

The Kac–Rice formula is not in Mathlib and is not needed. Two linear forms of independent centred normal variables
have opposite signs with probability at most s/π if |p|²|q|² ≤ (1 + s²)⟨p, q⟩² and ⟨p, q⟩ > 0 (`Pair.lean`). The zeros in
(0, 1) are almost surely simple (`Simple.lean`), so they are found as sign changes on fine grids (`Cells.lean`). On
the grids tanh(Ui/M) and exp(−T(1 − i/M)) the bounds of `Bounds.lean` and Fatou's lemma give
E N_n ≤ (4/π)(log(1 + 2n)/2 + 1/√2) (`Main.lean`), which is enough for n ≥ 5; smaller degrees are covered by row E.
`Multiplicity.lean`: a double zero makes −a_0 a critical value of a polynomial, and there are finitely many.

## Random exponents (`Shepp/Exponents/`)

The sum Σ ε_i a_i x^{T_i} is treated like a polynomial: the coefficients act as kicks at the random times
T_i, and by a Descartes argument the zeros in (0, 1) are at most the passages of the particle.

- `Crossings.lean`, `Path.lean`, `Roots.lean`: passages, the increment formula for one more kick, and the
  way from passages to zeros, for all magnitudes.
- `Deletion.lean`: it is enough that F^c(b) + (9/10) J(b) ≤ 1 + (9/10) q(b) for all b, where J and q are means
  that telescope with the largest magnitude taken away.
- `Rows.lean`: this inequality follows from an inequality between functions of one real variable. It is
  proved by hand if the largest magnitude is large or the small ones are very small.
- `Analytic.lean`, `Normal.lean`, `Sharper.lean`, `Exact.lean`: Fourier bounds for the density of Σ b_j U_j
  and its distance from the normal law.
- `Eval.lean`, `Leaf.lean`, `LeafSmall.lean`, `Cells.lean`, `CellSound.lean`, `Regimes.lean`, `Cover.lean`: the
  remaining compact range is cut into about 190,000 boxes; a verified checker with fixed point numbers
  proves the inequality on each. The trees of bisections in `Boxes/` and the tables of the cosine and the
  normal law (`Tables.lean`, `TablesCos.lean`) were written by programs that are not trusted; Lean's kernel
  checks them (`decide +kernel`, about two minutes in total).
- `Sharp.lean`: for magnitudes exp(−L^{2k}) the mean tends to the bound. `Simple.lean`: zeros are simple
  almost surely, and the counts are measurable.

## Random signs (`Shepp/Signs/`)

This is the proof in the supplement of the paper; only the finite table ends earlier here, at 160 instead of 200.

The magnitudes 1 are replaced by nearly equal generic ones (`Perturb.lean`). For k kicks the increment is then at
most k times a probability for a random sign vector: sum and first moment 0 (k odd), or sum 1 and small first
moment (k even) (`Walk.lean`). `Count.lean` bounds the first by an exchange argument and the second by
Sperner's theorem, after pairing the places j and k − j. `Sum.lean` adds up: a finite table and a tail.
`Mult.lean`: the same with multiplicities. Descartes' rule counts them for all zeros but 1 and −1. A multiple
zero there needs two sets of places with equal power sums, which is rare enough.

## One kick against all the others (`Shepp/Graded.lean`)

After the negative kick the path is convex, so there are at most two changes of side. If there is one at all,
every kick of at least the same size comes later; and for a kick smaller than the sum of the others it can't
happen both for an order and for its reverse.
