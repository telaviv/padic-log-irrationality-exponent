# The ℓ-adic irrationality exponent of ℓ-adic logarithms of rational numbers is two (Lean 4)

A Lean 4 + Mathlib proof, accompanying the paper *The ℓ-adic irrationality exponent of ℓ-adic logarithms of rational
numbers is two* (preprint, 2026), of the single-prime case of its main results. Let ℓ be a prime and r > 0 a rational
number with r ≠ 1 and ℓ ∤ num(r)·den(r). Put log_ℓ r = (1/N)·Σ_{k≥1} (−1)^{k−1}(r^N − 1)^k/k ∈ ℚ_ℓ, with N = ℓ − 1 for odd
ℓ and N = 2 for ℓ = 2.

* **Theorem M′.** For every ε > 0: |a − b·log_ℓ r|_ℓ > max(|a|,|b|)^(−2−ε) for all integers a, b with b ≠ 0 and
  max(|a|,|b|) large. Together with the sharpness statement below: **μ_ℓ(log_ℓ r) = 2**.
* **Theorem M** (mixed real/ℓ-adic Ridout). For every C, ε > 0 and all large b: if |a − b·log r| ≤ C·b, then
  |log r − a/b|·|a − b·log_ℓ r|_ℓ > b^(−2−ε).
* **Corollary M3** (S-adic Roth form). min(1, |log r − a/b|)·|a − b·log_ℓ r|_ℓ > max(|a|, b)^(−2−ε) for large heights.
* **Irrationality.** log_ℓ r ∉ ℚ.
* **Sharpness.** For every H₀ there is a coprime pair (a, b), b ≠ 0, of height ≥ H₀ with
  |a − b·log_ℓ r|_ℓ ≤ max(|a|,|b|)^(−2).

All theorems are checked with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). No file uses
`sorry`, `admit`, `axiom` or `native_decide`.

## Main theorems

The statements are in `RidoutPadic/Statements.lean`. They import only Mathlib and define the ℓ-adic logarithm by its
series (`padicLogOne`, `logIndex`, `logL`). The proofs are assembled in `RidoutPadic/Final.lean`:

| Result | Statement (`RidoutPadic.…`) | Theorem (`RidoutPadic.…`) |
|---|---|---|
| Theorem M′ | `StatementMprime` | `theoremMprime` |
| Theorem M | `StatementM` | `theoremM` |
| Corollary M3 | `StatementM3` | `corollaryM3` |
| log_ℓ r ∉ ℚ | `StatementIrrational` | `irrational` |
| sharpness | `StatementSharp` | `sharp` |
| μ_ℓ(log_ℓ r) = 2 | — | `mu_eq_two` |

`Axioms.lean` prints the axioms of all of them.

## Layout

```
RidoutPadic/Statements.lean   statements (plain Mathlib)
RidoutPadic/Interface.lean    internal interfaces between the four parts
RidoutPadic/Basics/           ℓ-adic log and exp series, the identity R^k = Σ (k log_ℓ R)^n/n!, sharpness (pigeonhole)
RidoutPadic/Analytic/         the ℓ-adic analytic upper bound for the interpolation minor (paper, Proposition 4.1)
RidoutPadic/Mprime/           cleared matrix, Hadamard-type bound, product formula, parameters: the core of M′
RidoutPadic/Assembly/         the mixed (real and ℓ-adic) machine for M, reductions, M3, irrationality, transfer r ↔ r^N
RidoutPadic/Final.lean        assembly
```

About 5400 lines of Lean on top of the Lake dependency
[telaviv/log-ridout-theorem](https://github.com/telaviv/log-ridout-theorem), which in turn builds on
[telaviv/log-base-b-irrationality-exponent](https://github.com/telaviv/log-base-b-irrationality-exponent) and the vendored
rational-log library of r52367950-max (μ(log r) = 2). The moving-centre interpolation theorem of Liu–Jiang–Zhang, the
parameter construction and the archimedean analytic bound come from there, all *proved* in Lean. The ℓ-adic logarithm and
exponential, the ℓ-adic analytic bound, the Hadamard step, the product-formula argument and the reductions are proved here.

## Scope and deviations from the paper

* Only the single-prime case (D = ∅, P = {ℓ}) of Theorems M′, M and Corollary M3 is formalised; the paper's S-adic
  versions with several primes and denominator factors are not. Also not formalised: r < 0 or ℓ | num·den in the
  corollary on μ_ℓ, its window statement, the corollary on convergents, the extension to u·log s + v, and part (a) of
  the sharpness proposition.
* The archimedean bound is used only where |log R − a/b| ≤ 1 (the bound of the rational-log library); larger errors are
  handled by Theorem M′. The profile argument uses a finite partition of exponents instead of compactness.
* μ_ℓ itself is not defined; `mu_eq_two` packages the upper bound and the sharpness statement.

`FIDELITY_REFEREE.md` is an independent comparison of the statements with the paper (PASS with notes).

## Versions and build

* Lean `leanprover/lean4:v4.34.1`; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
* Dependency: telaviv/log-ridout-theorem `72f4253e2484a63e411a939718ce722df7d3d93f`.

```
lake exe cache get
LEAN_NUM_THREADS=4 lake build              # the vendored library takes ~1.5 h on first build
LEAN_NUM_THREADS=4 lake env lean Axioms.lean
```

`lake-manifest.json` is checked in on purpose. The vendored rational-log library is a path dependency of the μ_b(log r)
package. As a transitive dependency, its path must be given relative to this project's root
(`.lake/packages/MuBLog/vendor/rational_log`), which is what the root manifest pins.

## Licence and provenance

Apache-2.0 (`LICENSE`); see `NOTICE`. The dependencies' vendored library and the code ported from them are AI-generated
and not reviewed by humans, and so is this development; every theorem used is re-checked by the Lean kernel in this
build. See `TRUST.md`.
