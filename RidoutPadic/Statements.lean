import Mathlib

/-!
# Frozen statements (frozen 2026-12-05)

The single-prime cases (`D = ∅`, `P = {ℓ}`) of Theorem M′, Theorem M and Corollary M3 of
the accompanying paper, plus two companions (irrationality of `log_ℓ r`, paper, Lemma 5.5,
and sharpness of the exponent 2, paper, Proposition 7.1(b)). Everything here is written against plain Mathlib
(`ℚ_[ℓ]`, `tsum`, `Real.log`, real powers). Nothing in this file depends on `RidoutLog`, `MuBLog` or the vendored
libraries.

## The `ℓ`-adic logarithm (paper, §2)

* `padicLogOne ℓ x = Σ_{n ≥ 0} (−1)ⁿ (x − 1)ⁿ⁺¹ / (n + 1)`, the series of `log(1 + (x − 1))`. It converges for
  `‖x − 1‖ < 1` (`RidoutPadic.PadicBasicsStatement`, proved in `RidoutPadic/Basics`); outside that disc the `tsum`
  is junk (`0`), but it is only ever evaluated inside.
* `logL ℓ r = padicLogOne ℓ (r ^ N) / N` with `N = logIndex ℓ` (`ℓ − 1` for odd `ℓ`, `2` for `ℓ = 2`). For `ℓ ∤ num·den`
  we have `r^N ≡ 1 mod ℓ` (mod `8` if `ℓ = 2`), so this is the Iwasawa logarithm `log_ℓ r ∈ ℓℤ_ℓ` (resp. `4ℤ₂`) of
  paper, §2, whose value does not depend on the choice of `N`.

## Notation

`a/b` with `a, b` integers (the paper writes `p/q`); `H(a, b) = max(|a|, |b|)`; `ξ = log r ∈ ℝ`; `ξ_ℓ = logL ℓ r`.
Pairs need not be reduced (paper, §5 removes coprimality).
-/

namespace RidoutPadic

/-- `N_ℓ = ℓ − 1` for odd `ℓ` and `N_2 = 2` (paper, §2). -/
def logIndex (ℓ : ℕ) : ℕ := if ℓ = 2 then 2 else ℓ - 1

/-- The `ℓ`-adic logarithm series `log x = Σ_{n ≥ 0} (−1)ⁿ (x − 1)ⁿ⁺¹ / (n + 1)` (convergent for `‖x − 1‖ < 1`). -/
noncomputable def padicLogOne (ℓ : ℕ) [Fact ℓ.Prime] (x : ℚ_[ℓ]) : ℚ_[ℓ] :=
  ∑' n : ℕ, (-1 : ℚ_[ℓ]) ^ n * (x - 1) ^ (n + 1) / ((n : ℚ_[ℓ]) + 1)

/-- The Iwasawa logarithm `log_ℓ r = log_ℓ(r^N) / N` with `N = logIndex ℓ` (paper, §2), for `ℓ ∤ num(r)·den(r)`. -/
noncomputable def logL (ℓ : ℕ) [Fact ℓ.Prime] (r : ℚ) : ℚ_[ℓ] :=
  padicLogOne ℓ ((r : ℚ_[ℓ]) ^ logIndex ℓ) / (logIndex ℓ : ℚ_[ℓ])

/-- **Theorem M′** (paper, §1, special case `D = ∅`, `P = {ℓ}`; no window): for every `ε > 0`,
`|a − b·log_ℓ r|_ℓ > H(a, b)^{−2−ε}` for all `a, b ∈ ℤ`, `b ≠ 0`, with `H(a, b)` large. Equivalently, together with
`StatementSharp`, `μ_ℓ(log_ℓ r) = 2`. -/
def StatementMprime : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℚ), 0 < r → r ≠ 1 → ¬ (ℓ : ℤ) ∣ r.num → ¬ ℓ ∣ r.den →
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ a b : ℤ, b ≠ 0 → (H₀ : ℤ) ≤ max |a| |b| →
      ((max |a| |b| : ℤ) : ℝ) ^ (-(2 + ε)) < ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖

/-- **Theorem M** (paper, §1, special case `D = ∅`, `P = {ℓ}`; mixed, in a window): for every window `C > 0` and
`ε > 0`, `|log r − a/b| · |a − b·log_ℓ r|_ℓ > b^{−2−ε}` for all `a ∈ ℤ` and all large `b ∈ ℕ` with
`|a − b·log r| ≤ C·b`. -/
def StatementM : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℚ), 0 < r → r ≠ 1 → ¬ (ℓ : ℤ) ∣ r.num → ¬ ℓ ∣ r.den →
    ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ a : ℤ, ∀ b : ℕ, Q ≤ b →
      |(a : ℝ) - (b : ℝ) * Real.log (r : ℝ)| ≤ C * b →
      (b : ℝ) ^ (-(2 + ε)) <
        |Real.log (r : ℝ) - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖

/-- **Corollary M3** (paper, §1, special case `D = ∅`, `P = {ℓ}`; S-adic Roth form for `S = {∞, ℓ}`):
`min(1, |log r − a/b|) · |a − b·log_ℓ r|_ℓ > H(a, b)^{−2−ε}` for all `a ∈ ℤ`, `b ≥ 1` with `H(a, b)` large. -/
def StatementM3 : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℚ), 0 < r → r ≠ 1 → ¬ (ℓ : ℤ) ∣ r.num → ¬ ℓ ∣ r.den →
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ a : ℤ, ∀ b : ℕ, 0 < b → (H₀ : ℤ) ≤ max |a| (b : ℤ) →
      ((max |a| (b : ℤ) : ℤ) : ℝ) ^ (-(2 + ε)) <
        min 1 |Real.log (r : ℝ) - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖

/-- **Lemma 4.2** of the paper (also Mahler 1932): `log_ℓ r ∉ ℚ`. -/
def StatementIrrational : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℚ), 0 < r → r ≠ 1 → ¬ (ℓ : ℤ) ∣ r.num → ¬ ℓ ∣ r.den →
    ∀ x : ℚ, logL ℓ r ≠ (x : ℚ_[ℓ])

/-- **Sharpness** (paper, Proposition 7.1(b)): there are coprime pairs of arbitrarily large height with
`|a − b·log_ℓ r|_ℓ ≤ H(a, b)^{−2}`. -/
def StatementSharp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℚ), 0 < r → r ≠ 1 → ¬ (ℓ : ℤ) ∣ r.num → ¬ ℓ ∣ r.den →
    ∀ H₀ : ℕ, ∃ a b : ℤ, b ≠ 0 ∧ Int.gcd a b = 1 ∧ (H₀ : ℤ) ≤ max |a| |b| ∧
      ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ ≤ ((((max |a| |b| : ℤ) : ℝ)) ^ 2)⁻¹

end RidoutPadic
