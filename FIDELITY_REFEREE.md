# Fidelity referee: the Lean statements vs the accompanying paper (2026-12-05)

> **Applied after this report.** The proposed wording (§6) was used, with small changes, in §1 and §10 of the paper.


Scope: the frozen statements in `RidoutPadic/Statements.lean`, the final theorems in `RidoutPadic/Final.lean`, and the
paper's `§1 of the paper` (Thm 1.1, Cor 1.2, Thm 1.3, Cor 1.4, sharpness paragraph), `§2 of the paper` (definition of
`log_ℓ`) and `s7_sharp` (Prop. `prop:sharp`). Read-only review; I did not build the project or rerun
`#print axioms` (no axiom log is stored in this folder; `Axioms.lean` is the script to run).

**Verdict: PASS with notes.** No MAJOR discrepancy. Every frozen statement is exactly the paper's single-prime case
(`D = ∅`, `P = {ℓ}`, `r > 0`, `ℓ ∤ r₁r₂`), in places marginally stronger; none is vacuous. The notes concern scope and
the paper's text, which currently says the new parts are not formalised.

## 1. The ℓ-adic logarithm

* `padicLogOne ℓ x = ∑' n, (-1)^n (x-1)^(n+1)/(n+1)` is the series `Σ_{k≥1} (-1)^{k-1}(x-1)^k/k`. `logL ℓ r =
  padicLogOne ℓ (r^N)/N` with `N = logIndex ℓ = ℓ-1` (`ℓ` odd) or `2` (`ℓ = 2`). This is **literally** the displayed
  formula for `log_ℓ r` in s1 (same `N`, same series), so the paper's remark that the Iwasawa logarithm does not
  depend on `N` is not even needed for the match. ✔
* Convergence / the junk value of `tsum`. In every Statement the hypotheses `ℓ ∤ r.num`, `ℓ ∤ r.den` give `r^N ≡ 1 mod
  ℓ` (mod 8 for `ℓ = 2`), so `‖r^N - 1‖ < 1`; in the complete nonarchimedean field `ℚ_[ℓ]` the terms tend to 0, so the
  family is (unconditionally) summable and `tsum` is the true sum. The project also proves this inside
  `PadicBasicsStatement` (`HasSum … (padicLogOne ℓ x)` for `‖x-1‖ < 1`, plus `‖r^logIndex - 1‖ ≤ ℓ^{-logDepth}`).
  Independently of that, `StatementIrrational` (proved) rules out `logL ℓ r ∈ ℚ`, in particular the junk value `0`;
  and `StatementMprime` would be false for `logL = 0` (take `a = 0`, `b` large). So the definition is not degenerate
  for any argument used. ✔
* Casts `(r : ℚ_[ℓ])`, `(logIndex ℓ : ℚ_[ℓ])` (nonzero in characteristic 0) are harmless. ✔

## 2. Statement by statement

Common hypotheses: `∀ ℓ [Fact ℓ.Prime] (r : ℚ), 0 < r → r ≠ 1 → ¬ (ℓ:ℤ) ∣ r.num → ¬ ℓ ∣ r.den`. Since `r.num, r.den`
are the coprime numerator and positive denominator, this is exactly "r = r₁/r₂ ∈ ℚ_{>0} \ {1}, r₁, r₂ coprime positive,
ℓ ∤ r₁r₂". `‖·‖` on `ℚ_[ℓ]` is the ℓ-adic absolute value with `‖ℓ‖ = ℓ⁻¹`, as in the paper. `Real.log` is the natural
log. `x ^ (-(2+ε))` with `ε : ℝ` is `Real.rpow`; in every use the base is a positive integer (see below), so no
`0 ^ negative` junk arises.

| Lean | Paper | Match |
|---|---|---|
| `StatementMprime` | Thm 1.1 (`thm:main`), `D = ∅`, `P = {ℓ}` | exact |
| `StatementM` | Thm 1.3 (`thm:mixed`), `D = ∅`, `P = {ℓ}` | exact (window `C > 0` instead of `Ω ≥ 1`: Lean slightly stronger) |
| `StatementM3` | Cor 1.4 (`cor:roth`), `D = ∅`, `P = {ℓ}` | exact |
| `StatementIrrational` | `log_ℓ r ∉ ℚ` (Lemma `lem:irr`; Mahler) | exact |
| `StatementSharp` | Prop `prop:sharp`(b), `P = {ℓ}` | exact ("infinitely many" ⇔ "for every H₀ one of height ≥ H₀") |
| `mu_eq_two` = `StatementMprime ∧ StatementSharp` | Cor 1.2, first sentence, for `r > 0`, `ℓ ∤ r₁r₂` | see §3 |

Details.

* **M′.** `∀ ε > 0, ∃ H₀ : ℕ, ∀ a b : ℤ, b ≠ 0 → H₀ ≤ max |a| |b| → (max|a||b| : ℝ)^(-(2+ε)) < ‖a - b·logL‖`.
  Quantifier order (`r, ℓ, ε` before `H₀`), heights `max(|p|,|q|)`, `q ≠ 0` (not `q > 0`), no coprimality: all as in
  Thm 1.1. `b ≠ 0` forces `H ≥ 1`, so the rpow is the honest power. ✔
* **M.** `∀ C > 0, ∀ ε > 0, ∃ Q : ℕ, ∀ a : ℤ, ∀ b : ℕ, Q ≤ b → |a - b log r| ≤ C b →
  b^(-(2+ε)) < |log r - a/b| · ‖a - b·logL‖`. Equivalence with "for all integers `q ≥ Q` and `p` with `|p − qξ| ≤ Ωq`":
  any `Q` may be replaced by `max(Q,1)`, after which `b : ℕ, Q ≤ b` and "integer `q ≥ Q`" range over the same set
  (positive integers `≥ Q`). If a prover chose `Q = 0`, the `b = 0` instance reads `0 < |log r|·‖a‖` (Lean `x/0 = 0`,
  `0^(neg) = 0`), which is false for `a = 0`; so a proof necessarily works with `Q ≥ 1` — no junk is exploited. The
  Lean window `C > 0` is a (harmless) strengthening of `Ω ≥ 1` (the condition is monotone in `Ω`). Fraction not
  reduced: ✔. Product over `D = ∅` is empty. ✔
* **M3.** `b : ℕ, 0 < b`, `H₀ ≤ max |a| b`, `min 1 |log r - a/b| * ‖a - b·logL‖` (parses as `(min 1 _) * _`). ✔
* **Irrational.** `∀ x : ℚ, logL ℓ r ≠ x`. ✔
* **Sharp.** `∀ H₀ : ℕ, ∃ a b : ℤ, b ≠ 0 ∧ Int.gcd a b = 1 ∧ H₀ ≤ max |a| |b| ∧ ‖a - b·logL‖ ≤ ((max|a||b|)^2)⁻¹`.
  Since only finitely many pairs have bounded height, this is equivalent to "infinitely many coprime pairs with
  `q ≠ 0` and `|p − q log_ℓ r|_ℓ ≤ Ht(p,q)^{-2}`", which is Prop `prop:sharp`(b) for `P = {ℓ}`. `H ≥ 1`, so
  `(H^2)⁻¹ = H^{-2}`. ✔

## 3. Does `mu_eq_two` express μ_ℓ(log_ℓ r) = 2?

Yes, by a two-line argument that is not itself formalised (μ_ℓ is not defined in Lean). With the paper's definition
(sup of μ such that `|p − qy|_ℓ ≤ Ht^{-μ}` for infinitely many `(p,q) ∈ ℤ × (ℤ∖{0})`, pairs not necessarily coprime):
* if `μ > 2`, apply M′ with `ε = μ − 2`: every pair with `q ≠ 0` and `Ht ≥ H₀` violates the inequality, and only
  finitely many pairs have `Ht < H₀`; so `μ` is not in the set;
* `μ = 2` is in the set by `StatementSharp` (infinitely many, even coprime, pairs).
Hence the sup is exactly 2 (and the value is the same with or without a coprimality requirement, as the paper says). ✔

## 4. Final.lean and imports

* `theoremMprime : StatementMprime`, `theoremM : StatementM`, `corollaryM3 : StatementM3`,
  `irrational : StatementIrrational`, `sharp : StatementSharp`, `mu_eq_two : StatementMprime ∧ StatementSharp`. These
  are exactly the frozen props; the names resolve to `RidoutPadic.*` and there is no second definition of any
  Statement, `logL`, `padicLogOne` or `logIndex` anywhere in `RidoutPadic/`. ✔
* `Statements.lean` imports only `Mathlib`. ✔ (`Interface.lean` imports `OAIFormalLogAdapter` from the
  `RidoutLog` dependency, `../lean_ridoutlog_release`; that affects the proof, not the statements.)
* `grep` finds no `sorry`, `admit` or `axiom` in `RidoutPadic/`. The axiom check (`Axioms.lean`) was not rerun by me.
* Pins: Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## 5. Discrepancies

MAJOR: none.

MINOR (scope / documentation; none needs a Lean change):
1. **Single prime only.** Thm 1.1, Thm 1.3, Cor 1.4 are formalised only for `D = ∅`, `P = {ℓ}`. The general `D, P`
   statements (several primes, denominator factor `∏_{ℓ∈D}|q|_ℓ`) are not formalised.
2. **Cor 1.2 scope.** Lean covers `r ∈ ℚ_{>0}∖{1}` with `ℓ ∤ r₁r₂`, not the paper's `r ∈ ℚ^× ∖ ±ℓ^ℤ` (which uses the
   extension `log_ℓ ℓ = 0`, `log_ℓ(−1) = 0`, not defined in Lean). The reduction is the one-line identity
   `log_ℓ r = log_ℓ(|r| ℓ^{−v_ℓ(r)})`, but it is informal. The "Moreover" part of Cor 1.2 (window `|p| ≤ Ωq`, both the
   bound and the existence of coprime pairs with `|p−q log_ℓ r|_ℓ ≤ q^{−2+ε}`) is not formalised.
3. **μ_ℓ not defined.** `mu_eq_two` is the conjunction M′ ∧ Sharp; the step to `μ_ℓ = 2` is the informal argument of §3.
4. **Not formalised at all:** Cor 1.5 (`cor:conv`), Thm 1.6 (`thm:linear`, linear combinations `u log s + v`),
   Prop `prop:sharp`(a) (sharpness of Thm 1.3), and sharpness for several primes.
5. **Paper text is now out of date.** s1 "Status of the proof" says "The new parts of the argument, in particular the
   ℓ-adic analytic bound and the windowed archimedean bound, have not been formalised." The Lean library proves the
   ℓ-adic analytic bound (W2, `PadicAnalyticStatement`, for arbitrary weights) and the windowed mixed core (W4) in the
   single-prime setting, so this sentence must be revised (wording below). s10 is still "(In preparation.)".
6. Harmless strengthening: Lean Thm M allows any window `C > 0` (paper: `Ω ≥ 1`).

## 6. Proposed wording

### §10 of the paper (replace "(In preparation.)")

> The single-prime case of the main results is formally verified in Lean 4 (version 4.34.1) with Mathlib (commit
> `d13f23b`), in the library [URL]. The statements are written in a file that imports only Mathlib. There, for a prime
> $\ell$ and $r\in\QQ_{>0}\setminus\{1\}$ with $\ell\nmid r_1r_2$, the logarithm $\log_\ell r$ is defined exactly by the
> series in Section~\ref{sec:intro}, $\frac1N\sum_{k\ge1}(-1)^{k-1}(r^N-1)^k/k$ in $\QQ_\ell$ with $N=\ell-1$ for odd
> $\ell$ and $N=2$ for $\ell=2$, and its convergence is proved. The library proves, using only the standard axioms
> (propositional extensionality, choice and quotient soundness):
> \begin{itemize}
> \item Theorem~\ref{thm:main} for $D=\varnothing$ and $P=\{\ell\}$;
> \item Theorem~\ref{thm:mixed} for $D=\varnothing$ and $P=\{\ell\}$, for every window $\Omega>0$;
> \item Corollary~\ref{cor:roth} for $D=\varnothing$ and $P=\{\ell\}$;
> \item $\log_\ell r\notin\QQ$ (Lemma~\ref{lem:irr});
> \item Proposition~\ref{prop:sharp}(b) for $P=\{\ell\}$, in the form: for every $H_0$ there is a coprime pair $(p,q)$
>   with $q\ne0$, $\Ht(p,q)\ge H_0$ and $|p-q\log_\ell r|_\ell\le\Ht(p,q)^{-2}$.
> \end{itemize}
> Together, the first and the last item give $\mu_\ell(\log_\ell r)=2$, by the two-line argument in the proof of
> Corollary~\ref{cor:mu}; the exponent $\mu_\ell$ itself is not defined in the formal development. Not formalised are:
> the cases with several primes or $D\ne\varnothing$ of Theorems~\ref{thm:main} and~\ref{thm:mixed} and
> Corollary~\ref{cor:roth}; Corollary~\ref{cor:mu} for $r<0$ or $\ell\mid r_1r_2$, and its second statement (the
> window $|p|\le\Omega q$); Corollary~\ref{cor:conv}; Theorem~\ref{thm:linear}; and Proposition~\ref{prop:sharp}(a).
> The library builds on the Lean proofs accompanying \cite{RLog,Kri,KriR}, from which it takes the interpolation
> theorem (Theorem~\ref{thm:interp}) and the archimedean and arithmetic inputs; the new $\ell$-adic analytic bound
> (Proposition~\ref{prop:padic}), the Hadamard step, the product-formula argument and the reductions of
> Section~\ref{sec:mprime} are proved in the library itself. The formal proofs are AI-generated and have not been
> read by a human expert; an independent check confirmed that the formal statements match the single-prime cases
> above.

(Fill in `[URL]`, and keep "standard axioms only" only after `Axioms.lean` has been run on the final build.)

### §1 of the paper, "Status of the proof" — replace the last sentence

Old: "The new parts of the argument, in particular the $\ell$-adic analytic bound and the windowed archimedean bound,
have not been formalised."

New: "For a single prime ($D=\varnothing$, $P=\{\ell\}$), Theorems~\ref{thm:main} and~\ref{thm:mixed},
Corollary~\ref{cor:roth} and the sharpness of the exponent in Theorem~\ref{thm:main} are formally verified in Lean,
including the new $\ell$-adic analytic bound (Section~\ref{sec:lean}); the cases with several primes or with
$D\ne\varnothing$ have not been formalised."
