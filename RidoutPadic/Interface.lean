import RidoutPadic.Statements
import OAIFormalLogAdapter

/-!
# Internal interfaces between the four proof parts (frozen 2026-12-05)

Source: the accompanying paper (cited as the paper). Single prime `ℓ` (`D = ∅`, `P = {ℓ}`).

* `RidoutPadic/Basics` (W1) proves `PadicBasicsStatement` (paper, §2: convergence of the log series, the isometry
  `‖log x‖ = ‖x − 1‖` and the exponential identity `Σ (kξ)ⁿ/n! = x^k` on `1 + 𝔇_ℓ`, and `r^N ≡ 1`),
  `RatMinorBridgeStatement` (the rational matrix `ratMinor` below is the base library's complex matrix
  `centeredRationalMatrix`) and `SharpReductionStatement` (paper, Proposition 7.1(b), Dirichlet/Minkowski).
* `RidoutPadic/Analytic` (W2) proves `PadicAnalyticStatement`: paper, Proposition 4.1, the `ℓ`-adic analytic upper
  bound (2.2) for the determinant of `ratMinor`, for arbitrary weights, truncation orders and pairs with `ℓ ∤ qᵢ`.
* `RidoutPadic/Mprime` (W3) proves `ClearedIntegralityStatement` (the cleared matrix of [R] (3.1) is integral) and
  `MprimeCoreStatement` (paper, §5 with `D = ∅`: height weights, Hadamard at `∞` (Lemma 4.4), product
  formula, profiles, parameters, contradiction) from `PadicAnalyticStatement`, `RatMinorBridgeStatement` and
  `ClearedIntegralityStatement`.
* `RidoutPadic/Assembly` (W4) proves `MixedCoreStatement` (paper, §6, Theorem M under (C1), window, `⌈log q⌉`
  weights, archimedean bound of the base library) and derives the frozen statements M′, M, M3 and irrationality
  (paper, §§5–7: irrationality, unreduced pairs, `ℓ ∣ b`, sign of `b`, transfer `r ↦ R = r^N`, M3).

All `ℓ`-adic data enter through `LogData ℓ R Ξ v`: `Ξ = log_ℓ R` is characterised by `exp_ℓ(kΞ) = R^k` and
`‖Ξ‖ ≤ ℓ^{−v}` with `(ℓ − 1) v > 1` (i.e. `Ξ ∈ 𝔇_ℓ`). W1 supplies it for `R = r^{N_ℓ}`, `Ξ = padicLogOne ℓ R`,
`v = logDepth ℓ`; W2, W3 and W4 only assume it.

The matrix of paper, §4 is `ratMinor`: rows `ρ = (j, b)` of `InterpolationMatrix.Row K v0 θ w H` with
`b 0 = s` (`t`-order) and `b i.succ = βᵢ`; columns `selection ρ = c` of `InterpolationMatrix.Column w0 w H` with
`c 0 = h` (`Y`-degree) and `c i.succ = αᵢ`; entry `[t^s u^β] (R^j (1+t))^h ∏ᵢ (j pᵢ/qᵢ + Gᵢ(t) + uᵢ)^{αᵢ}` with
`Gᵢ = trunc_{Tᵢ} log(1+t)`. For `w = MatrixArithmetic.logWeights q` and `T = MatrixArithmetic.truncationOrders q F v0`
its determinant is (by `RatMinorBridgeStatement` and `rfl`) that of the base library's `centeredSelectedMinor`.
-/

open OAI.PiExponent

namespace RidoutPadic

noncomputable section

/-! ## `ℓ`-adic data -/

/-- The depth `v` with `r^{N_ℓ} ≡ 1 mod ℓ^v` used for the Iwasawa normalisation: `1` for odd `ℓ`, `3` for `ℓ = 2`
(odd squares are `≡ 1 mod 8`). In both cases `(ℓ − 1) v > 1`. -/
def logDepth (ℓ : ℕ) : ℕ := if ℓ = 2 then 3 else 1

/-- `Ξ` is the `ℓ`-adic logarithm of `R`, lying in the convergence disc `𝔇_ℓ` of `exp_ℓ` (paper, §2):
`(ℓ − 1) v > 1`, `‖Ξ‖ ≤ ℓ^{−v}`, and `exp_ℓ(kΞ) = R^k` for every `k ∈ ℕ`. -/
structure LogData (ℓ : ℕ) [Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ) : Prop where
  depth_gt : 1 < ((ℓ : ℝ) - 1) * v
  norm_le : ‖Ξ‖ ≤ (ℓ : ℝ) ^ (-(v : ℤ))
  exp_eq : ∀ k : ℕ,
    HasSum (fun n : ℕ => ((k : ℚ_[ℓ]) * Ξ) ^ n / (n.factorial : ℚ_[ℓ])) ((R : ℚ_[ℓ]) ^ k)

/-- **W1** (paper, §2): (i) the log series converges to `padicLogOne` on `‖x − 1‖ < 1`; (ii) on `1 + 𝔇_ℓ`
(`‖x − 1‖ ≤ ℓ^{−v}`, `(ℓ − 1)v > 1`), `‖log x‖ = ‖x − 1‖` and `Σ_n (k log x)ⁿ/n! = x^k` for every `k ∈ ℕ`;
(iii) `‖r^{N_ℓ} − 1‖ ≤ ℓ^{−logDepth ℓ}` for `ℓ ∤ num(r)·den(r)`. -/
def PadicBasicsStatement : Prop :=
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (x : ℚ_[ℓ]), ‖x - 1‖ < 1 →
      HasSum (fun n : ℕ => (-1 : ℚ_[ℓ]) ^ n * (x - 1) ^ (n + 1) / ((n : ℚ_[ℓ]) + 1))
        (padicLogOne ℓ x)) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (x : ℚ_[ℓ]) (v : ℕ), 1 < ((ℓ : ℝ) - 1) * v →
      ‖x - 1‖ ≤ (ℓ : ℝ) ^ (-(v : ℤ)) →
      ‖padicLogOne ℓ x‖ = ‖x - 1‖ ∧
        ∀ k : ℕ, HasSum (fun n : ℕ => ((k : ℚ_[ℓ]) * padicLogOne ℓ x) ^ n / (n.factorial : ℚ_[ℓ]))
          (x ^ k)) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℚ), ¬ (ℓ : ℤ) ∣ r.num → ¬ ℓ ∣ r.den →
      ‖(r : ℚ_[ℓ]) ^ logIndex ℓ - 1‖ ≤ (ℓ : ℝ) ^ (-(logDepth ℓ : ℤ)))

/-- **W1** (paper, Proposition 7.1(b)): sharpness follows from irrationality (Dirichlet's pigeonhole on
`{p ≡ q ξ_ℓ mod ℓⁿ}` with `|p|, |q| ≤ ℓ^{n/2}`, then division by `gcd`). -/
def SharpReductionStatement : Prop := StatementIrrational → StatementSharp

/-! ## The rational interpolation matrix -/

/-- The rational entry `[t^s u^b] (y (1+t))^h ∏ᵢ (cᵢ + Gᵢ(t) + uᵢ)^{aᵢ}` (the `ℚ`-version of the base library's
`OAIFormalLogAdapter.centeredEntry`, with the additive centre `cᵢ` given directly). -/
def ratEntry {m : ℕ} (y : ℚ) (c : Fin m → ℚ) (G : Fin m → Polynomial ℚ) (s : ℕ) (b : Fin m → ℕ)
    (h : ℕ) (a : Fin m → ℕ) : ℚ :=
  ((MvPolynomial.C ((Polynomial.C y * (1 + Polynomial.X)) ^ h) *
      ∏ i, (MvPolynomial.C (Polynomial.C (c i) + G i) + MvPolynomial.X i) ^ a i).coeff
    (InterpolationMatrix.exponentVector b)).coeff s

/-- The truncated logarithm `G = Σ_{1 ≤ n < T} (−1)^{n+1} tⁿ / n` over `ℚ`. -/
def truncLog (T : ℕ) : Polynomial ℚ := PowerSeries.trunc T (PowerSeries.log ℚ)

/-- The square minor of paper, §4 over `ℚ`, for arbitrary weights `w`, truncation orders `T`, base `R` and pairs
`(pᵢ, qᵢ)`: entry `[t^s u^β] (R^j (1+t))^h ∏ᵢ (j pᵢ/qᵢ + truncLog Tᵢ + uᵢ)^{αᵢ}` at row `ρ = (j, (s, β))` and column
`selection ρ' = (h, α)`. -/
def ratMinor {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) (R : ℚ)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H) :
    Matrix (InterpolationMatrix.Row K v0 θ w H) (InterpolationMatrix.Row K v0 θ w H) ℚ :=
  fun ρ σ => ratEntry (R ^ ρ.1.val) (fun i => (ρ.1.val : ℚ) * ((p i : ℚ) / (q i : ℚ)))
    (fun i => truncLog (T i)) (ρ.2.1 0) (fun i => ρ.2.1 i.succ)
    ((selection σ).1 0) (fun i => (selection σ).1 i.succ)

/-- **W1**: `ratMinor` is the base library's `centeredRationalMatrix` (entries cast to `ℂ`), at the determinant level.
For `w = MatrixArithmetic.logWeights q`, `T = MatrixArithmetic.truncationOrders q F v0` the right side is by definition
`(RationalLogArithmeticAssembly.centeredSelectedMinor K w0 v0 θ F H R.num R.den p q selection).det`, and for general
`w` it is `((RationalLogMatrixBridge.centeredMatrix K w0 v0 θ w H (fun j => (R.num/R.den)^j) (p/q) T).submatrix id
selection).det`. -/
def RatMinorBridgeStatement : Prop :=
  ∀ {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) (R : ℚ)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H),
    (((ratMinor K w0 v0 θ H w T R p q selection).det : ℚ) : ℂ) =
      (IrrationalityReview.OAIFormalLogAdapter.centeredRationalMatrix R.num (R.den : ℤ) p q T
        (fun ρ : InterpolationMatrix.Row K v0 θ w H => ρ.1.val) (fun ρ => ρ.2.1 0)
        (fun ρ i => ρ.2.1 i.succ) (fun σ => (selection σ).1 0)
        (fun σ i => (selection σ).1 i.succ)).det

/-- The mean row weight `w̄_H = Σ_ρ w·β_ρ / (M H)` for arbitrary weights (for `w = logWeights q` this is the base
library's `MatrixArithmetic.meanRowWeight K v0 θ q H`). -/
def rowWeightMean {m : ℕ} (K : ℕ) (v0 θ : ℝ) (w : Fin m → ℝ) (H : ℝ) : ℝ :=
  (∑ ρ : InterpolationMatrix.Row K v0 θ w H, ∑ i, (ρ.2.1 i.succ : ℝ) * w i) /
    ((Fintype.card (InterpolationMatrix.Row K v0 θ w H) : ℝ) * H)

/-- The `ℓ`-adic collision constant `c_ℓ = κ_ℓ / 2 = (v − 1/(ℓ−1)) log ℓ / 2` (paper, §4, (3.5)). -/
def padicCollisionConstant (ℓ v : ℕ) : ℝ := ((v : ℝ) - 1 / ((ℓ : ℝ) - 1)) * Real.log ℓ / 2

/-- **W2: paper, Proposition 4.1** (the `ℓ`-adic analytic bound (2.2)). For arbitrary positive weights `w`,
truncation orders `Tᵢ ≥ F wᵢ / v₀`, pairs with `ℓ ∤ qᵢ` and `|pᵢ − qᵢ Ξ|_ℓ ≤ e^{−t wᵢ}` (`n_i log ℓ ≥ t wᵢ`), and every
nonzero square minor of `ratMinor`:
`log|Δ_H|_ℓ / (M H) ≤ t/F + (v + 2/(ℓ−1)) log ℓ / v₀ + max(−c_ℓ η² M/(H N_A(H)) + c_ℓ/H, −t (A(1−η) − w̄_H))`,
with `M = #rows`, `N_A(H) = #{a : w·a ≤ A H}` and `c_ℓ = κ_ℓ/2`. -/
def PadicAnalyticStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] {m K : ℕ} {w0 v0 θ F H A η t : ℝ} {v : ℕ}
    (w : Fin m → ℝ) (T : Fin m → ℕ) (R : ℚ) (Ξ : ℚ_[ℓ]) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H),
    0 < w0 → 0 < v0 → 0 < θ → 0 < F → 0 < H → 0 < A → 0 < η → η < 1 → 0 ≤ t →
    (∀ i, 0 < w i) → (∀ i, F * w i ≤ (T i : ℝ) * v0) →
    LogData ℓ R Ξ v →
    (∀ i, ¬ ℓ ∣ q i) →
    (∀ i, ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * w i))) →
    (ratMinor K w0 v0 θ H w T R p q selection).det ≠ 0 →
    Real.log ‖(((ratMinor K w0 v0 θ H w T R p q selection).det : ℚ) : ℚ_[ℓ])‖ /
        ((Fintype.card (InterpolationMatrix.Row K v0 θ w H) : ℝ) * H) ≤
      t / F + ((v : ℝ) + 2 / ((ℓ : ℝ) - 1)) * Real.log ℓ / v0 +
        max (-(padicCollisionConstant ℓ v) * η ^ 2 *
              (Fintype.card (InterpolationMatrix.Row K v0 θ w H) : ℝ) /
              (H * ((realWeightedSimplex w (A * H)).card : ℝ)) + padicCollisionConstant ℓ v / H)
          (-(t * (A * (1 - η) - rowWeightMean K v0 θ w H)))

/-! ## The cleared integer matrix ([R] (3.1)) -/

/-- The common denominator `D_H = ∏ᵢ lcm(1, …, Tᵢ)^{⌊H/wᵢ⌋}` (for `w = logWeights q` this is the base library's
`MatrixArithmetic.denominator q T H`). -/
def clearingDenominator {m : ℕ} (w : Fin m → ℝ) (T : Fin m → ℕ) (H : ℝ) : ℕ :=
  ∏ i, Nat.lcmUpto (T i) ^ ⌊H / w i⌋₊

/-- The column scale `R₂^{(K−1)h} q^α` (`R₂ = den R`). -/
def ratColumnScale {m : ℕ} (K : ℕ) (R : ℚ) (q : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) : ℚ :=
  (R.den : ℚ) ^ ((K - 1) * h) * ∏ i, (q i : ℚ) ^ α i

/-- The row scale `q^β`. -/
def ratRowScale {m : ℕ} (q : Fin m → ℕ) (β : Fin m → ℕ) : ℚ := ∏ i, (q i : ℚ) ^ β i

/-- The cleared minor `M̃_H(ρ, σ) = D_H · R₂^{(K−1)h} q^α · q^{−β} · M_H(ρ, σ)` ([R] (3.1), paper, §6). -/
def clearedMinor {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) (R : ℚ)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H) :
    Matrix (InterpolationMatrix.Row K v0 θ w H) (InterpolationMatrix.Row K v0 θ w H) ℚ :=
  fun ρ σ => (clearingDenominator w T H : ℚ) *
    ratColumnScale K R q ((selection σ).1 0) (fun i => (selection σ).1 i.succ) /
      ratRowScale q (fun i => ρ.2.1 i.succ) * ratMinor K w0 v0 θ H w T R p q selection ρ σ

/-- **W3**: the cleared minor has integer entries, and its determinant is
`D_H^M · ∏_σ (column scale) / ∏_ρ (row scale) · det M_H` (paper, §6). -/
def ClearedIntegralityStatement : Prop :=
  ∀ {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) (R : ℚ)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H),
    0 < w0 → (∀ i, 0 < w i) → (∀ i, 0 < q i) →
    (∀ ρ σ, ∃ n : ℤ, clearedMinor K w0 v0 θ H w T R p q selection ρ σ = n) ∧
    (clearedMinor K w0 v0 θ H w T R p q selection).det =
      (clearingDenominator w T H : ℚ) ^ Fintype.card (InterpolationMatrix.Row K v0 θ w H) *
        (∏ σ : InterpolationMatrix.Row K v0 θ w H,
          ratColumnScale K R q ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) /
        (∏ ρ : InterpolationMatrix.Row K v0 θ w H, ratRowScale q (fun i => ρ.2.1 i.succ)) *
        (ratMinor K w0 v0 θ H w T R p q selection).det

/-! ## The two cores -/

/-- **W3: paper, §5** (`D = ∅`, `P = {ℓ}`; height weights, no window), for normalised `R` and pairs with
`ℓ ∤ b` (the only use of (C1)): `|a − bΞ|_ℓ > H(a, b)^{−2−ε}` for `H(a, b)` large. -/
def MprimeCoreStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ),
    0 < R → R ≠ 1 → ¬ (ℓ : ℤ) ∣ R.num → ¬ ℓ ∣ R.den → LogData ℓ R Ξ v →
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ a : ℤ, ∀ b : ℕ, 0 < b → ¬ ℓ ∣ b → (H₀ : ℤ) ≤ max |a| (b : ℤ) →
      ((max |a| (b : ℤ) : ℤ) : ℝ) ^ (-(2 + ε)) < ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖

/-- **W4: the paper Theorem M, §3** (`D = ∅`, `P = {ℓ}`; window `C`, `⌈log b⌉` weights), for normalised `R` and pairs
with `ℓ ∤ b`: `|log R − a/b| · |a − bΞ|_ℓ > b^{−2−ε}` for `b` large with `|a − b log R| ≤ C b`. -/
def MixedCoreStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ),
    0 < R → R ≠ 1 → ¬ (ℓ : ℤ) ∣ R.num → ¬ ℓ ∣ R.den → LogData ℓ R Ξ v →
    ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ a : ℤ, ∀ b : ℕ, Q ≤ b → ¬ ℓ ∣ b →
      |(a : ℝ) - (b : ℝ) * Real.log (R : ℝ)| ≤ C * b →
      (b : ℝ) ^ (-(2 + ε)) <
        |Real.log (R : ℝ) - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖

end

end RidoutPadic
