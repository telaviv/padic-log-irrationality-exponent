-- Adapted from telaviv/log-ridout-theorem (RidoutLog, Apache-2.0, same author), files RidoutLog/Param/Data.lean and
-- RidoutLog/Param/Main.lean (`RData`, `exists_rData`, `RData.toAnalytic`, `cofinal_packets`,
-- `RData.error_sum_lt_epsilon`, `no_rData`); modified.
-- Those files are in turn adapted from YinkaiYu/pi-ridout-theorem (Apache-2.0) and
-- r52367950-max/rational-log-irrationality (Apache-2.0), files MixedEndpoint.lean, RationalLogParameters.lean,
-- RationalLogMain.lean, RationalLogAsymptotic.lean; modified.
import RidoutPadic.Assembly.Arith
import RidoutLog.Param.Main

/-!
# The mixed machine (paper, §§5–7`D = ∅`, `P = {ℓ}`)

Data: an archimedean exponent `ν ≥ 0` and an `ℓ`-adic exponent `t ≥ 0` with `ν + t = s` (`s > 2`), and cofinally
many pairs `(p, q)` with `ℓ ∤ q`, `|log R − p/q| ≤ q^{−ν}` and `|p − qΞ|_ℓ ≤ e^{−t ⌈log q⌉}`.

* Parameters: the base library's fixed parameters at exponent `s`, with the `lcm` constant `Λ` inflated by the
  `ℓ`-adic cost `(v + 2/(ℓ−1)) log ℓ` so that the dimension margin also absorbs the `ℓ`-adic error `E_ℓ`; the
  truncation error `(ν + t)/F = s/F` is the base library's initial margin.
* Places: the archimedean analytic bound of the base library (exponent `ν`), the `ℓ`-adic analytic bound
  (`PadicAnalyticStatement`, exponent `t`), and the arithmetic lower bound with the `ℓ`-adic correction
  (`padic_arithmetic_lower_bound`, from `ClearedIntegralityStatement` and the product formula).
* Contradiction (§3.6): three cases (archimedean collision, `ℓ`-adic collision, both gains).
-/

set_option autoImplicit false

namespace RidoutPadic.Assembly

open Filter OAI.PiExponent RationalLogReview
open scoped Topology

noncomputable section

/-- The `ℓ`-adic cost constant `(v + 2/(ℓ−1)) log ℓ` of `E_ℓ` (paper, §4). -/
def padicCost (ℓ v : ℕ) : ℝ := ((v : ℝ) + 2 / ((ℓ : ℝ) - 1)) * Real.log ℓ

theorem padicCost_nonneg (ℓ v : ℕ) [hℓ : Fact ℓ.Prime] : 0 ≤ padicCost ℓ v := by
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  unfold padicCost
  apply mul_nonneg
  · have : 0 ≤ 2 / ((ℓ : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    positivity
  · exact Real.log_nonneg (by linarith)

/-- The inflated `lcm` constant. -/
def machineLambda (ℓ v : ℕ) : ℝ := Arithmetic.lcmConstant + padicCost ℓ v

theorem machineLambda_pos (ℓ v : ℕ) [Fact ℓ.Prime] : 0 < machineLambda ℓ v :=
  add_pos_of_pos_of_nonneg Arithmetic.lcmConstant_pos (padicCost_nonneg ℓ v)

/-- The archimedean collision constant `(log 2)/4` is at most the `ℓ`-adic one `κ_ℓ/2`. -/
theorem collisionConstant_le_padic (ℓ v : ℕ) [hℓ : Fact ℓ.Prime]
    (hv : 1 < ((ℓ : ℝ) - 1) * v) :
    Analytic.collisionConstant ≤ padicCollisionConstant ℓ v := by
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
    linarith
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv0
  have hhalf : (1 : ℝ) / 2 ≤ (v : ℝ) - 1 / ((ℓ : ℝ) - 1) := by
    rcases eq_or_ne ℓ 2 with h | h
    · subst h
      norm_num at hv ⊢
      have : (2 : ℝ) ≤ v := by
        have : 1 < v := by exact_mod_cast hv
        exact_mod_cast this
      linarith
    · have h3 : (3 : ℝ) ≤ ℓ := by
        have : 3 ≤ ℓ := by
          have := hℓ.out.two_le
          omega
        exact_mod_cast this
      have : 1 / ((ℓ : ℝ) - 1) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  have hlog : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Analytic.collisionConstant padicCollisionConstant
  nlinarith

/-- Parameter data for the mixed machine. -/
structure PData (ℓ : ℕ) [Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (s nu t Lambda c : ℝ) where
  /-- Fixed parameters at exponent `s` and selected denominators (dummy numerators `0`). -/
  sel : Parameters.SelectedParameters (0 : ℝ) s Lambda c
    (Parameters.baseRadius R) (Parameters.denominatorHeight R)
  /-- The actual numerators. -/
  p : ℕ → ℤ
  approximations : ∀ n, |Real.log (R : ℝ) - (p n : ℝ) / sel.q n| ≤ (sel.q n : ℝ) ^ (-nu)
  padic : ∀ n, ‖(p n : ℚ_[ℓ]) - (sel.q n : ℚ_[ℓ]) * Ξ‖ ≤
    Real.exp (-(t * (⌈Real.log (sel.q n)⌉₊ : ℝ)))
  not_dvd : ∀ n, ¬ ℓ ∣ sel.q n

theorem exists_pData (ℓ : ℕ) [Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (s nu t Lambda c : ℝ)
    (hs : 0 < s) (hLambda : 0 < Lambda)
    (d : Parameters.FixedParameters s Lambda c
      (Parameters.baseRadius R) (Parameters.denominatorHeight R))
    (hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
      |Real.log (R : ℝ) - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) ∧
      ‖(p : ℚ_[ℓ]) - (q : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * (⌈Real.log q⌉₊ : ℝ))) ∧ ¬ ℓ ∣ q) :
    Nonempty (PData ℓ R Ξ s nu t Lambda c) := by
  classical
  have hR0 := (Parameters.baseRadius_bounds R).1
  have hS : 0 ≤ Parameters.weightErrorCoefficient s d.base.theta
      (Parameters.baseRadius R) d.K :=
    Parameters.weightErrorCoefficient_nonneg s d.base.theta _ d.K hs
      d.base.theta_pos hR0 d.K_pos
  obtain ⟨X, hX, hXmargin⟩ := exists_uniform_weight_error_margin d.m Lambda
    (Parameters.weightErrorCoefficient s d.base.theta (Parameters.baseRadius R) d.K)
    (d.epsilon / 3) hLambda hS (div_pos d.epsilon_pos (by norm_num))
  let Good : ℤ × ℕ → Prop := fun a =>
    |Real.log (R : ℝ) - (a.1 : ℝ) / a.2| ≤ (a.2 : ℝ) ^ (-nu) ∧
      ‖(a.1 : ℚ_[ℓ]) - (a.2 : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * (⌈Real.log a.2⌉₊ : ℝ))) ∧
      ¬ ℓ ∣ a.2
  have hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2 := by
    intro X
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp X)
    obtain ⟨p, q, hq, happrox, hpad, hdvd⟩ := hbad (max 2 N)
    have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
    have hNq : N ≤ q := le_trans (le_max_right _ _) hq
    have hexp : Real.exp X < (q : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNq)
    have hlog : X < Real.log q := by
      simpa using Real.log_lt_log (Real.exp_pos X) hexp
    exact ⟨(p, q), ⟨happrox, hpad, hdvd⟩, hq2, hlog⟩
  obtain ⟨p, q, w, hw0, hwlog, happ, hw1, hgrowth⟩ :=
    MuBLog.Param.exists_normalized_good Good hgood X
      (OAI.PiExponentApprox.weightSeparationFactor d.m
        (interpolationSeparationConstant d.m d.sigma) d.w0 d.v0 d.base.theta)
  obtain ⟨wstar, hwstarX, hwstarLower, hwstarAttained⟩ :=
    exists_minimum_weight d.m d.m_pos (fun i : Fin d.m => w (i.val + 1)) X
      (fun i => (happ i.val).2.2)
  have hwstar : 0 < wstar := lt_of_lt_of_le zero_lt_one (le_trans hX hwstarX.le)
  let sel : Parameters.SelectedParameters (0 : ℝ) s Lambda c
      (Parameters.baseRadius R) (Parameters.denominatorHeight R) := {
    toFixedParameters := d, p := fun _ => 0, q := q, w := w, wstar := wstar,
    w_zero := hw0, w_log := hwlog,
    approximations := fun n => ⟨(happ n).2.1, by
      simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩,
    w_one_le := hw1, weight_growth := fun i hi _ => hgrowth i hi,
    wstar_pos := hwstar, wstar_lower := hwstarLower, wstar_attained := hwstarAttained,
    weight_margin := hXmargin wstar (fun i : Fin d.m => w (i.val + 1))
      hwstarX hwstarLower }
  exact ⟨{
    sel := sel
    p := p
    approximations := fun n => (happ n).1.1
    padic := fun n => (happ n).1.2.1
    not_dvd := fun n => (happ n).1.2.2 }⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : ℚ} {Ξ : ℚ_[ℓ]} {s nu t Lambda c : ℝ}

/-- The base library's analytic data at exponent `ν`. -/
def PData.toAnalytic (hR : 0 < R) (d : PData ℓ R Ξ s nu t Lambda c) :
    Analytic.Data nu := {
  r := R, r_pos := hR, m := d.sel.m, K := d.sel.K, K_pos := d.sel.K_pos,
  w0 := d.sel.w0, v0 := d.sel.v0, theta := d.sel.base.theta, A := d.sel.base.A,
  w0_pos := d.sel.w0_pos, v0_pos := d.sel.v0_pos, theta_pos := d.sel.base.theta_pos,
  A_pos := d.sel.base.A_pos, eta := d.sel.base.eta, eta_pos := d.sel.base.eta_pos,
  F0 := d.sel.F0, F0_pos := d.sel.F0_pos, wstar := d.sel.wstar, wstar_pos := d.sel.wstar_pos,
  R0 := Parameters.baseRadius R,
  R0_pos := lt_of_lt_of_le zero_lt_one (Parameters.baseRadius_bounds R).1,
  p := fun i => d.p i.val, q := fun i => d.sel.q i.val,
  q_two_le := fun i => (d.sel.approximations i.val).1,
  approximations := fun i => d.approximations i.val,
  wstar_lower := by
    intro i
    change d.sel.wstar ≤ (⌈Real.log (d.sel.q i.val)⌉₊ : ℝ)
    rw [← d.sel.w_log i.val]
    exact d.sel.wstar_lower i,
  radius_budget := by
    rw [Complex.norm_real]
    exact (Parameters.baseRadius_bounds R).2.le
}

/-- Interpolation at cofinally many degrees, with the centres `R ^ j` and `j p_i / q_i`. -/
theorem PData.cofinal_packets (hR : 0 < R) (hne : R ≠ 1) (d : PData ℓ R Ξ s nu t Lambda c)
    (L : ℝ) :
    ∃ H : ℚ, L ≤ (H : ℝ) ∧
      Function.Surjective (DistinctMultiplicative.packetMapAt
        (Analytic.sourceWeights (d.toAnalytic hR)) (Analytic.targetWeights (d.toAnalytic hR)) H
        (fun j : Fin d.sel.K => (R : ℂ) ^ j.val)
        (fun j : Fin d.sel.K => fun i =>
          (j.val : ℂ) * ((d.p i.val : ℂ) / (d.sel.q i.val : ℂ)))) := by
  have hA := DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights
    (GeometryParameters.sourceWeights d.sel) (GeometryParameters.targetWeights d.sel)
    (GeometryParameters.sourceWeights_pos d.sel) (GeometryParameters.targetWeights_pos d.sel)
    d.sel.K d.sel.sigma (by exact_mod_cast d.sel.sigma_pos)
    (GeometryParameters.curve_volume d.sel)
    (GeometryParameters.curve_separated_weight_products d.sel)
    (GeometryParameters.curve_coordinate_ratio d.sel)
  obtain ⟨R', hR', _hW, _hV, hpacket⟩ := hA
  have hy := Main.complex_rational_power_centers R hR hne d.sel.K
  have hsurj := hpacket (fun j : Fin d.sel.K => (R : ℂ) ^ j.val)
    (fun j : Fin d.sel.K => fun i => (j.val : ℂ) * ((d.p i.val : ℂ) / (d.sel.q i.val : ℂ)))
    hy.1 hy.2
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (R' : ℝ)) atTop atTop :=
    Tendsto.atTop_mul_const (by exact_mod_cast hR') tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hlarge⟩ := (hsurj.and (hlim.eventually (eventually_ge_atTop L))).exists
  refine ⟨(n : ℚ) * (R' : ℚ), by simpa using hlarge, ?_⟩
  exact hn

/-- The error budget: arithmetic + archimedean analytic + `ℓ`-adic errors stay below `epsilon`. -/
theorem PData.error_sum_lt_epsilon (hR : 0 < R) {v : ℕ} (ht0 : 0 ≤ t)
    (hsum : nu + t = s)
    (d : PData ℓ R Ξ s nu t (machineLambda ℓ v) c) :
    RidoutLog.Param.arithErrorOf (d.toAnalytic hR) + Analytic.analyticError (d.toAnalytic hR) +
        (t / d.sel.F0 + padicCost ℓ v / (d.sel.v0 : ℝ)) < d.sel.epsilon := by
  have hK : ((d.sel.K - 1 : ℕ) : ℝ) = (d.sel.K : ℝ) - 1 := by
    rw [Nat.cast_sub d.sel.K_pos, Nat.cast_one]
  have hsumw : (∑ i, 1 / MatrixArithmetic.logWeights (d.toAnalytic hR).q i) =
      ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [d.sel.w_log i.val]
    rfl
  have hnus : nu ≤ s := by linarith
  have heq : RidoutLog.Param.arithErrorOf (d.toAnalytic hR) +
      Analytic.analyticError (d.toAnalytic hR) +
        (t / d.sel.F0 + padicCost ℓ v / (d.sel.v0 : ℝ)) =
      (nu + t) / d.sel.F0 +
      ((Arithmetic.lcmConstant * d.sel.F0 * (d.sel.m : ℝ) + 2 * Real.log 2 + padicCost ℓ v) /
          (d.sel.v0 : ℝ) +
        (Parameters.baseRadius R * (d.sel.K : ℝ) +
          ((d.sel.K : ℝ) - 1) * Parameters.denominatorHeight R) / (d.sel.w0 : ℝ)) +
      (Arithmetic.lcmConstant * (∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1)) +
        ((d.sel.base.theta : ℝ) + Real.log 4 + Real.log (2 * (d.sel.K : ℝ)) + nu +
          Real.log (2 * Parameters.baseRadius R * (d.sel.K : ℝ))) / d.sel.wstar) := by
    unfold RidoutLog.Param.arithErrorOf Analytic.analyticError Analytic.translationError
      Analytic.holomorphicError Parameters.denominatorHeight
    rw [hsumw]
    dsimp only [PData.toAnalytic]
    rw [hK, Int.cast_natCast, mul_assoc 2 (Parameters.baseRadius R)]
    ring
  have h1 := d.sel.initial_margin
  have h2 := d.sel.dimension_margin
  have h3 := d.sel.weight_margin
  have hF := d.sel.F0_pos
  have hw := d.sel.wstar_pos
  have hv := d.sel.v0_pos
  have hθ1 : (d.sel.base.theta : ℝ) < 1 := d.sel.base.theta_lt_one
  have hθ0 : (0 : ℝ) < d.sel.base.theta := d.sel.base.theta_pos
  have hF2 : 2 < d.sel.F0 := by
    have h := d.sel.F0_large
    have : (2 : ℝ) < 2 / (d.sel.base.theta : ℝ) := by
      rw [lt_div_iff₀ hθ0]
      linarith
    linarith
  have hm1 : (1 : ℝ) ≤ d.sel.m := by exact_mod_cast d.sel.m_pos
  have hPc := padicCost_nonneg ℓ v
  have hcostle : padicCost ℓ v ≤ padicCost ℓ v * d.sel.F0 * (d.sel.m : ℝ) := by
    have : (1 : ℝ) ≤ d.sel.F0 * d.sel.m := by nlinarith
    nlinarith
  have hdim : (Arithmetic.lcmConstant * d.sel.F0 * (d.sel.m : ℝ) + 2 * Real.log 2 + padicCost ℓ v) /
      (d.sel.v0 : ℝ) ≤ (machineLambda ℓ v * d.sel.F0 * (d.sel.m : ℝ) + 2 * Real.log 2) /
      (d.sel.v0 : ℝ) := by
    apply div_le_div_of_nonneg_right _ hv.le
    unfold machineLambda
    nlinarith
  have hsumnn : 0 ≤ ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) :=
    Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one
      (le_trans zero_le_one (d.sel.w_one_le _)))
  have hwm : Arithmetic.lcmConstant * (∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1)) ≤
      machineLambda ℓ v * (∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1)) := by
    apply mul_le_mul_of_nonneg_right _ hsumnn
    unfold machineLambda
    linarith
  have hcoef : ((d.sel.base.theta : ℝ) + Real.log 4 + Real.log (2 * (d.sel.K : ℝ)) + nu +
          Real.log (2 * Parameters.baseRadius R * (d.sel.K : ℝ))) / d.sel.wstar ≤
      Parameters.weightErrorCoefficient s d.sel.base.theta
        (Parameters.baseRadius R) d.sel.K / d.sel.wstar := by
    apply div_le_div_of_nonneg_right _ hw.le
    unfold Parameters.weightErrorCoefficient
    linarith
  rw [heq, hsum]
  linarith

/-- The pure-real three-case contradiction of paper, §6. -/
theorem three_way_contradiction {s ν t θ x a col colℓ κ E₁ E₂ E₃ V₁ V₂ : ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (hsum : ν + t = s) (hs : 1 ≤ s)
    (hx0 : 0 ≤ x) (hxθ : x ≤ θ) (hθa : θ ≤ a)
    (hcol : 0 ≤ col) (hcolℓ : col ≤ colℓ) (hκ : 0 ≤ κ)
    (hgap : E₁ + E₂ + E₃ < s * a - (s - 1) * θ - 1)
    (hcollision : E₁ + E₂ + E₃ + κ < col - 1)
    (hl : -(1 - x) - E₁ ≤ V₁ + V₂)
    (hu₁ : V₁ ≤ E₂ + max (-col) (-ν * (a - x)))
    (hu₂ : V₂ ≤ E₃ + max (-colℓ + κ) (-(t * (a - x)))) : False := by
  have hax : 0 ≤ a - x := by linarith
  have hg1 : -ν * (a - x) ≤ 0 := by nlinarith
  have hg2 : -(t * (a - x)) ≤ 0 := by nlinarith
  rcases le_total (-col) (-ν * (a - x)) with h1 | h1
  · rw [max_eq_right h1] at hu₁
    rcases le_total (-colℓ + κ) (-(t * (a - x))) with h2 | h2
    · rw [max_eq_right h2] at hu₂
      -- both gains
      have hs1 : 0 ≤ s - 1 := by linarith
      have hmul : (s - 1) * x ≤ (s - 1) * θ := mul_le_mul_of_nonneg_left hxθ hs1
      have : -(1 - x) - E₁ ≤ E₂ + E₃ - (ν + t) * (a - x) := by nlinarith
      rw [hsum] at this
      nlinarith
    · rw [max_eq_left h2] at hu₂
      -- `ℓ`-adic collision
      linarith
  · rw [max_eq_left h1] at hu₁
    -- archimedean collision
    have : max (-colℓ + κ) (-(t * (a - x))) ≤ κ := max_le (by linarith) (by linarith)
    linarith

/-- **No machine data exist** (paper, §6). -/
theorem no_pData (analytic : PadicAnalyticStatement) (bridge : RatMinorBridgeStatement)
    (cleared : ClearedIntegralityStatement) {v : ℕ}
    (hR : 0 < R) (hne : R ≠ 1) (hden : ¬ ℓ ∣ R.den) (hlog : LogData ℓ R Ξ v)
    (hnu0 : 0 ≤ nu) (ht0 : 0 ≤ t) (hsum : nu + t = s) (hs2 : 2 < s)
    (d : PData ℓ R Ξ s nu t (machineLambda ℓ v) Analytic.collisionConstant) : False := by
  classical
  let a := d.toAnalytic hR
  let x := (a.A : ℝ) * (1 - a.eta)
  have hθ1 : (a.theta : ℝ) < 1 := d.sel.base.theta_lt_one
  have hθ0 : (0 : ℝ) < a.theta := a.theta_pos
  have heta1 : a.eta < 1 := d.sel.base.eta_lt_one
  let E : ℝ := RidoutLog.Param.arithErrorOf a + Analytic.analyticError a +
    (t / a.F0 + padicCost ℓ v / (a.v0 : ℝ))
  have hEε : E < d.sel.epsilon := d.error_sum_lt_epsilon hR ht0 hsum
  have hεgap := d.sel.epsilon_lt_gap
  have hε0 := d.sel.epsilon_pos
  have hgapE : E < s * x - (s - 1) * a.theta - 1 := by
    have : s * x - (s - 1) * a.theta - 1 =
        s * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
          (1 - d.sel.base.theta) := by
      simp only [x, a, PData.toAnalytic]
      ring
    rw [this]
    linarith
  have hθx : (a.theta : ℝ) ≤ x := by
    have h1 : 0 < s * (x - a.theta) - (1 - a.theta) := by
      have : s * (x - a.theta) - (1 - a.theta) = s * x - (s - 1) * a.theta - 1 := by ring
      have hE0 : 0 ≤ E := by
        have h1 := d.sel.F0_pos
        have h2 := d.sel.v0_pos
        have h3 := padicCost_nonneg ℓ v
        have harith : 0 ≤ RidoutLog.Param.arithErrorOf a := by
          unfold RidoutLog.Param.arithErrorOf
          have : 0 ≤ ∑ i, 1 / MatrixArithmetic.logWeights a.q i :=
            Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one
              (MatrixArithmetic.ceil_log_weight_pos (a.q_two_le i)).le)
          have hlc := Arithmetic.lcmConstant_pos
          have hden : 0 ≤ Real.log (((a.r.den : ℤ) : ℝ)) := by
            apply Real.log_nonneg
            exact_mod_cast a.r.pos
          have hw0 := a.w0_pos
          have hws := a.wstar_pos
          have hF := a.F0_pos
          have hv := a.v0_pos
          positivity
        have hanal : 0 ≤ Analytic.analyticError a := by
          unfold Analytic.analyticError Analytic.translationError Analytic.holomorphicError
          have hK1 : (1 : ℝ) ≤ a.K := by exact_mod_cast a.K_pos
          have hR0 : 1 ≤ a.R0 := (Parameters.baseRadius_bounds R).1
          have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hl2K : 0 ≤ Real.log (2 * (a.K : ℝ)) := Real.log_nonneg (by linarith)
          have hl2RK : 0 ≤ Real.log (2 * (a.R0 * a.K)) := Real.log_nonneg (by nlinarith)
          have hw0 := a.w0_pos
          have hws := a.wstar_pos
          have hF := a.F0_pos
          have hv := a.v0_pos
          positivity
        have : 0 ≤ t / a.F0 + padicCost ℓ v / (a.v0 : ℝ) := by
          have hF := a.F0_pos
          have hv := a.v0_pos
          positivity
        simp only [E]
        linarith
      linarith
    nlinarith
  have hE : E < 1 / 2 := lt_of_lt_of_le hEε d.sel.epsilon_le_half
  have hlim2 : 2 < Analytic.collisionLimit a := d.sel.collision_margin
  let κ := padicCollisionConstant ℓ v
  have hκ0 : 0 ≤ κ := by
    have h1 := collisionConstant_le_padic ℓ v hlog.depth_gt
    have h2 := Analytic.collisionConstant_pos
    linarith
  have hκlim : Tendsto (fun H : ℝ => κ / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsumlim : Tendsto (fun H : ℝ => E + Analytic.analyticRemainder a H) atTop (𝓝 (E + 0)) :=
    tendsto_const_nhds.add (Analytic.tendsto_analyticRemainder a)
  have hsmall : ∀ᶠ H : ℝ in atTop,
      E + Analytic.analyticRemainder a H < s * x - (s - 1) * a.theta - 1 :=
    hsumlim.eventually (Iio_mem_nhds (by simpa using hgapE))
  have hdiff : Tendsto (fun H : ℝ => Analytic.collisionRate a H -
      (1 + (E + Analytic.analyticRemainder a H) + κ / H)) atTop
      (𝓝 (Analytic.collisionLimit a - (1 + (E + 0) + 0))) :=
    (Analytic.tendsto_collisionRate a).sub ((tendsto_const_nhds.add hsumlim).add hκlim)
  have hlarge : ∀ᶠ H : ℝ in atTop, 0 < Analytic.collisionRate a H -
      (1 + (E + Analytic.analyticRemainder a H) + κ / H) :=
    hdiff.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hsmall.and hlarge)
  obtain ⟨H, hLH, hpacket⟩ := d.cofinal_packets hR hne (max L 1)
  have hHL : L ≤ (H : ℝ) := (le_max_left _ _).trans hLH
  have hH1 : (1 : ℝ) ≤ H := (le_max_right _ _).trans hLH
  have hHr : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH1
  obtain ⟨hsm, hlg⟩ := hL H hHL
  -- a nonzero minor at degree `H`
  have hFtheta : 1 ≤ a.F0 * (a.theta : ℝ) := by
    change 1 ≤ d.sel.F0 * (d.sel.base.theta : ℝ)
    have hf := (div_lt_iff₀ d.sel.base.theta_pos).mp d.sel.F0_large
    linarith
  have hT := IrrationalityReview.RationalLogMatrixBridge.truncationOrders_satisfy_packet_weight
    a.q a.q_two_le a.F0 a.v0 a.theta
    a.v0_pos a.theta_pos hFtheta (Analytic.targetWeights a)
    (Analytic.targetWeights_cast a)
  obtain ⟨selection, _hinj, hdet⟩ :=
    IrrationalityReview.RationalLogMatrixBridge.rationalBase_nonzero_centeredSelectedMinor
      a.K a.w0 a.v0 a.theta a.F0 H a.r.num (a.r.den : ℤ)
      a.p a.q a.w0_pos a.q_two_le
      (Analytic.sourceWeights a) (Analytic.targetWeights a)
      (Analytic.targetWeights_pos a) (Analytic.sourceWeights_cast a)
      (Analytic.targetWeights_cast a) hT
      (by simpa only [a, PData.toAnalytic, Rat.cast_def, Int.cast_natCast] using hpacket)
  -- the rational minor
  set Δ : ℚ := (ratMinor a.K a.w0 a.v0 a.theta H (MatrixArithmetic.logWeights a.q)
    (MatrixArithmetic.truncationOrders a.q a.F0 a.v0) R a.p a.q selection).det with hΔ
  have hbr : ((Δ : ℚ) : ℂ) =
      (IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
        a.K a.w0 a.v0 a.theta a.F0 (H : ℝ) a.r.num (a.r.den : ℤ) a.p a.q selection).det :=
    bridge a.K a.w0 a.v0 a.theta H (MatrixArithmetic.logWeights a.q)
      (MatrixArithmetic.truncationOrders a.q a.F0 a.v0) R a.p a.q selection
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    apply hdet
    rw [← hbr, h0, Rat.cast_zero]
  have hnormΔ : ‖(IrrationalityReview.RationalLogArithmeticAssembly.centeredSelectedMinor
        a.K a.w0 a.v0 a.theta a.F0 (H : ℝ) a.r.num (a.r.den : ℤ) a.p a.q selection).det‖ =
      |((Δ : ℚ) : ℝ)| := by
    rw [← hbr, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  -- archimedean analytic upper bound
  have hdet' : (Analytic.actualMinor a (H : ℝ) selection).det ≠ 0 := by
    rw [Analytic.actualMinor_eq_centeredSelectedMinor a (H : ℝ) selection]
    exact hdet
  have hu := Analytic.actual_minor_analytic_bound a hnu0 hHr selection hdet'
  rw [Analytic.actualMinor_eq_centeredSelectedMinor a (H : ℝ) selection, hnormΔ] at hu
  have hmean := Analytic.actualMean_bounds a (H : ℝ) hHr
  -- `ℓ`-adic analytic upper bound
  have hwpos : ∀ i, 0 < MatrixArithmetic.logWeights a.q i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (a.q_two_le i)
  have hTF : ∀ i, a.F0 * MatrixArithmetic.logWeights a.q i ≤
      (MatrixArithmetic.truncationOrders a.q a.F0 a.v0 i : ℝ) * (a.v0 : ℝ) := by
    intro i
    apply (div_le_iff₀ a.v0_pos).mp
    exact Nat.le_ceil _
  have hpad : ∀ i, ‖(a.p i : ℚ_[ℓ]) - (a.q i : ℚ_[ℓ]) * Ξ‖ ≤
      Real.exp (-(t * MatrixArithmetic.logWeights a.q i)) := fun i => d.padic i.val
  have hℓ := analytic ℓ (MatrixArithmetic.logWeights a.q)
    (MatrixArithmetic.truncationOrders a.q a.F0 a.v0) R Ξ a.p a.q selection
    a.w0_pos a.v0_pos a.theta_pos a.F0_pos hHr a.A_pos a.eta_pos heta1 ht0 hwpos hTF hlog
    (fun i => d.not_dvd i.val) hpad hΔ0
  -- arithmetic lower bound with the `ℓ`-adic correction
  have hlo := padic_arithmetic_lower_bound ℓ cleared R a.p a.q a.q_two_le
    (fun i => d.not_dvd i.val) hden (Nat.zero_lt_of_lt a.K_pos) a.w0_pos a.v0_pos a.theta_pos
    a.F0_pos.le hHr a.wstar_pos a.wstar_lower selection hΔ0
  -- assemble
  set M : ℝ := (Fintype.card (InterpolationMatrix.Row a.K a.v0 a.theta
    (MatrixArithmetic.logWeights a.q) H) : ℝ) with hM
  set N : ℝ := ((realWeightedSimplex (MatrixArithmetic.logWeights a.q) ((a.A : ℝ) * H)).card : ℝ)
    with hN
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hcolrate : Analytic.collisionRate a H =
      Analytic.collisionConstant * a.eta ^ 2 * M / (H * N) := rfl
  have hcol0 : 0 ≤ Analytic.collisionRate a H := by
    rw [hcolrate]
    have := Analytic.collisionConstant_pos
    positivity
  have hcolℓ : Analytic.collisionRate a H ≤ κ * a.eta ^ 2 * M / (H * N) := by
    rw [hcolrate]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 := collisionConstant_le_padic ℓ v hlog.depth_gt
    have : 0 ≤ a.eta ^ 2 * M := by positivity
    nlinarith
  have hmeanEq : rowWeightMean a.K a.v0 a.theta (MatrixArithmetic.logWeights a.q) H =
      Analytic.actualMean a H := rfl
  have hcostEq : ((v : ℝ) + 2 / ((ℓ : ℝ) - 1)) * Real.log ℓ / (a.v0 : ℝ) =
      padicCost ℓ v / (a.v0 : ℝ) := rfl
  rw [hmeanEq, hcostEq] at hℓ
  have hlo' : -(1 - Analytic.actualMean a H) - RidoutLog.Param.arithErrorOf a ≤
      Real.log |((Δ : ℚ) : ℝ)| / (M * H) + Real.log ‖((Δ : ℚ) : ℚ_[ℓ])‖ / (M * H) := by
    rw [← add_div]
    convert hlo using 2 <;> rfl
  have hu' : Real.log |((Δ : ℚ) : ℝ)| / (M * H) ≤
      (Analytic.analyticError a + Analytic.analyticRemainder a H) +
        max (-Analytic.collisionRate a H) (-nu * (x - Analytic.actualMean a H)) := by
    have := hu
    simp only [Analytic.actualRowCount] at this
    linarith
  have hℓ' : Real.log ‖((Δ : ℚ) : ℚ_[ℓ])‖ / (M * H) ≤
      (t / a.F0 + padicCost ℓ v / (a.v0 : ℝ)) +
        max (-(κ * a.eta ^ 2 * M / (H * N)) + κ / H) (-(t * (x - Analytic.actualMean a H))) := by
    have heq : -(padicCollisionConstant ℓ v) * a.eta ^ 2 * M / (H * N) + padicCollisionConstant ℓ v / H
        = -(κ * a.eta ^ 2 * M / (H * N)) + κ / H := by
      simp only [κ]
      ring
    have := hℓ
    rw [heq] at this
    linarith
  exact three_way_contradiction (s := s) (ν := nu) (t := t) (θ := a.theta) (x := Analytic.actualMean a H)
    (a := x) (col := Analytic.collisionRate a H) (colℓ := κ * a.eta ^ 2 * M / (H * N)) (κ := κ / H)
    (E₁ := RidoutLog.Param.arithErrorOf a)
    (E₂ := Analytic.analyticError a + Analytic.analyticRemainder a H)
    (E₃ := t / a.F0 + padicCost ℓ v / (a.v0 : ℝ))
    hnu0 ht0 hsum (by linarith) hmean.1 hmean.2 hθx hcol0 hcolℓ (div_nonneg hκ0 hHr.le)
    (by simp only [E] at hsm; linarith) (by simp only [E] at hlg; linarith) hlo' hu' hℓ'

end

end RidoutPadic.Assembly
