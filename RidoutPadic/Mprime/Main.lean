-- Parts adapted from r52367950-max/rational-log-irrationality (Apache-2.0), files RationalLogParameters.lean,
-- RationalLogMain.lean, RationalLogAsymptotic.lean; modified.
-- Parts adapted from telaviv/log-ridout-theorem (RidoutLog, Apache-2.0, same author), files RidoutLog/Param/Data.lean, RidoutLog/Param/Main.lean;
-- and telaviv/log-base-b-irrationality-exponent (MuBLog, Apache-2.0, same author), file MuBLog/Param/Data.lean; modified.
import RidoutPadic.Mprime.Core
import RationalLogMain
import MuBLog.Param.Data

/-!
# W3 (Mprime): `clearedIntegrality` and `mprimeCore_of` (paper, §5, `D = ∅`, `P = {ℓ}`)

* `clearedIntegrality`: `RidoutPadic/Mprime/Cleared.lean`.
* `mprimeCore_of`, following paper, §5 and §3.5:
  1. *Profiles.* A failure `‖a − bΞ‖ ≤ H(a,b)^{−2−ε}` with `H(a, b)` large gives
     `‖a − bΞ‖ ≤ e^{−s⌈log H(a,b)⌉}` with `s = 2 + min(ε,1)/2`; no compactness is needed (one coordinate,
     the gain branch only needs `t ≥ s`).
  2. *Parameters.* The base library's `FixedParameters s Λ c 1 log R̄` with `Λ = Λ_lcm + (v + 2/(ℓ−1)) log ℓ`
     (absorbing the jet cost of Prop. 2.1), `c = c_ℓ` (the `ℓ`-adic collision constant), `R0 = 1`,
     `logDen = log max(|R₁|, R₂)` (the `r̄₀`-cost of Lemma 4.4).
  3. *Pairs.* The **heights** `H(aᵢ, bᵢ)` are fed to `SelectedParameters` as its denominators (dummy
     numerators `0`), so its weights are the height weights `⌈log H(aᵢ, bᵢ)⌉`; the real pairs enter only through
     the centres `j aᵢ/bᵢ` and `ratMinor`. The weights also exceed the threshold making
     `Σ log(K + Tᵢ)/wᵢ` (Lemma 4.4) smaller than the slack between the margins and the gap.
  4. *Interpolation.* The base library's distinct-centre packet theorem with centres `R^j`, `j aᵢ/bᵢ`
     (arbitrary, possibly archimedeanly large), `nonzero_centered_minor_of_actual_packet_surjective`, and
     `bridge`.
  5. *Contradiction* at one large degree: `contradiction_at` (`RidoutPadic/Mprime/Core.lean`).
-/

open OAI.PiExponent Filter
open scoped Topology

namespace RidoutPadic.Mprime

noncomputable section

open scoped BigOperators

theorem clearedIntegrality : RidoutPadic.ClearedIntegralityStatement := by
  intro m K w0 v0 θ H w T R p q selection hw0 hw hq
  exact ⟨clearedMinor_entry_int K w0 v0 θ H w T R p q selection hw0 hw hq,
    clearedMinor_det K w0 v0 θ H w T R p q selection⟩

/-- `R̄ = max(|R₁|, R₂)`. -/
def Rbar (R : ℚ) : ℝ := max |(R.num : ℝ)| (R.den : ℝ)

theorem one_le_Rbar (R : ℚ) : 1 ≤ Rbar R :=
  le_trans (by exact_mod_cast R.den_pos) (le_max_right _ _)

theorem kappaL_nonneg (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (v : ℕ) : 0 ≤ kappaL ℓ v := by
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  unfold kappaL
  have : 0 ≤ 2 / ((ℓ : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have := Real.log_nonneg hℓ1.le
  positivity

theorem padicCollisionConstant_pos (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (v : ℕ)
    (hd : 1 < ((ℓ : ℝ) - 1) * v) : 0 < padicCollisionConstant ℓ v := by
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have hpos : 0 < (v : ℝ) - 1 / ((ℓ : ℝ) - 1) := by
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  unfold padicCollisionConstant
  have := Real.log_pos hℓ1
  positivity

/-! ## The weight threshold for the `X`-factor cost of Lemma 4.4 -/

theorem exists_log_margin (K : ℕ) (hK : 1 ≤ K) (F v0 δ : ℝ) (hF : 0 ≤ F) (hv0 : 0 < v0)
    (hδ : 0 < δ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ w : ℝ, X ≤ w → Real.log ((K : ℝ) + ⌈F * w / v0⌉₊) / w < δ := by
  set c₁ : ℝ := K + 1 + F / v0 with hc₁
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hFv : 0 ≤ F / v0 := div_nonneg hF hv0.le
  have hc₁1 : 1 ≤ c₁ := by linarith
  have hlim : Tendsto (fun w : ℝ => Real.log c₁ / w + Real.log w / w) atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ => Real.log c₁ / w) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun w : ℝ => Real.log w / w) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h1.add h2
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((hlim.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max X 1, le_max_right _ _, fun w hw => ?_⟩
  obtain ⟨hlt, hw1⟩ := hX w (le_trans (le_max_left _ _) hw)
  have hwpos : 0 < w := by linarith
  have hceil : (⌈F * w / v0⌉₊ : ℝ) ≤ F * w / v0 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hKw : (K : ℝ) * 1 ≤ K * w := mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg K)
  have hFw : F * w / v0 = F / v0 * w := by ring
  have harg : (K : ℝ) + ⌈F * w / v0⌉₊ ≤ c₁ * w := by
    rw [hc₁]
    nlinarith
  have hpos : 0 < (K : ℝ) + ⌈F * w / v0⌉₊ := by positivity
  have hlog : Real.log ((K : ℝ) + ⌈F * w / v0⌉₊) ≤ Real.log c₁ + Real.log w := by
    rw [← Real.log_mul (by linarith) hwpos.ne']
    exact Real.log_le_log hpos harg
  calc Real.log ((K : ℝ) + ⌈F * w / v0⌉₊) / w ≤ (Real.log c₁ + Real.log w) / w :=
        div_le_div_of_nonneg_right hlog hwpos.le
    _ = Real.log c₁ / w + Real.log w / w := add_div _ _ _
    _ < δ := hlt

/-! ## `log M / H → 0` -/

theorem tendsto_log_rowCount_div {m : ℕ} (K : ℕ) (hK : 0 < K) (v0 θ : ℚ) (q : Fin m → ℕ)
    (hv0 : 0 < v0) (hθ : 0 < θ) (hq : ∀ i, 2 ≤ q i) :
    Tendsto (fun H : ℝ => Real.log (MatrixCounting.rowCount K v0 θ q H) / H) atTop (𝓝 0) := by
  have hT := MatrixCounting.tendsto_rowCount_normalized K v0 θ q hv0 hθ hq
  set Lim := (K : ℝ) * (θ : ℝ) ^ m /
    (((m + 1).factorial : ℝ) * (v0 : ℝ) * ∏ i, MatrixArithmetic.logWeights q i) with hLim
  have hv0R : (0 : ℝ) < v0 := by exact_mod_cast hv0
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights q i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hrc1 : ∀ H : ℝ, 0 < H → 1 ≤ MatrixCounting.rowCount K v0 θ q H := by
    intro H hH
    unfold MatrixCounting.rowCount
    exact_mod_cast MatrixArithmetic.actual_row_card_pos hK hv0R hθR hH hw
  have hLim0 : 0 ≤ Lim := by
    apply ge_of_tendsto hT
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact div_nonneg (le_trans zero_le_one (hrc1 H hH)) (pow_nonneg hH.le _)
  have hev : ∀ᶠ H : ℝ in atTop, MatrixCounting.rowCount K v0 θ q H / H ^ (m + 1) < Lim + 1 :=
    hT.eventually (gt_mem_nhds (by linarith))
  have hupper : Tendsto (fun H : ℝ => Real.log (Lim + 1) / H + ((m : ℝ) + 1) * (Real.log H / H))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun H : ℝ => Real.log (Lim + 1) / H) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun w : ℝ => Real.log w / w) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h1.add (h2.const_mul ((m : ℝ) + 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact div_nonneg (Real.log_nonneg (hrc1 H hH)) hH.le
  · filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with H h1 hH
    have hH0 : 0 < H := by linarith
    have hpow : 0 < H ^ (m + 1) := pow_pos hH0 _
    have hrc : MatrixCounting.rowCount K v0 θ q H ≤ (Lim + 1) * H ^ (m + 1) := by
      rw [div_lt_iff₀ hpow] at h1
      exact h1.le
    have hlog : Real.log (MatrixCounting.rowCount K v0 θ q H) ≤
        Real.log (Lim + 1) + ((m : ℝ) + 1) * Real.log H := by
      have := Real.log_le_log (lt_of_lt_of_le zero_lt_one (hrc1 H hH0)) hrc
      rw [Real.log_mul (by linarith) hpow.ne', Real.log_pow] at this
      push_cast at this
      linarith
    calc Real.log (MatrixCounting.rowCount K v0 θ q H) / H
        ≤ (Real.log (Lim + 1) + ((m : ℝ) + 1) * Real.log H) / H :=
          div_le_div_of_nonneg_right hlog hH0.le
      _ = Real.log (Lim + 1) / H + ((m : ℝ) + 1) * (Real.log H / H) := by ring

/-! ## Interpolation at cofinally many degrees (arbitrary centres) -/

theorem cofinal_packets' {s Λ c R0 logDen : ℝ}
    (sel : RationalLogReview.Parameters.SelectedParameters (0 : ℝ) s Λ c R0 logDen)
    (R : ℚ) (hR : 0 < R) (hne : R ≠ 1) (cen : Fin sel.K → Fin sel.m → ℂ) (L : ℝ) :
    ∃ H : ℚ, L ≤ (H : ℝ) ∧
      Function.Surjective (DistinctMultiplicative.packetMapAt
        (RationalLogReview.GeometryParameters.sourceWeights sel)
        (RationalLogReview.GeometryParameters.targetWeights sel) H
        (fun j : Fin sel.K => (R : ℂ) ^ j.val) cen) := by
  have hA := DistinctMultiplicative.Degree.Weighted.eventual_interpolation_of_separated_weights
    (RationalLogReview.GeometryParameters.sourceWeights sel)
    (RationalLogReview.GeometryParameters.targetWeights sel)
    (RationalLogReview.GeometryParameters.sourceWeights_pos sel)
    (RationalLogReview.GeometryParameters.targetWeights_pos sel)
    sel.K sel.sigma (by exact_mod_cast sel.sigma_pos)
    (RationalLogReview.GeometryParameters.curve_volume sel)
    (RationalLogReview.GeometryParameters.curve_separated_weight_products sel)
    (RationalLogReview.GeometryParameters.curve_coordinate_ratio sel)
  obtain ⟨R', hR', _hW, _hV, hpacket⟩ := hA
  have hy := RationalLogReview.Main.complex_rational_power_centers R hR hne sel.K
  have hsurj := hpacket (fun j : Fin sel.K => (R : ℂ) ^ j.val) cen hy.1 hy.2
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (R' : ℝ)) atTop atTop :=
    Tendsto.atTop_mul_const (by exact_mod_cast hR') tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hlarge⟩ := (hsurj.and (hlim.eventually (eventually_ge_atTop L))).exists
  refine ⟨(n : ℚ) * (R' : ℚ), by simpa using hlarge, ?_⟩
  exact hn

/-! ## Parameter data -/

/-- The slack between the base library's margin `epsilon` and the gap `s(a − θ) − (1 − θ)`. -/
def slackOf {s Λ c R0 logDen : ℝ}
    (d : RationalLogReview.Parameters.FixedParameters s Λ c R0 logDen) : ℝ :=
  min (s * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) - (1 - d.base.theta) - d.epsilon)
    (1 / 2)

/-- The parameter data of paper, §5: fixed parameters, the selected heights (as the base library's
denominators), the actual pairs `(aₙ, bₙ)` with `ℓ ∤ bₙ`, and the `ℓ`-adic approximations at exponent `s`
in the height weight. -/
structure MData (ℓ : ℕ) [Fact ℓ.Prime] (Ξ : ℚ_[ℓ]) (s Λ c logDen : ℝ) where
  sel : RationalLogReview.Parameters.SelectedParameters (0 : ℝ) s Λ c 1 logDen
  a : ℕ → ℤ
  b : ℕ → ℕ
  b_pos : ∀ n, 0 < b n
  b_ndvd : ∀ n, ¬ ℓ ∣ b n
  height : ∀ n, ((sel.q n : ℕ) : ℤ) = max |a n| (b n : ℤ)
  approx : ∀ n, ‖(a n : ℚ_[ℓ]) - (b n : ℚ_[ℓ]) * Ξ‖ ≤
    Real.exp (-(s * (⌈Real.log (sel.q n)⌉₊ : ℝ)))
  extra : ∀ n, Real.log ((sel.K : ℝ) + ⌈sel.F0 * (⌈Real.log (sel.q n)⌉₊ : ℝ) / (sel.v0 : ℝ)⌉₊) /
    (⌈Real.log (sel.q n)⌉₊ : ℝ) < slackOf sel.toFixedParameters / sel.m

theorem exists_mData (ℓ : ℕ) [Fact ℓ.Prime] (Ξ : ℚ_[ℓ]) (s Λ c logDen : ℝ) (hs : 2 < s)
    (hΛ : 0 < Λ) (hc : 0 < c) (hlogDen : 0 ≤ logDen)
    (hbad : ∀ X : ℝ, ∃ a : ℤ, ∃ b H : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ (H : ℤ) = max |a| (b : ℤ) ∧ 2 ≤ H ∧
      X < Real.log H ∧
      ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(s * (⌈Real.log H⌉₊ : ℝ)))) :
    Nonempty (MData ℓ Ξ s Λ c logDen) := by
  classical
  obtain ⟨d⟩ := RationalLogReview.Parameters.exists_fixed_parameters s Λ c 1 logDen hs hΛ hc
    le_rfl hlogDen
  have hslack : 0 < slackOf d := lt_min (by linarith [d.epsilon_lt_gap]) (by norm_num)
  have hS : 0 ≤ RationalLogReview.Parameters.weightErrorCoefficient s d.base.theta 1 d.K :=
    RationalLogReview.Parameters.weightErrorCoefficient_nonneg s d.base.theta 1 d.K (by linarith)
      d.base.theta_pos le_rfl d.K_pos
  obtain ⟨X, hX, hXmargin⟩ := exists_uniform_weight_error_margin d.m Λ
    (RationalLogReview.Parameters.weightErrorCoefficient s d.base.theta 1 d.K) (d.epsilon / 3)
    hΛ hS (div_pos d.epsilon_pos (by norm_num))
  have hm : (0 : ℝ) < d.m := by exact_mod_cast d.m_pos
  obtain ⟨X', _hX'1, hX'⟩ := exists_log_margin d.K d.K_pos d.F0 d.v0 (slackOf d / d.m)
    d.F0_pos.le d.v0_pos (div_pos hslack hm)
  let Good : ℤ × ℕ → Prop := fun a => ∃ b : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ (a.2 : ℤ) = max |a.1| (b : ℤ) ∧
    ‖(a.1 : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(s * (⌈Real.log a.2⌉₊ : ℝ)))
  have hgood : ∀ X : ℝ, ∃ a : ℤ × ℕ, Good a ∧ 2 ≤ a.2 ∧ X < Real.log a.2 := by
    intro X
    obtain ⟨a, b, H, hb, hndvd, hH, h2, hXH, happ⟩ := hbad X
    exact ⟨(a, H), ⟨b, hb, hndvd, hH, happ⟩, h2, hXH⟩
  obtain ⟨p, q, w, hw0, hwlog, happ, hw1, hgrowth⟩ :=
    MuBLog.Param.exists_normalized_good Good hgood (max X X')
      (OAI.PiExponentApprox.weightSeparationFactor d.m
        (interpolationSeparationConstant d.m d.sigma) d.w0 d.v0 d.base.theta)
  obtain ⟨wstar, hwstarX, hwstarLower, hwstarAttained⟩ :=
    exists_minimum_weight d.m d.m_pos (fun i : Fin d.m => w (i.val + 1)) (max X X')
      (fun i => (happ i.val).2.2)
  have hwstar : 0 < wstar :=
    lt_of_lt_of_le zero_lt_one (le_trans hX (le_trans (le_max_left _ _) hwstarX.le))
  let sel : RationalLogReview.Parameters.SelectedParameters (0 : ℝ) s Λ c 1 logDen := {
    toFixedParameters := d, p := fun _ => 0, q := q, w := w, wstar := wstar,
    w_zero := hw0, w_log := hwlog,
    approximations := fun n => ⟨(happ n).2.1, by
      simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩,
    w_one_le := hw1, weight_growth := fun i hi _ => hgrowth i hi,
    wstar_pos := hwstar, wstar_lower := hwstarLower, wstar_attained := hwstarAttained,
    weight_margin := hXmargin wstar (fun i : Fin d.m => w (i.val + 1))
      (lt_of_le_of_lt (le_max_left _ _) hwstarX) hwstarLower }
  have hG : ∀ n, ∃ b : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ ((q n : ℕ) : ℤ) = max |p n| (b : ℤ) ∧
      ‖(p n : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(s * (⌈Real.log (q n)⌉₊ : ℝ))) :=
    fun n => (happ n).1
  choose b hb using hG
  exact ⟨{
    sel := sel, a := p, b := b,
    b_pos := fun n => (hb n).1, b_ndvd := fun n => (hb n).2.1,
    height := fun n => (hb n).2.2.1,
    approx := fun n => (hb n).2.2.2,
    extra := fun n => by
      have hXw : X' ≤ (⌈Real.log (q n)⌉₊ : ℝ) := by
        rw [← hwlog n]
        exact le_trans (le_max_right _ _) (happ n).2.2.le
      exact hX' _ hXw }⟩

/-! ## No data exist -/

theorem no_mData (analytic : RidoutPadic.PadicAnalyticStatement)
    (bridge : RidoutPadic.RatMinorBridgeStatement)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ) (hR : 0 < R) (hR1 : R ≠ 1)
    (hLog : LogData ℓ R Ξ v) {s : ℝ} (hs : 2 < s)
    (d : MData ℓ Ξ s (Arithmetic.lcmConstant + kappaL ℓ v) (padicCollisionConstant ℓ v)
      (Real.log (Rbar R))) : False := by
  classical
  have hK : 0 < d.sel.K := d.sel.K_pos
  have hw0 : (0 : ℝ) < (d.sel.w0 : ℝ) := d.sel.w0_pos
  have hv0 : (0 : ℝ) < (d.sel.v0 : ℝ) := d.sel.v0_pos
  have hθ : (0 : ℝ) < (d.sel.base.theta : ℝ) := d.sel.base.theta_pos
  have hθ1 : (d.sel.base.theta : ℝ) < 1 := d.sel.base.theta_lt_one
  have hA : (0 : ℝ) < (d.sel.base.A : ℝ) := d.sel.base.A_pos
  have hη := d.sel.base.eta_pos
  have hη1 := d.sel.base.eta_lt_one
  have hF := d.sel.F0_pos
  have hFθ : 2 < d.sel.F0 * (d.sel.base.theta : ℝ) := by
    have h := (div_lt_iff₀ hθ).mp d.sel.F0_large
    linarith
  have hm1 : (1 : ℝ) ≤ d.sel.m := by exact_mod_cast d.sel.m_pos
  have hFm : 1 ≤ d.sel.F0 * d.sel.m := by nlinarith
  have hκ := kappaL_nonneg ℓ v
  have hc := padicCollisionConstant_pos ℓ v hLog.depth_gt
  have hRbar := one_le_Rbar R
  let Hq : Fin d.sel.m → ℕ := fun i => d.sel.q i.val
  let p : Fin d.sel.m → ℤ := fun i => d.a i.val
  let q : Fin d.sel.m → ℕ := fun i => d.b i.val
  have hHq : ∀ i, 2 ≤ Hq i := fun i => (d.sel.approximations i.val).1
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights Hq i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hHq i)
  have hwl : ∀ i, MatrixArithmetic.logWeights Hq i = d.sel.w (i.val + 1) :=
    fun i => (d.sel.w_log i.val).symm
  have hws : ∀ i, d.sel.wstar ≤ MatrixArithmetic.logWeights Hq i := fun i => by
    rw [hwl]; exact d.sel.wstar_lower i
  -- the fixed error terms
  set E1 := Arithmetic.lcmConstant * d.sel.F0 * d.sel.m / (d.sel.v0 : ℝ) +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
    entryCost d.sel.K (d.sel.w0 : ℝ) d.sel.wstar (Rbar R) (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq d.sel.F0 (d.sel.v0 : ℝ)) with hE1
  set E2 := s / d.sel.F0 + kappaL ℓ v / (d.sel.v0 : ℝ) with hE2
  set slack := slackOf d.sel.toFixedParameters with hslack
  have hextra : ∑ i, Real.log ((d.sel.K : ℝ) +
      (MatrixArithmetic.truncationOrders Hq d.sel.F0 (d.sel.v0 : ℝ) i : ℝ)) /
        MatrixArithmetic.logWeights Hq i < slack := by
    have hne : (Finset.univ : Finset (Fin d.sel.m)).Nonempty :=
      ⟨⟨0, by have := d.sel.m_pos; omega⟩, Finset.mem_univ _⟩
    calc _ < ∑ _i : Fin d.sel.m, slack / d.sel.m :=
          Finset.sum_lt_sum_of_nonempty hne (fun i _ => d.extra i.val)
      _ = slack := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hE : E1 + E2 < d.sel.epsilon + slack := by
    have h1 := d.sel.initial_margin
    have h2 := d.sel.dimension_margin
    have h3 := d.sel.weight_margin
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKr : (1 : ℝ) ≤ d.sel.K := by exact_mod_cast d.sel.K_pos
    have hlogR := Real.log_nonneg hRbar
    -- the `v₀`-terms
    have hv : Arithmetic.lcmConstant * d.sel.F0 * d.sel.m / (d.sel.v0 : ℝ) +
        kappaL ℓ v / (d.sel.v0 : ℝ) ≤
        ((Arithmetic.lcmConstant + kappaL ℓ v) * d.sel.F0 * d.sel.m + 2 * Real.log 2) /
          (d.sel.v0 : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hv0.le
      nlinarith
    -- the `w₀`-terms
    have hw0t : (((d.sel.K : ℝ) - 1) * Real.log (Rbar R) + Real.log 2) / (d.sel.w0 : ℝ) ≤
        (1 * (d.sel.K : ℝ) + ((d.sel.K : ℝ) - 1) * Real.log (Rbar R)) / (d.sel.w0 : ℝ) := by
      apply div_le_div_of_nonneg_right _ hw0.le
      linarith
    -- the weight terms
    have hsum_eq : ∑ i, 1 / MatrixArithmetic.logWeights Hq i =
        ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [hwl]
    have hsum0 : 0 ≤ ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) :=
      Finset.sum_nonneg fun i _ => div_nonneg zero_le_one
        (le_trans zero_le_one (d.sel.w_one_le _))
    have hwt : Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i ≤
        (Arithmetic.lcmConstant + kappaL ℓ v) * ∑ i : Fin d.sel.m, 1 / d.sel.w (i.val + 1) := by
      rw [hsum_eq]
      nlinarith
    have hwec : Real.log 2 / d.sel.wstar ≤
        RationalLogReview.Parameters.weightErrorCoefficient s d.sel.base.theta 1 d.sel.K /
          d.sel.wstar := by
      apply div_le_div_of_nonneg_right _ d.sel.wstar_pos.le
      unfold RationalLogReview.Parameters.weightErrorCoefficient
      have h4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      have h5 : 0 ≤ Real.log (2 * (d.sel.K : ℝ)) := Real.log_nonneg (by linarith)
      have h6 : 0 ≤ Real.log (2 * 1 * (d.sel.K : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    rw [hE1, hE2]
    unfold entryCost
    linarith
  have hgapE : E1 + E2 < s * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
      (1 - d.sel.base.theta) := by
    have : slack ≤ s * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
        (1 - d.sel.base.theta) - d.sel.epsilon := min_le_left _ _
    linarith
  have hE1lt : 1 + E1 + E2 < 2 := by
    have : slack ≤ 1 / 2 := min_le_right _ _
    have := d.sel.epsilon_le_half
    linarith
  -- asymptotics in `H`
  have hcolT := MatrixCounting.tendsto_collisionRatio d.sel.K d.sel.v0 d.sel.base.theta d.sel.base.A
    Hq (by exact_mod_cast hv0) (by exact_mod_cast hθ) (by exact_mod_cast hA) hHq
    (padicCollisionConstant ℓ v) d.sel.base.eta
  have hcollim : 2 < padicCollisionConstant ℓ v * d.sel.base.eta ^ 2 * (d.sel.K : ℝ) *
      (d.sel.base.theta : ℝ) ^ d.sel.m /
      (((d.sel.m : ℝ) + 1) * (d.sel.v0 : ℝ) * (d.sel.base.A : ℝ) ^ d.sel.m) := by
    have h := d.sel.collision_margin
    calc (2 : ℝ) < _ := h
      _ = _ := by ring
  have hρT : Tendsto (fun H : ℝ => Real.log (MatrixCounting.rowCount d.sel.K d.sel.v0
      d.sel.base.theta Hq H) / H + padicCollisionConstant ℓ v / H) atTop (𝓝 0) := by
    have h1 := tendsto_log_rowCount_div d.sel.K hK d.sel.v0 d.sel.base.theta Hq
      (by exact_mod_cast hv0) (by exact_mod_cast hθ) hHq
    have h2 : Tendsto (fun H : ℝ => padicCollisionConstant ℓ v / H) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.add h2
  have ev1 : ∀ᶠ H : ℝ in atTop, E1 + E2 + Real.log (MatrixCounting.rowCount d.sel.K d.sel.v0
      d.sel.base.theta Hq H) / H + padicCollisionConstant ℓ v / H <
      s * ((d.sel.base.A : ℝ) * (1 - d.sel.base.eta) - d.sel.base.theta) -
        (1 - d.sel.base.theta) := by
    have h := (tendsto_const_nhds (x := E1 + E2)).add hρT
    rw [add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds hgapE)] with H hH
    linarith
  have ev2 : ∀ᶠ H : ℝ in atTop, 1 + E1 + E2 + Real.log (MatrixCounting.rowCount d.sel.K d.sel.v0
      d.sel.base.theta Hq H) / H + padicCollisionConstant ℓ v / H <
      padicCollisionConstant ℓ v * d.sel.base.eta ^ 2 *
        MatrixCounting.rowCount d.sel.K d.sel.v0 d.sel.base.theta Hq H /
        (H * MatrixCounting.lowIndexCount d.sel.base.A Hq H) := by
    have h := hcolT.sub ((tendsto_const_nhds (x := 1 + E1 + E2)).add hρT)
    rw [add_zero] at h
    have h' := h.eventually (lt_mem_nhds (sub_pos.mpr (by linarith : 1 + E1 + E2 < _)))
    filter_upwards [h'] with H hH
    linarith
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ev1.and ev2)
  -- interpolation at a large degree
  let cen : Fin d.sel.K → Fin d.sel.m → ℂ := fun j i => (j.val : ℂ) * ((p i : ℂ) / (q i : ℂ))
  obtain ⟨H, hLH, hpacket⟩ := cofinal_packets' d.sel R hR hR1 cen (max L 1)
  have hHr : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right L 1).trans hLH)
  obtain ⟨hev1, hev2⟩ := hL H ((le_max_left L 1).trans hLH)
  set W := RationalLogReview.GeometryParameters.sourceWeights d.sel with hW
  set V := RationalLogReview.GeometryParameters.targetWeights d.sel with hV
  have hVpos : ∀ i, 0 < V i := RationalLogReview.GeometryParameters.targetWeights_pos d.sel
  have hsource : ∀ i, (W i : ℝ) = InterpolationMatrix.columnWeights (d.sel.w0 : ℝ)
      (MatrixArithmetic.logWeights Hq) i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hW, InterpolationMatrix.columnWeights]
    · rw [hW, RationalLogReview.GeometryParameters.sourceWeights_succ, d.sel.cast_rationalWeight,
        InterpolationMatrix.columnWeights, Fin.cases_succ, hwl]
  have hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights (d.sel.v0 : ℝ)
      (d.sel.base.theta : ℝ) (MatrixArithmetic.logWeights Hq) i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hV, InterpolationMatrix.rowWeights]
    · rw [hV, RationalLogReview.GeometryParameters.targetWeights_succ, Rat.cast_div,
        d.sel.cast_rationalWeight, InterpolationMatrix.rowWeights, Fin.cases_succ, hwl]
  have hT := IrrationalityReview.RationalLogMatrixBridge.truncationOrders_satisfy_packet_weight
    Hq hHq d.sel.F0 (d.sel.v0 : ℝ) (d.sel.base.theta : ℝ) hv0 hθ (by linarith) V hrow
  set y : Fin d.sel.K → ℂ := fun j => ((R.num : ℂ) / ((R.den : ℤ) : ℂ)) ^ j.val with hy
  have hyR : (fun j : Fin d.sel.K => (R : ℂ) ^ j.val) = y := by
    funext j
    rw [hy, Rat.cast_def, Int.cast_natCast]
  rw [hyR] at hpacket
  obtain ⟨selection, _hinj, hdetC⟩ :=
    IrrationalityReview.RationalLogMatrixBridge.nonzero_centered_minor_of_actual_packet_surjective
      d.sel.K (d.sel.w0 : ℝ) (d.sel.v0 : ℝ) (d.sel.base.theta : ℝ) (MatrixArithmetic.logWeights Hq)
      H hw0 hw W V hVpos hsource hrow y (fun i => (p i : ℂ) / (q i : ℂ))
      (MatrixArithmetic.truncationOrders Hq d.sel.F0 (d.sel.v0 : ℝ)) hT hpacket
  have hbr := bridge d.sel.K (d.sel.w0 : ℝ) (d.sel.v0 : ℝ) (d.sel.base.theta : ℝ) (H : ℝ)
    (MatrixArithmetic.logWeights Hq) (MatrixArithmetic.truncationOrders Hq d.sel.F0 (d.sel.v0 : ℝ))
    R p q selection
  have hdet : (ratMinor d.sel.K (d.sel.w0 : ℝ) (d.sel.v0 : ℝ) (d.sel.base.theta : ℝ) (H : ℝ)
      (MatrixArithmetic.logWeights Hq) (MatrixArithmetic.truncationOrders Hq d.sel.F0 (d.sel.v0 : ℝ))
      R p q selection).det ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hbr
    exact hdetC hbr.symm
  -- the remaining hypotheses of `contradiction_at`
  have hp : ∀ i, |(p i : ℝ)| ≤ Hq i := by
    intro i
    have h := d.height i.val
    have : |p i| ≤ (Hq i : ℤ) := by rw [h]; exact le_max_left _ _
    exact_mod_cast this
  have hqH : ∀ i, (q i : ℝ) ≤ Hq i := by
    intro i
    have h := d.height i.val
    have : (q i : ℤ) ≤ (Hq i : ℤ) := by rw [h]; exact le_max_right _ _
    exact_mod_cast this
  exact contradiction_at analytic ℓ R Ξ v hLog hK (d.sel.w0 : ℝ) (d.sel.v0 : ℝ)
    (d.sel.base.theta : ℝ) d.sel.F0 (d.sel.base.A : ℝ) d.sel.base.eta s (H : ℝ) d.sel.wstar (Rbar R)
    Hq p q hw0 hv0 hθ hF hHr hA hη hη1 (by linarith) hHq hp hqH (fun i => d.b_pos i.val)
    (fun i => d.b_ndvd i.val) (fun i => d.approx i.val) d.sel.wstar_pos hws
    (le_max_left _ _) (le_max_right _ _) selection hdet hev1 hev2

/-! ## The targets -/

theorem mprimeCore_of (analytic : RidoutPadic.PadicAnalyticStatement)
    (bridge : RidoutPadic.RatMinorBridgeStatement) (cleared : RidoutPadic.ClearedIntegralityStatement) :
    RidoutPadic.MprimeCoreStatement := by
  intro ℓ hℓ R Ξ v hR hR1 _hnum _hden hLog ε hε
  have _hcl : RidoutPadic.ClearedIntegralityStatement := cleared
  by_contra hcon
  push Not at hcon
  set ε' := min ε 1 with hε'_def
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'ε : ε' ≤ ε := min_le_left _ _
  set s := 2 + ε' / 2 with hs_def
  have hs : 2 < s := by linarith
  have hbad : ∀ X : ℝ, ∃ a : ℤ, ∃ b H : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ (H : ℤ) = max |a| (b : ℤ) ∧ 2 ≤ H ∧
      X < Real.log H ∧
      ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(s * (⌈Real.log H⌉₊ : ℝ))) := by
    intro X
    set Y := max X (2 * s / ε') with hY
    obtain ⟨a, b, hb, hndvd, hH₀, happ⟩ := hcon (⌈Real.exp Y⌉₊ + 2)
    have hmax0 : 0 ≤ max |a| (b : ℤ) := le_trans (abs_nonneg a) (le_max_left _ _)
    set Hn := (max |a| (b : ℤ)).toNat with hHn_def
    have hHn : (Hn : ℤ) = max |a| (b : ℤ) := Int.toNat_of_nonneg hmax0
    have hge : ⌈Real.exp Y⌉₊ + 2 ≤ Hn := by
      have h := hH₀
      rw [← hHn] at h
      exact_mod_cast h
    have hHnR : Real.exp Y < (Hn : ℝ) := by
      have h1 : Real.exp Y ≤ (⌈Real.exp Y⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈Real.exp Y⌉₊ + 2 : ℕ) : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hge
      push_cast at h2
      linarith
    have hHpos : (0 : ℝ) < Hn := lt_trans (Real.exp_pos Y) hHnR
    have hlogY : Y < Real.log Hn := (Real.lt_log_iff_exp_lt hHpos).mpr hHnR
    refine ⟨a, b, Hn, hb, hndvd, hHn, by omega, lt_of_le_of_lt (le_max_left _ _) hlogY, ?_⟩
    have hcastH : (((max |a| (b : ℤ) : ℤ) : ℝ)) = (Hn : ℝ) := by
      rw [← hHn]; rfl
    rw [hcastH] at happ
    refine happ.trans ?_
    rw [Real.rpow_def_of_pos hHpos]
    apply Real.exp_le_exp.mpr
    set x := Real.log Hn with hx
    have hx2 : 2 * s / ε' ≤ x := le_trans (le_max_right _ _) hlogY.le
    have hx0 : 0 ≤ x := le_trans (by positivity) hx2
    have hsx : s ≤ ε' / 2 * x := by
      rw [div_le_iff₀ hε'] at hx2
      linarith
    have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
    have hs0 : 0 < s := by linarith
    nlinarith
  have hΛ : 0 < Arithmetic.lcmConstant + kappaL ℓ v :=
    add_pos_of_pos_of_nonneg Arithmetic.lcmConstant_pos (kappaL_nonneg ℓ v)
  obtain ⟨d⟩ := exists_mData ℓ Ξ s (Arithmetic.lcmConstant + kappaL ℓ v)
    (padicCollisionConstant ℓ v) (Real.log (Rbar R)) hs hΛ
    (padicCollisionConstant_pos ℓ v hLog.depth_gt) (Real.log_nonneg (one_le_Rbar R)) hbad
  exact no_mData analytic bridge ℓ R Ξ v hR hR1 hLog hs d

end

end RidoutPadic.Mprime
