-- Adapted from r52367950-max/rational-log-irrationality (Apache-2.0), file RationalLogArithmeticAssembly.lean
-- (`centeredSelectedMinor_arithmetic_lower_bound`); modified.
import RidoutPadic.Interface
import RationalLogArithmeticAssembly

/-!
# The arithmetic lower bound with an `ℓ`-adic correction (paper, §6, §3.4)

For the rational minor `Δ = det ratMinor` (weights `⌈log qᵢ⌉`, truncation orders of the base library), the cleared
matrix of [R] (3.1) is an integer matrix (`ClearedIntegralityStatement`), so its determinant `N ≠ 0` satisfies the
product formula `1 ≤ |N| · |N|_ℓ`. All scales are `ℓ`-adic units or integers (`ℓ ∤ R.den`, `ℓ ∤ qᵢ`), so
`|N|_ℓ ≤ |Δ|_ℓ`; and the archimedean clearing costs are those of the base library. Result:

  `−(1 − w̄_H) − E_ar ≤ (log |Δ| + log |Δ|_ℓ) / (M H)`.
-/

open scoped BigOperators
open OAI.PiExponent

namespace RidoutPadic.Assembly

noncomputable section

/-- Product formula for one prime: `1 ≤ |n| · |n|_ℓ` for a nonzero integer `n`. -/
theorem one_le_abs_mul_padicNorm (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℤ) (hn : n ≠ 0) :
    1 ≤ |(n : ℝ)| * ‖(n : ℚ_[ℓ])‖ := by
  set e := n.natAbs.factorization ℓ
  set c := n.natAbs / ℓ ^ e
  have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hdec : n.natAbs = ℓ ^ e * c := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hc : ¬ ℓ ∣ c := Nat.not_dvd_ordCompl hℓ.out hna
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdec
    exact hna hdec
  have hnorm : ‖(n : ℚ_[ℓ])‖ = (ℓ : ℝ) ^ (-(e : ℤ)) := by
    have h1 : ‖(n : ℚ_[ℓ])‖ = ‖((n.natAbs : ℕ) : ℚ_[ℓ])‖ := (norm_natAbs n).symm
    rw [h1, hdec, Nat.cast_mul, Nat.cast_pow, norm_mul, Padic.norm_p_pow]
    have hc1 : ‖(c : ℚ_[ℓ])‖ = 1 :=
      (Padic.norm_natCast_eq_one_iff).mpr ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr hc)
    rw [hc1, mul_one]
  have habs : |(n : ℝ)| = (ℓ : ℝ) ^ e * c := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hdec, Nat.cast_mul, Nat.cast_pow]
  rw [habs, hnorm]
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.out.pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc0
  rw [zpow_neg, zpow_natCast]
  have hpe : (0 : ℝ) < (ℓ : ℝ) ^ e := pow_pos hℓpos e
  calc (1 : ℝ) ≤ c := hc1
    _ = (ℓ : ℝ) ^ e * c * ((ℓ : ℝ) ^ e)⁻¹ := by field_simp

theorem padicNorm_natCast_eq_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {n : ℕ} (hn : ¬ ℓ ∣ n) :
    ‖(n : ℚ_[ℓ])‖ = 1 :=
  (Padic.norm_natCast_eq_one_iff).mpr ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr hn)

theorem not_dvd_prod_pow {ℓ : ℕ} (hℓ : ℓ.Prime) {m : ℕ} (q : Fin m → ℕ) (hq : ∀ i, ¬ ℓ ∣ q i)
    (a : Fin m → ℕ) : ¬ ℓ ∣ ∏ i, q i ^ a i := by
  intro h
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hℓ.prime _).mp h
  exact hq i (hℓ.dvd_of_dvd_pow hi)

theorem ratColumnScale_eq_natCast {m : ℕ} (K : ℕ) (R : ℚ) (q : Fin m → ℕ) (h : ℕ)
    (α : Fin m → ℕ) :
    ratColumnScale K R q h α = ((R.den ^ ((K - 1) * h) * ∏ i, q i ^ α i : ℕ) : ℚ) := by
  unfold ratColumnScale
  push_cast
  rfl

theorem ratRowScale_eq_natCast {m : ℕ} (q : Fin m → ℕ) (β : Fin m → ℕ) :
    ratRowScale q β = ((∏ i, q i ^ β i : ℕ) : ℚ) := by
  unfold ratRowScale
  push_cast
  rfl

theorem ratColumnScale_real {m : ℕ} (K : ℕ) (R : ℚ) (q : Fin m → ℕ) (h : ℕ)
    (α : Fin m → ℕ) :
    ((ratColumnScale K R q h α : ℚ) : ℝ) =
      IrrationalityReview.OAIFormalLogAdapter.baseColumnScale (R.den : ℤ) K h q α := by
  unfold ratColumnScale IrrationalityReview.OAIFormalLogAdapter.baseColumnScale
    MatrixArithmetic.columnScale
  push_cast
  rfl

theorem ratRowScale_real {m : ℕ} (q : Fin m → ℕ) (β : Fin m → ℕ) :
    ((ratRowScale q β : ℚ) : ℝ) = MatrixArithmetic.columnScale q β := by
  unfold ratRowScale MatrixArithmetic.columnScale
  push_cast
  rfl

theorem clearingDenominator_real {m : ℕ} (q : Fin m → ℕ) (T : Fin m → ℕ) (H : ℝ) :
    ((clearingDenominator (MatrixArithmetic.logWeights q) T H : ℕ) : ℝ) =
      MatrixArithmetic.denominator q T H := by
  unfold clearingDenominator MatrixArithmetic.denominator
  push_cast
  rfl

/-- The clearing identity with the product formula at `ℓ`:
`−M log D_H − (column costs) + (row costs) ≤ log |Δ| + log |Δ|_ℓ`. -/
theorem padic_clearing_bound (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (cleared : ClearedIntegralityStatement) {m K : ℕ} {w0 v0 θ F H : ℝ}
    (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hℓq : ∀ i, ¬ ℓ ∣ q i)
    (hℓR : ¬ ℓ ∣ R.den) (hw0 : 0 < w0)
    (selection : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H →
      InterpolationMatrix.Column w0 (MatrixArithmetic.logWeights q) H)
    (hdet : (ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
      (MatrixArithmetic.truncationOrders q F v0) R p q selection).det ≠ 0) :
    -(Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H) : ℝ) *
      Real.log (MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H) -
      MatrixArithmetic.columnCost q selection -
      IrrationalityReview.RationalLogArithmeticAssembly.baseCost (R.den : ℤ) q selection +
        MatrixArithmetic.rowCost K v0 θ q H ≤
      Real.log |(((ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
          (MatrixArithmetic.truncationOrders q F v0) R p q selection).det : ℚ) : ℝ)| +
        Real.log ‖(((ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
          (MatrixArithmetic.truncationOrders q F v0) R p q selection).det : ℚ) : ℚ_[ℓ])‖ := by
  classical
  let J := InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H
  set Δ := (ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q) (MatrixArithmetic.truncationOrders q F v0) R p q selection).det with hΔ
  set Mt := clearedMinor K w0 v0 θ H (MatrixArithmetic.logWeights q) (MatrixArithmetic.truncationOrders q F v0) R p q selection with hMt
  set D := clearingDenominator (MatrixArithmetic.logWeights q) (MatrixArithmetic.truncationOrders q F v0) H with hD_def
  set col : J → ℚ := fun σ => ratColumnScale K R q ((selection σ).1 0)
    (fun i => (selection σ).1 i.succ) with hcol_def
  set row : J → ℚ := fun ρ => ratRowScale q (fun i => ρ.2.1 i.succ) with hrow_def
  have hqpos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  have hwpos : ∀ i, 0 < MatrixArithmetic.logWeights q i := fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)
  obtain ⟨hint, hform⟩ := cleared K w0 v0 θ H (MatrixArithmetic.logWeights q) (MatrixArithmetic.truncationOrders q F v0) R p q selection hw0 hwpos hqpos
  change (∀ ρ σ, ∃ n : ℤ, Mt ρ σ = n) at hint
  change Mt.det = (D : ℚ) ^ Fintype.card J * (∏ σ : J, col σ) / (∏ ρ : J, row ρ) * Δ at hform
  -- positivity of the scales
  have hD0 : 0 < D := Finset.prod_pos (fun i _ => pow_pos
    (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero (MatrixArithmetic.truncationOrders q F v0 i))) _)
  have hcolpos : ∀ σ, 0 < col σ := by
    intro σ
    simp only [hcol_def, ratColumnScale_eq_natCast]
    exact_mod_cast Nat.mul_pos (pow_pos R.pos _) (Finset.prod_pos (fun i _ => pow_pos (hqpos i) _))
  have hrowpos : ∀ ρ, 0 < row ρ := by
    intro ρ
    simp only [hrow_def, ratRowScale_eq_natCast]
    exact_mod_cast Finset.prod_pos (fun i _ => pow_pos (hqpos i) _)
  have hcolprod : 0 < ∏ σ : J, col σ := Finset.prod_pos (fun σ _ => hcolpos σ)
  have hrowprod : 0 < ∏ ρ : J, row ρ := Finset.prod_pos (fun ρ _ => hrowpos ρ)
  -- the integer determinant
  let Mz : Matrix J J ℤ := fun ρ σ => Classical.choose (hint ρ σ)
  have hMz : Mt = (Int.castRingHom ℚ).mapMatrix Mz := by
    ext ρ σ
    exact Classical.choose_spec (hint ρ σ)
  have hdetz : Mt.det = ((Mz.det : ℤ) : ℚ) := by
    rw [hMz, ← RingHom.map_det]
    rfl
  set n := Mz.det
  have hMt0 : Mt.det ≠ 0 := by
    rw [hform]
    apply mul_ne_zero _ hdet
    apply div_ne_zero _ hrowprod.ne'
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hD0.ne')) hcolprod.ne'
  have hn0 : n ≠ 0 := by
    intro h0
    apply hMt0
    rw [hdetz, h0, Int.cast_zero]
  have hprod := one_le_abs_mul_padicNorm ℓ n hn0
  -- the `ℓ`-adic norm of the cleared determinant
  have hcolnorm : ∀ σ, ‖((col σ : ℚ) : ℚ_[ℓ])‖ = 1 := by
    intro σ
    simp only [hcol_def, ratColumnScale_eq_natCast, Rat.cast_natCast]
    apply padicNorm_natCast_eq_one
    intro hdvd
    rcases (Nat.Prime.dvd_mul hℓ.out).mp hdvd with h1 | h1
    · exact hℓR (hℓ.out.dvd_of_dvd_pow h1)
    · exact not_dvd_prod_pow hℓ.out q hℓq _ h1
  have hrownorm : ∀ ρ, ‖((row ρ : ℚ) : ℚ_[ℓ])‖ = 1 := by
    intro ρ
    simp only [hrow_def, ratRowScale_eq_natCast, Rat.cast_natCast]
    exact padicNorm_natCast_eq_one (not_dvd_prod_pow hℓ.out q hℓq _)
  have hDnorm : ‖((D : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
    rw [Rat.cast_natCast]
    exact_mod_cast Padic.norm_int_le_one (p := ℓ) (D : ℤ)
  have hpadic : ‖(n : ℚ_[ℓ])‖ ≤ ‖((Δ : ℚ) : ℚ_[ℓ])‖ := by
    have h1 : (n : ℚ_[ℓ]) = ((Mt.det : ℚ) : ℚ_[ℓ]) := by
      rw [hdetz, Rat.cast_intCast]
    rw [h1, hform]
    push_cast
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_prod, norm_prod]
    rw [Finset.prod_eq_one (fun σ _ => hcolnorm σ), Finset.prod_eq_one (fun ρ _ => hrownorm ρ)]
    rw [div_one, mul_one]
    have h2 : ‖((D : ℚ) : ℚ_[ℓ])‖ ^ Fintype.card J ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hDnorm
    have h3 : ‖((D : ℚ) : ℚ_[ℓ])‖ = ‖((D : ℕ) : ℚ_[ℓ])‖ := by rw [Rat.cast_natCast]
    rw [← h3]
    calc ‖((D : ℚ) : ℚ_[ℓ])‖ ^ Fintype.card J * ‖((Δ : ℚ) : ℚ_[ℓ])‖ ≤
        1 * ‖((Δ : ℚ) : ℚ_[ℓ])‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := one_mul _
  -- the real absolute value of the cleared determinant
  have hnreal : (n : ℝ) = ((Mt.det : ℚ) : ℝ) := by rw [hdetz, Rat.cast_intCast]
  have hΔ0 : (0 : ℝ) < |((Δ : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hdet)
  have hΔℓ0 : (0 : ℝ) < ‖((Δ : ℚ) : ℚ_[ℓ])‖ := norm_pos_iff.mpr (by exact_mod_cast hdet)
  have hlogsum : 0 ≤ Real.log |(n : ℝ)| + Real.log ‖((Δ : ℚ) : ℚ_[ℓ])‖ := by
    have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn0)
    rw [← Real.log_mul hpos.ne' hΔℓ0.ne']
    apply Real.log_nonneg
    calc (1 : ℝ) ≤ |(n : ℝ)| * ‖(n : ℚ_[ℓ])‖ := hprod
      _ ≤ |(n : ℝ)| * ‖((Δ : ℚ) : ℚ_[ℓ])‖ := mul_le_mul_of_nonneg_left hpadic (abs_nonneg _)
  have hDreal : ((D : ℚ) : ℝ) = MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H := by
    rw [Rat.cast_natCast]
    exact clearingDenominator_real q _ H
  have hDpos : 0 < MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H := MatrixArithmetic.denominator_pos _ _ _
  have hcolreal : ∀ σ : J, Real.log ((col σ : ℚ) : ℝ) =
      (((K - 1) * (selection σ).1 0 : ℕ) : ℝ) * Real.log (((R.den : ℤ) : ℝ)) +
        ∑ i, ((selection σ).1 i.succ : ℝ) * Real.log (q i) := by
    intro σ
    simp only [hcol_def]
    rw [ratColumnScale_real]
    exact IrrationalityReview.RationalLogArithmeticAssembly.log_baseColumnScale _ K _ q
      (by exact_mod_cast R.pos) hqpos _
  have hrowreal : ∀ ρ : J, Real.log ((row ρ : ℚ) : ℝ) =
      ∑ i, (ρ.2.1 i.succ : ℝ) * Real.log (q i) := by
    intro ρ
    simp only [hrow_def]
    rw [ratRowScale_real]
    exact MatrixArithmetic.log_columnScale hqpos _
  have hlogMt : Real.log |(n : ℝ)| =
      (Fintype.card J : ℝ) * Real.log (MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H) +
        (IrrationalityReview.RationalLogArithmeticAssembly.baseCost (R.den : ℤ) q selection +
          MatrixArithmetic.columnCost q selection) -
        MatrixArithmetic.rowCost K v0 θ q H + Real.log |((Δ : ℚ) : ℝ)| := by
    rw [hnreal, hform]
    push_cast
    have hcolp : (0 : ℝ) < ∏ σ : J, ((col σ : ℚ) : ℝ) :=
      Finset.prod_pos (fun σ _ => by exact_mod_cast hcolpos σ)
    have hrowp : (0 : ℝ) < ∏ ρ : J, ((row ρ : ℚ) : ℝ) :=
      Finset.prod_pos (fun ρ _ => by exact_mod_cast hrowpos ρ)
    have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hDp, abs_of_pos hcolp, abs_of_pos hrowp]
    rw [Real.log_mul (by positivity) hΔ0.ne', Real.log_div (by positivity) hrowp.ne',
      Real.log_mul (by positivity) hcolp.ne', Real.log_pow,
      Real.log_prod (fun σ _ => (by exact_mod_cast (hcolpos σ).ne')),
      Real.log_prod (fun ρ _ => (by exact_mod_cast (hrowpos ρ).ne'))]
    have hD' : Real.log (D : ℝ) = Real.log (MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H) := by
      rw [← hDreal, Rat.cast_natCast]
    rw [hD']
    simp only [hcolreal, hrowreal, Finset.sum_add_distrib]
    unfold IrrationalityReview.RationalLogArithmeticAssembly.baseCost MatrixArithmetic.columnCost
      MatrixArithmetic.rowCost
    ring
  linarith [hlogsum, hlogMt]

/-- **The arithmetic lower bound with the `ℓ`-adic correction**: for the rational minor at weights `⌈log qᵢ⌉`,
`−(1 − w̄_H) − E_ar ≤ (log |Δ| + log |Δ|_ℓ) / (M H)`. -/
theorem padic_arithmetic_lower_bound (ℓ : ℕ) [Fact ℓ.Prime]
    (cleared : ClearedIntegralityStatement) {m K : ℕ} {w0 v0 θ F H wmin : ℝ}
    (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hℓq : ∀ i, ¬ ℓ ∣ q i)
    (hℓR : ¬ ℓ ∣ R.den) (hK : 0 < K) (hw0 : 0 < w0) (hv0 : 0 < v0) (hθ : 0 < θ) (hF : 0 ≤ F)
    (hH : 0 < H) (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (selection : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H →
      InterpolationMatrix.Column w0 (MatrixArithmetic.logWeights q) H)
    (hdet : (ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
      (MatrixArithmetic.truncationOrders q F v0) R p q selection).det ≠ 0) :
    -(1 - MatrixArithmetic.meanRowWeight K v0 θ q H) -
      (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights q i + θ / wmin +
        ((K - 1 : ℕ) : ℝ) * Real.log ((R.den : ℤ) : ℝ) / w0) ≤
      (Real.log |(((ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
          (MatrixArithmetic.truncationOrders q F v0) R p q selection).det : ℚ) : ℝ)| +
        Real.log ‖(((ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
          (MatrixArithmetic.truncationOrders q F v0) R p q selection).det : ℚ) : ℚ_[ℓ])‖) /
        ((Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H) : ℝ) * H) := by
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights q i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hM : 0 < (Fintype.card (InterpolationMatrix.Row K v0 θ
      (MatrixArithmetic.logWeights q) H) : ℝ) := by
    exact_mod_cast MatrixArithmetic.actual_row_card_pos hK hv0 hθ hH hw
  let M : ℝ := Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H)
  let db : ℝ := ((K - 1 : ℕ) : ℝ) * Real.log ((R.den : ℤ) : ℝ) / w0
  let D : ℝ := Real.log (MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H)
  let E : ℝ := Arithmetic.lcmConstant * F * m / v0 +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights q i
  have hRB : (0 : ℤ) < (R.den : ℤ) := by exact_mod_cast R.pos
  have hclear := padic_clearing_bound ℓ cleared R p q hq hℓq hℓR hw0 selection hdet
  have hb := IrrationalityReview.RationalLogArithmeticAssembly.baseCost_le (R.den : ℤ) q hRB hq hw0
    selection
  set LV := Real.log |(((ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
          (MatrixArithmetic.truncationOrders q F v0) R p q selection).det : ℚ) : ℝ)| +
        Real.log ‖(((ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights q)
          (MatrixArithmetic.truncationOrders q F v0) R p q selection).det : ℚ) : ℚ_[ℓ])‖
  have hclear' : -M * (D + H * db) - MatrixArithmetic.columnCost q selection +
      MatrixArithmetic.rowCost K v0 θ q H ≤ LV := by
    have hb' : IrrationalityReview.RationalLogArithmeticAssembly.baseCost (R.den : ℤ) q selection ≤
        M * H * db := by
      dsimp [M, db]
      convert hb using 1; ring
    calc
      _ = -M * D - MatrixArithmetic.columnCost q selection - M * H * db +
          MatrixArithmetic.rowCost K v0 θ q H := by ring
      _ ≤ -M * D - MatrixArithmetic.columnCost q selection -
          IrrationalityReview.RationalLogArithmeticAssembly.baseCost (R.den : ℤ) q selection +
          MatrixArithmetic.rowCost K v0 θ q H := by linarith only [hb']
      _ ≤ _ := hclear
  have hden : D + H * db ≤ H * (E + db) := by
    have hd := MatrixArithmetic.log_denominator_le F v0 H hF hv0 hH hw
    dsimp [D, E]
    linarith
  have hrow : M * H * MatrixArithmetic.meanRowWeight K v0 θ q H -
      M * H * (θ / wmin) ≤ MatrixArithmetic.rowCost K v0 θ q H := by
    have hr := MatrixArithmetic.all_row_log_cost_lower (K := K) (H := H)
      q hq hv0 hθ hmin hwmin
    change MatrixArithmetic.rowWeightedSum K v0 θ q H -
      M * H * θ / wmin ≤ MatrixArithmetic.rowCost K v0 θ q H at hr
    have he : M * H * MatrixArithmetic.meanRowWeight K v0 θ q H =
        MatrixArithmetic.rowWeightedSum K v0 θ q H := by
      unfold MatrixArithmetic.meanRowWeight
      dsimp [M]
      field_simp [(mul_pos hM hH).ne']
    rw [he]
    simpa only [mul_div_assoc] using hr
  have hn := Arithmetic.normalized_arithmetic_bound M H
    (MatrixArithmetic.meanRowWeight K v0 θ q H) (E + db) (θ / wmin) (D + H * db)
    (MatrixArithmetic.columnCost q selection) (MatrixArithmetic.rowCost K v0 θ q H)
    LV hM hH hclear' hden (MatrixArithmetic.selected_column_log_cost_le q hq hw0 selection) hrow
  dsimp [M, E, db] at hn
  convert hn using 1; ring

end

end RidoutPadic.Assembly
