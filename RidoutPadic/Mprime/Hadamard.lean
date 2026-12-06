import RidoutPadic.Mprime.Bound

/-!
# Lemma 4.4 of the paper (the place `∞`), real form

`|M̃(ρ, σ)| ≤ D_H · exp(H·E₁ + H − w·β_ρ)` with
`E₁ = log 2/w_* + ((K−1) log R̄ + log 2)/w₀ + Σᵢ log(K + Tᵢ)/wᵢ`, hence
`log|det M̃| ≤ log M! + M log D_H + MH(E₁ + 1) − Σ_ρ w·β_ρ`.
-/

open OAI.PiExponent

namespace RidoutPadic.Mprime

noncomputable section

open scoped BigOperators

/-- The entry cost `E₁` of Lemma 4.4. -/
def entryCost {m : ℕ} (K : ℕ) (w0 wstar Rbar : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) : ℝ :=
  Real.log 2 / wstar + (((K : ℝ) - 1) * Real.log Rbar + Real.log 2) / w0 +
    ∑ i, Real.log ((K : ℝ) + T i) / w i

theorem real_entry_bound {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H)
    (Hgt : Fin m → ℕ) (wstar Rbar : ℝ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i)
    (hp : ∀ i, |(p i : ℝ)| ≤ Hgt i) (hqH : ∀ i, (q i : ℝ) ≤ Hgt i) (hH1 : ∀ i, 1 ≤ Hgt i)
    (hlogw : ∀ i, Real.log (Hgt i) ≤ w i) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i)
    (hnum : |(R.num : ℝ)| ≤ Rbar) (hden : (R.den : ℝ) ≤ Rbar)
    (ρ σ : InterpolationMatrix.Row K v0 θ w H) :
    |(clearedMinor K w0 v0 θ H w T R p q selection ρ σ : ℝ)| ≤
      (clearingDenominator w T H : ℝ) *
        Real.exp (H * entryCost K w0 wstar Rbar w T + H -
          ∑ i, (ρ.2.1 i.succ : ℝ) * w i) := by
  classical
  have hD0 : (0 : ℝ) ≤ (clearingDenominator w T H : ℝ) := Nat.cast_nonneg _
  by_cases hle : ∀ i : Fin m, ρ.2.1 i.succ ≤ (selection σ).1 i.succ
  swap
  · have h0 : clearedMinor K w0 v0 θ H w T R p q selection ρ σ = 0 := by
      unfold clearedMinor ratMinor
      rw [ratEntry_eq_zero_of_not_le _ _ _ _ _ _ _ (by intro h; exact hle (fun i => h i))]
      simp
    rw [h0, Rat.cast_zero, abs_zero]
    positivity
  have hQ := abs_clearedMinor_le K w0 v0 θ H w T R p q selection hq ρ σ hle
  have hR : |(clearedMinor K w0 v0 θ H w T R p q selection ρ σ : ℝ)| =
      ((|clearedMinor K w0 v0 θ H w T R p q selection ρ σ| : ℚ) : ℝ) := by
    push_cast; rfl
  rw [hR]
  refine (Rat.cast_le.mpr hQ).trans ?_
  push_cast
  -- notation
  set j := ρ.1.val with hj
  set h := (selection σ).1 0 with hh
  set α : Fin m → ℕ := fun i => (selection σ).1 i.succ with hα
  set β : Fin m → ℕ := fun i => ρ.2.1 i.succ with hβ
  have hK : 1 ≤ K := by have := ρ.1.isLt; omega
  have hjK : (j : ℝ) ≤ K := by exact_mod_cast (ρ.1.isLt).le
  have hcol := InterpolationMatrix.column_weight_le hw0 hw (selection σ)
  change w0 * (h : ℝ) + ∑ i, w i * (α i : ℝ) ≤ H at hcol
  have hαw : ∀ i, w i * (α i : ℝ) ≤ H := by
    intro i
    have hs : w i * (α i : ℝ) ≤ ∑ k, w k * (α k : ℝ) :=
      Finset.single_le_sum (f := fun k => w k * (α k : ℝ))
        (fun k _ => mul_nonneg (hw k).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    nlinarith [mul_nonneg hw0.le (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hsumαw : ∑ i, w i * (α i : ℝ) ≤ H := by
    nlinarith [mul_nonneg hw0.le (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hhw : w0 * (h : ℝ) ≤ H := by
    have : 0 ≤ ∑ i, w i * (α i : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
    linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hw0.le (Nat.cast_nonneg _)) hhw
  have hRbar1 : 1 ≤ Rbar := by
    have : (1 : ℝ) ≤ R.den := by exact_mod_cast R.den_pos
    linarith
  -- factor 1: binomials
  have hF1 : (∏ i, ((α i).choose (β i) : ℝ)) ≤ Real.exp (H / wstar * Real.log 2) := by
    calc (∏ i, ((α i).choose (β i) : ℝ)) ≤ ∏ i, (2 : ℝ) ^ α i := by
          apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
          intro i _
          exact_mod_cast Nat.choose_le_two_pow (α i) (β i)
      _ = Real.exp ((∑ i, (α i : ℝ)) * Real.log 2) := by
          rw [Finset.prod_pow_eq_pow_sum, ← Nat.cast_sum, Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
      _ ≤ Real.exp (H / wstar * Real.log 2) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          rw [le_div_iff₀ hws0]
          calc (∑ i, (α i : ℝ)) * wstar = ∑ i, wstar * (α i : ℝ) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
            _ ≤ ∑ i, w i * (α i : ℝ) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hws i) (Nat.cast_nonneg _)
            _ ≤ H := hsumαw
  -- factor 2: the base `R`
  have hF2 : |(R.num : ℝ)| ^ (j * h) * (R.den : ℝ) ^ ((K - 1 - j) * h) * 2 ^ h ≤
      Real.exp (H / w0 * (((K : ℝ) - 1) * Real.log Rbar + Real.log 2)) := by
    have hjK' : j ≤ K - 1 := by have := ρ.1.isLt; omega
    calc |(R.num : ℝ)| ^ (j * h) * (R.den : ℝ) ^ ((K - 1 - j) * h) * 2 ^ h
        ≤ Rbar ^ (j * h) * Rbar ^ ((K - 1 - j) * h) * 2 ^ h := by
          gcongr
      _ = Rbar ^ ((K - 1) * h) * 2 ^ h := by
          rw [← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' hjK']
      _ = Real.exp ((h : ℝ) * (((K : ℝ) - 1) * Real.log Rbar + Real.log 2)) := by
          have e1 : Real.exp ((h : ℝ) * (((K : ℝ) - 1) * Real.log Rbar)) = Rbar ^ ((K - 1) * h) := by
            rw [show (h : ℝ) * (((K : ℝ) - 1) * Real.log Rbar) =
                (((K - 1) * h : ℕ) : ℝ) * Real.log Rbar by
                  push_cast [Nat.cast_sub hK]; ring,
              Real.exp_nat_mul, Real.exp_log (by linarith)]
          have e2 : Real.exp ((h : ℝ) * Real.log 2) = 2 ^ h := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [mul_add, Real.exp_add, e1, e2]
      _ ≤ Real.exp (H / w0 * (((K : ℝ) - 1) * Real.log Rbar + Real.log 2)) := by
          apply Real.exp_le_exp.mpr
          have hc : 0 ≤ ((K : ℝ) - 1) * Real.log Rbar + Real.log 2 := by
            have : (1 : ℝ) ≤ K := by exact_mod_cast hK
            have := Real.log_nonneg hRbar1
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
            nlinarith
          apply mul_le_mul_of_nonneg_right _ hc
          rw [le_div_iff₀ hw0]
          linarith
  -- factor 3: the X-factors
  have hL0 : ∀ i, 0 ≤ Real.log ((K : ℝ) + T i) := fun i =>
    Real.log_nonneg (by have : (1 : ℝ) ≤ K := by exact_mod_cast hK
                        have : (0 : ℝ) ≤ T i := Nat.cast_nonneg _
                        linarith)
  have hF3 : (∏ i, ((j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ)) ^ (α i - β i)) ≤
      Real.exp (H - ∑ i, (β i : ℝ) * w i + H * ∑ i, Real.log ((K : ℝ) + T i) / w i) := by
    have hbase : ∀ i, (j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ) ≤
        Real.exp (w i + Real.log ((K : ℝ) + T i)) := by
      intro i
      have hHg : (0 : ℝ) < Hgt i := by have := hH1 i; exact_mod_cast (show 0 < Hgt i by omega)
      have hKT : (0 : ℝ) < (K : ℝ) + T i := by
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK
        have : (0 : ℝ) ≤ T i := Nat.cast_nonneg _
        linarith
      calc (j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ) ≤ (Hgt i : ℝ) * ((K : ℝ) + T i) := by
            have h1 : (j : ℝ) * |(p i : ℝ)| ≤ (K : ℝ) * Hgt i :=
              mul_le_mul hjK (hp i) (abs_nonneg _) (Nat.cast_nonneg _)
            have h2 : (q i : ℝ) * (T i : ℝ) ≤ (Hgt i : ℝ) * T i :=
              mul_le_mul_of_nonneg_right (hqH i) (Nat.cast_nonneg _)
            nlinarith
        _ = Real.exp (Real.log (Hgt i) + Real.log ((K : ℝ) + T i)) := by
            rw [Real.exp_add, Real.exp_log hHg, Real.exp_log hKT]
        _ ≤ Real.exp (w i + Real.log ((K : ℝ) + T i)) := by
            gcongr
            exact hlogw i
    calc (∏ i, ((j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ)) ^ (α i - β i))
        ≤ ∏ i, Real.exp (w i + Real.log ((K : ℝ) + T i)) ^ (α i - β i) := by
          apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (by positivity) _)
          intro i _
          exact pow_le_pow_left₀ (by positivity) (hbase i) _
      _ = Real.exp (∑ i, ((α i - β i : ℕ) : ℝ) * (w i + Real.log ((K : ℝ) + T i))) := by
          rw [Real.exp_sum]
          apply Finset.prod_congr rfl
          intro i _
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (H - ∑ i, (β i : ℝ) * w i + H * ∑ i, Real.log ((K : ℝ) + T i) / w i) := by
          apply Real.exp_le_exp.mpr
          have hterm : ∀ i, ((α i - β i : ℕ) : ℝ) * (w i + Real.log ((K : ℝ) + T i)) ≤
              w i * (α i : ℝ) - (β i : ℝ) * w i + H * (Real.log ((K : ℝ) + T i) / w i) := by
            intro i
            rw [Nat.cast_sub (hle i)]
            have hαi : (α i : ℝ) ≤ H / w i := by
              rw [le_div_iff₀ (hw i)]; linarith [hαw i]
            have h1 : ((α i : ℝ) - β i) * Real.log ((K : ℝ) + T i) ≤
                (α i : ℝ) * Real.log ((K : ℝ) + T i) := by
              nlinarith [hL0 i, (Nat.cast_nonneg (β i) : (0 : ℝ) ≤ β i)]
            have h2 : (α i : ℝ) * Real.log ((K : ℝ) + T i) ≤
                H / w i * Real.log ((K : ℝ) + T i) := mul_le_mul_of_nonneg_right hαi (hL0 i)
            have h3 : H / w i * Real.log ((K : ℝ) + T i) =
                H * (Real.log ((K : ℝ) + T i) / w i) := by ring
            nlinarith
          calc ∑ i, ((α i - β i : ℕ) : ℝ) * (w i + Real.log ((K : ℝ) + T i))
              ≤ ∑ i, (w i * (α i : ℝ) - (β i : ℝ) * w i +
                  H * (Real.log ((K : ℝ) + T i) / w i)) := Finset.sum_le_sum fun i _ => hterm i
            _ = ∑ i, w i * (α i : ℝ) - ∑ i, (β i : ℝ) * w i +
                  H * ∑ i, Real.log ((K : ℝ) + T i) / w i := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            _ ≤ _ := by linarith
  -- assemble
  have hprod_nonneg : 0 ≤ ∏ i, ((α i).choose (β i) : ℝ) :=
    Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hB2 : 0 ≤ |(R.num : ℝ)| ^ (j * h) * (R.den : ℝ) ^ ((K - 1 - j) * h) * 2 ^ h := by positivity
  have hB3 : 0 ≤ ∏ i, ((j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ)) ^ (α i - β i) :=
    Finset.prod_nonneg fun i _ => by positivity
  calc (clearingDenominator w T H : ℝ) * (∏ i, ((α i).choose (β i) : ℝ)) *
        (|(R.num : ℝ)| ^ (j * h) * (R.den : ℝ) ^ ((K - 1 - j) * h) * 2 ^ h *
          ∏ i, ((j : ℝ) * |(p i : ℝ)| + (q i : ℝ) * (T i : ℝ)) ^ (α i - β i))
      ≤ (clearingDenominator w T H : ℝ) * Real.exp (H / wstar * Real.log 2) *
        (Real.exp (H / w0 * (((K : ℝ) - 1) * Real.log Rbar + Real.log 2)) *
          Real.exp (H - ∑ i, (β i : ℝ) * w i + H * ∑ i, Real.log ((K : ℝ) + T i) / w i)) := by
        gcongr
    _ = (clearingDenominator w T H : ℝ) *
        Real.exp (H * entryCost K w0 wstar Rbar w T + H - ∑ i, (β i : ℝ) * w i) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        unfold entryCost
        ring

/-- Lemma 4.4 of the paper, logarithmic form. -/
theorem log_abs_det_cleared_le {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H)
    (Hgt : Fin m → ℕ) (wstar Rbar : ℝ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i)
    (hp : ∀ i, |(p i : ℝ)| ≤ Hgt i) (hqH : ∀ i, (q i : ℝ) ≤ Hgt i) (hH1 : ∀ i, 1 ≤ Hgt i)
    (hlogw : ∀ i, Real.log (Hgt i) ≤ w i) (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ w i)
    (hnum : |(R.num : ℝ)| ≤ Rbar) (hden : (R.den : ℝ) ≤ Rbar)
    (hdet : (clearedMinor K w0 v0 θ H w T R p q selection).det ≠ 0) :
    Real.log |((clearedMinor K w0 v0 θ H w T R p q selection).det : ℝ)| ≤
      Real.log ((Fintype.card (InterpolationMatrix.Row K v0 θ w H)).factorial : ℝ) +
        (Fintype.card (InterpolationMatrix.Row K v0 θ w H) : ℝ) *
          Real.log (clearingDenominator w T H : ℝ) +
        (Fintype.card (InterpolationMatrix.Row K v0 θ w H) : ℝ) *
          (H * entryCost K w0 wstar Rbar w T + H) -
        ∑ ρ : InterpolationMatrix.Row K v0 θ w H, ∑ i, (ρ.2.1 i.succ : ℝ) * w i := by
  classical
  set A := clearedMinor K w0 v0 θ H w T R p q selection with hA
  set M := Fintype.card (InterpolationMatrix.Row K v0 θ w H) with hM
  set D : ℝ := (clearingDenominator w T H : ℝ) with hD
  have hDpos : 0 < D := by
    rw [hD]
    unfold clearingDenominator
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)) _
  have hcast : ((A.det : ℚ) : ℝ) = (A.map (Rat.castHom ℝ)).det := by
    exact RingHom.map_det (Rat.castHom ℝ) A
  set B : InterpolationMatrix.Row K v0 θ w H → ℝ :=
    fun ρ => D * Real.exp (H * entryCost K w0 wstar Rbar w T + H - ∑ i, (ρ.2.1 i.succ : ℝ) * w i)
    with hB
  have hbound := abs_det_le_factorial_mul_prod (A.map (Rat.castHom ℝ)) B (fun ρ σ => by
    simp only [Matrix.map_apply, Rat.coe_castHom]
    exact real_entry_bound K w0 v0 θ H w T R p q selection Hgt wstar Rbar hw0 hw hq hp hqH hH1
      hlogw hws0 hws hnum hden ρ σ)
  rw [← hcast] at hbound
  have hpos : 0 < |((A.det : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hdet)
  have hprodB : ∏ ρ, B ρ = D ^ M * Real.exp (∑ ρ : InterpolationMatrix.Row K v0 θ w H,
      (H * entryCost K w0 wstar Rbar w T + H - ∑ i, (ρ.2.1 i.succ : ℝ) * w i)) := by
    rw [hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  have hfac : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have hlog := Real.log_le_log hpos hbound
  rw [hprodB, Real.log_mul hfac.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hlog
  linarith

end

end RidoutPadic.Mprime
