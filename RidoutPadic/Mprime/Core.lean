import RidoutPadic.Mprime.Hadamard

/-!
# The contradiction at one degree `H` (paper, §5, items 3–6)

At a degree `H` with a nonzero minor `Δ_H = det ratMinor`:
* `N = det M̃_H` is a nonzero integer (`clearedMinor_entry_int`, `clearedMinor_det`);
* place `∞`: Lemma 4.4 (`log_abs_det_cleared_le`) and `log D_H ≤ H (Λ F m/v₀ + Λ Σ 1/wᵢ)`;
* place `ℓ`: `|N|_ℓ ≤ |Δ_H|_ℓ` (the scales are `ℓ`-integral, the row scales `ℓ`-units) and the analytic bound;
* product formula `1 ≤ |N| · |N|_ℓ`;
* then both branches of the `ℓ`-adic max contradict the margins (one max only, the paper (4.2)).
-/

open OAI.PiExponent

namespace RidoutPadic.Mprime

noncomputable section

open scoped BigOperators

/-- `κ_ℓ`-type jet cost `(v + 2/(ℓ−1)) log ℓ` of Proposition 2.1 (`E_ℓ = t/F + kappaL/v₀`). -/
def kappaL (ℓ v : ℕ) : ℝ := ((v : ℝ) + 2 / ((ℓ : ℝ) - 1)) * Real.log ℓ

/-- Product formula for one prime: `1 ≤ |z| · |z|_ℓ` for a nonzero integer `z`. -/
theorem one_le_abs_mul_padicNorm (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (z : ℤ) (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * ((padicNorm ℓ (z : ℚ) : ℚ) : ℝ) := by
  have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  rw [padicNorm.eq_zpow_of_nonzero hzQ, padicValRat.of_int]
  set k := padicValInt ℓ z
  have hdvd : ((ℓ : ℤ) ^ k) ∣ z := padicValInt_dvd z
  have hle : ((ℓ : ℤ) ^ k) ≤ |z| :=
    Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hdvd)
  have hleR : ((ℓ : ℝ) ^ k) ≤ |(z : ℝ)| := by exact_mod_cast hle
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos (by exact_mod_cast hℓ.out.pos) k
  have hcast : (((ℓ : ℚ) ^ (-(k : ℤ)) : ℚ) : ℝ) = ((ℓ : ℝ) ^ k)⁻¹ := by
    push_cast
    rw [zpow_neg, zpow_natCast]
  rw [hcast, ← div_eq_mul_inv, le_div_iff₀ hℓpos, one_mul]
  exact hleR

/-- The `ℓ`-adic size of the cleared determinant is at most that of `Δ_H`. -/
theorem padicNorm_cleared_le {m : ℕ} (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (K : ℕ) (w0 v0 θ H : ℝ)
    (w : Fin m → ℝ) (T : Fin m → ℕ) (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H)
    (hndvd : ∀ i, ¬ ℓ ∣ q i) :
    padicNorm ℓ (clearedMinor K w0 v0 θ H w T R p q selection).det ≤
      padicNorm ℓ (ratMinor K w0 v0 θ H w T R p q selection).det := by
  classical
  rw [clearedMinor_det]
  set X := (ratMinor K w0 v0 θ H w T R p q selection).det
  have hD : (clearingDenominator w T H : ℚ) ^ Fintype.card (InterpolationMatrix.Row K v0 θ w H) =
      ((clearingDenominator w T H ^ Fintype.card (InterpolationMatrix.Row K v0 θ w H) : ℕ) : ℚ) := by
    push_cast; rfl
  have hC : (∏ σ : InterpolationMatrix.Row K v0 θ w H,
      ratColumnScale K R q ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) =
      ((∏ σ : InterpolationMatrix.Row K v0 θ w H,
        (R.den ^ ((K - 1) * (selection σ).1 0) * ∏ i, q i ^ (selection σ).1 i.succ) : ℕ) : ℚ) := by
    unfold ratColumnScale
    push_cast; rfl
  have hRw : (∏ ρ : InterpolationMatrix.Row K v0 θ w H, ratRowScale q (fun i => ρ.2.1 i.succ)) =
      ((∏ ρ : InterpolationMatrix.Row K v0 θ w H, ∏ i, q i ^ ρ.2.1 i.succ : ℕ) : ℚ) := by
    unfold ratRowScale
    push_cast; rfl
  have hRw1 : padicNorm ℓ ((∏ ρ : InterpolationMatrix.Row K v0 θ w H,
      ∏ i, q i ^ ρ.2.1 i.succ : ℕ) : ℚ) = 1 := by
    rw [padicNorm.nat_eq_one_iff]
    intro hdiv
    have hp : Prime ℓ := hℓ.out.prime
    obtain ⟨ρ, _, hρ⟩ := (Prime.dvd_finsetProd_iff hp _).mp hdiv
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hp _).mp hρ
    exact hndvd i (hp.dvd_of_dvd_pow hi)
  rw [hD, hC, hRw, padicNorm.mul, padicNorm.div, padicNorm.mul, hRw1, div_one]
  have h1 := padicNorm.of_nat (p := ℓ) (clearingDenominator w T H ^
    Fintype.card (InterpolationMatrix.Row K v0 θ w H))
  have h2 := padicNorm.of_nat (p := ℓ) (∏ σ : InterpolationMatrix.Row K v0 θ w H,
        (R.den ^ ((K - 1) * (selection σ).1 0) * ∏ i, q i ^ (selection σ).1 i.succ))
  have h3 := padicNorm.nonneg (p := ℓ) X
  have h4 := padicNorm.nonneg (p := ℓ) (((∏ σ : InterpolationMatrix.Row K v0 θ w H,
        (R.den ^ ((K - 1) * (selection σ).1 0) * ∏ i, q i ^ (selection σ).1 i.succ) : ℕ) : ℚ))
  calc _ ≤ 1 * 1 * padicNorm ℓ X := by gcongr
    _ = padicNorm ℓ X := by ring

/-- The final comparison (paper, §6 with one max): both branches contradict the margins. -/
theorem final_contra {V1 V2 x θ a s E1 E2 ρ1 ρ2 col : ℝ}
    (h0 : 0 ≤ V1 + V2) (hV1 : V1 ≤ ρ1 + E1 + 1 - x)
    (hV2 : V2 ≤ E2 + max (-col + ρ2) (-(s * (a - x))))
    (hx0 : 0 ≤ x) (hxθ : x ≤ θ) (hs : 1 ≤ s) (hρ2 : 0 ≤ ρ2)
    (hgap : E1 + E2 + ρ1 + ρ2 < s * (a - θ) - (1 - θ))
    (hcol : 1 + E1 + E2 + ρ1 + ρ2 < col) : False := by
  rcases le_total (-col + ρ2) (-(s * (a - x))) with h | h
  · rw [max_eq_right h] at hV2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxθ)]
  · rw [max_eq_left h] at hV2
    linarith

/-- The contradiction at one degree `H` (paper, §5, items 3–6). -/
theorem contradiction_at (analytic : RidoutPadic.PadicAnalyticStatement)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (R : ℚ) (Ξ : ℚ_[ℓ]) (v : ℕ) (hLog : LogData ℓ R Ξ v)
    {m K : ℕ} (hK : 0 < K) (w0 v0 θ F A η s H wstar Rbar : ℝ)
    (Hq : Fin m → ℕ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hw0 : 0 < w0) (hv0 : 0 < v0) (hθ : 0 < θ) (hF : 0 < F) (hH : 0 < H) (hA : 0 < A)
    (hη : 0 < η) (hη1 : η < 1) (hs : 1 ≤ s)
    (hHq : ∀ i, 2 ≤ Hq i) (hp : ∀ i, |(p i : ℝ)| ≤ Hq i) (hqH : ∀ i, (q i : ℝ) ≤ Hq i)
    (hq : ∀ i, 0 < q i) (hndvd : ∀ i, ¬ ℓ ∣ q i)
    (happ : ∀ i, ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤
      Real.exp (-(s * MatrixArithmetic.logWeights Hq i)))
    (hws0 : 0 < wstar) (hws : ∀ i, wstar ≤ MatrixArithmetic.logWeights Hq i)
    (hnum : |(R.num : ℝ)| ≤ Rbar) (hden : (R.den : ℝ) ≤ Rbar)
    (selection : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H →
      InterpolationMatrix.Column w0 (MatrixArithmetic.logWeights Hq) H)
    (hdet : (ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) R p q selection).det ≠ 0)
    (hgap : (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
        entryCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
          (MatrixArithmetic.truncationOrders Hq F v0)) +
      (s / F + kappaL ℓ v / v0) +
      Real.log (Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) : ℝ) / H +
      padicCollisionConstant ℓ v / H < s * (A * (1 - η) - θ) - (1 - θ))
    (hcol : 1 + (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
        entryCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
          (MatrixArithmetic.truncationOrders Hq F v0)) +
      (s / F + kappaL ℓ v / v0) +
      Real.log (Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) : ℝ) / H +
      padicCollisionConstant ℓ v / H <
        padicCollisionConstant ℓ v * η ^ 2 *
          (Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) : ℝ) /
          (H * ((realWeightedSimplex (MatrixArithmetic.logWeights Hq) (A * H)).card : ℝ))) :
    False := by
  classical
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights Hq i :=
    fun i => MatrixArithmetic.ceil_log_weight_pos (hHq i)
  have hTw : ∀ i, F * MatrixArithmetic.logWeights Hq i ≤
      (MatrixArithmetic.truncationOrders Hq F v0 i : ℝ) * v0 := by
    intro i
    have h := Nat.le_ceil (F * MatrixArithmetic.logWeights Hq i / v0)
    rw [div_le_iff₀ hv0] at h
    exact h
  -- the `ℓ`-adic analytic bound
  have han := analytic ℓ (F := F) (A := A) (η := η) (t := s) (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R Ξ p q selection hw0 hv0 hθ hF hH hA hη hη1
    (by linarith) hw hTw hLog hndvd happ hdet
  -- the cleared integer determinant
  set Cm := clearedMinor K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection with hCm
  set X := (ratMinor K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection).det with hX
  choose Z hZ using clearedMinor_entry_int K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection hw0 hw hq
  have hmat : Cm = (Matrix.of Z).map (Int.castRingHom ℚ) := by
    ext ρ σ
    simp [hCm, hZ]
  set N := (Matrix.of Z).det with hN
  have hNdet : Cm.det = (N : ℚ) := by
    rw [hmat]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  have hCdet := clearedMinor_det K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection
  have hDpos : (0 : ℚ) < clearingDenominator (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) H := by
    unfold clearingDenominator
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)) _
  have hCm0 : Cm.det ≠ 0 := by
    rw [hCm, hCdet]
    have hc : ∀ σ : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H,
        0 < ratColumnScale K R q ((selection σ).1 0) (fun i => (selection σ).1 i.succ) := by
      intro σ
      unfold ratColumnScale
      have h0 : (0 : ℚ) < R.den := by exact_mod_cast R.den_pos
      have hqi : ∀ i, (0 : ℚ) < q i := fun i => by exact_mod_cast hq i
      exact mul_pos (pow_pos h0 _) (Finset.prod_pos fun i _ => pow_pos (hqi i) _)
    have hr : ∀ ρ : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H,
        0 < ratRowScale q (fun i => ρ.2.1 i.succ) := by
      intro ρ
      unfold ratRowScale
      have hqi : ∀ i, (0 : ℚ) < q i := fun i => by exact_mod_cast hq i
      exact Finset.prod_pos fun i _ => pow_pos (hqi i) _
    have h1 := Finset.prod_pos fun σ (_ : σ ∈ Finset.univ) => hc σ
    have h2 := Finset.prod_pos fun ρ (_ : ρ ∈ Finset.univ) => hr ρ
    have h3 := pow_pos hDpos (Fintype.card (InterpolationMatrix.Row K v0 θ
      (MatrixArithmetic.logWeights Hq) H))
    exact mul_ne_zero (div_ne_zero (mul_ne_zero h3.ne' h1.ne') h2.ne') hdet
  have hN0 : N ≠ 0 := by
    intro h
    apply hCm0
    rw [hNdet, h, Int.cast_zero]
  -- product formula and the place `ℓ`
  have hprod := one_le_abs_mul_padicNorm ℓ N hN0
  have hpad := padicNorm_cleared_le ℓ K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection hndvd
  rw [← hCm, ← hX, hNdet] at hpad
  have hpadR : ((padicNorm ℓ (N : ℚ) : ℚ) : ℝ) ≤ ‖((X : ℚ) : ℚ_[ℓ])‖ := by
    rw [Padic.eq_padicNorm]
    exact_mod_cast hpad
  have hNabs : 0 < |(N : ℝ)| := abs_pos.mpr (by exact_mod_cast hN0)
  have hpn : (0 : ℝ) < ((padicNorm ℓ (N : ℚ) : ℚ) : ℝ) := by
    have : padicNorm ℓ (N : ℚ) ≠ 0 := padicNorm.nonzero (by exact_mod_cast hN0)
    have h0 := padicNorm.nonneg (p := ℓ) (N : ℚ)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm this)
  have hsum0 : 0 ≤ Real.log |(N : ℝ)| + Real.log ‖((X : ℚ) : ℚ_[ℓ])‖ := by
    have h1 : 0 ≤ Real.log (|(N : ℝ)| * ((padicNorm ℓ (N : ℚ) : ℚ) : ℝ)) := Real.log_nonneg hprod
    rw [Real.log_mul hNabs.ne' hpn.ne'] at h1
    have h2 := Real.log_le_log hpn hpadR
    linarith
  -- the place `∞`
  have hH1 : ∀ i, 1 ≤ Hq i := fun i => le_trans (by norm_num) (hHq i)
  have hlogw : ∀ i, Real.log (Hq i) ≤ MatrixArithmetic.logWeights Hq i := fun i => Nat.le_ceil _
  have hinf := log_abs_det_cleared_le K w0 v0 θ H (MatrixArithmetic.logWeights Hq)
    (MatrixArithmetic.truncationOrders Hq F v0) R p q selection Hq wstar Rbar hw0 hw hq hp hqH hH1
    hlogw hws0 hws hnum hden hCm0
  rw [← hCm, hNdet, Rat.cast_intCast] at hinf
  set M := Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H) with hM
  have hMpos : 0 < M := MatrixArithmetic.actual_row_card_pos hK hv0 hθ hH hw
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  -- `log M! ≤ M log M`
  have hfact : Real.log (M.factorial : ℝ) ≤ M * Real.log M := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos M)
    exact_mod_cast Nat.factorial_le_pow M
  -- `log D_H`
  have hDcast : (clearingDenominator (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) H : ℝ) =
      MatrixArithmetic.denominator Hq (MatrixArithmetic.truncationOrders Hq F v0) H := by
    unfold clearingDenominator MatrixArithmetic.denominator
    push_cast
    rfl
  have hlogD := MatrixArithmetic.log_denominator_le (q := Hq) F v0 H hF.le hv0 hH hw
  rw [← hDcast] at hlogD
  -- the mean row weight
  set wbar := rowWeightMean K v0 θ (MatrixArithmetic.logWeights Hq) H with hwbar
  have hwbar_eq : wbar = MatrixArithmetic.meanRowWeight K v0 θ Hq H := rfl
  have hsumβ : (∑ ρ : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights Hq) H,
      ∑ i, (ρ.2.1 i.succ : ℝ) * MatrixArithmetic.logWeights Hq i) = M * H * wbar := by
    rw [hwbar]
    unfold rowWeightMean
    rw [← hM]
    field_simp
  have hx0 : 0 ≤ wbar := by
    rw [hwbar_eq]; exact MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le
  have hxθ : wbar ≤ θ := by
    rw [hwbar_eq]; exact MatrixArithmetic.meanRowWeight_le_theta Hq hHq hK hv0 hθ hH
  -- normalised quantities
  set E1 := Arithmetic.lcmConstant * F * m / v0 +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i +
    entryCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
      (MatrixArithmetic.truncationOrders Hq F v0) with hE1
  have hMH : (0 : ℝ) < M * H := mul_pos hMr hH
  have hV1 : Real.log |(N : ℝ)| / (M * H) ≤ Real.log M / H + E1 + 1 - wbar := by
    rw [div_le_iff₀ hMH]
    have hlogD' : (M : ℝ) * Real.log (clearingDenominator (MatrixArithmetic.logWeights Hq)
        (MatrixArithmetic.truncationOrders Hq F v0) H : ℝ) ≤
        M * (H * (Arithmetic.lcmConstant * F * m / v0 +
          Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i)) :=
      mul_le_mul_of_nonneg_left hlogD hMr.le
    have hexp : (Real.log M / H + E1 + 1 - wbar) * (M * H) =
        M * Real.log M + M * (H * (Arithmetic.lcmConstant * F * m / v0 +
          Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights Hq i)) +
        M * (H * entryCost K w0 wstar Rbar (MatrixArithmetic.logWeights Hq)
          (MatrixArithmetic.truncationOrders Hq F v0) + H) - M * H * wbar := by
      rw [hE1]
      field_simp
      ring
    rw [hexp]
    rw [hsumβ] at hinf
    linarith
  have hV2 := han
  have hcolform : -(padicCollisionConstant ℓ v) * η ^ 2 * (M : ℝ) /
      (H * ((realWeightedSimplex (MatrixArithmetic.logWeights Hq) (A * H)).card : ℝ)) +
      padicCollisionConstant ℓ v / H =
      -(padicCollisionConstant ℓ v * η ^ 2 * (M : ℝ) /
        (H * ((realWeightedSimplex (MatrixArithmetic.logWeights Hq) (A * H)).card : ℝ))) +
      padicCollisionConstant ℓ v / H := by ring
  rw [hcolform] at hV2
  have h0 : 0 ≤ Real.log |(N : ℝ)| / (M * H) + Real.log ‖((X : ℚ) : ℚ_[ℓ])‖ / (M * H) := by
    rw [← add_div]
    exact div_nonneg hsum0 hMH.le
  have hρ2 : 0 ≤ padicCollisionConstant ℓ v / H := by
    have hd := hLog.depth_gt
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
    have hpos : 0 < (v : ℝ) - 1 / ((ℓ : ℝ) - 1) := by
      rw [sub_pos, div_lt_iff₀ (by linarith)]
      linarith
    unfold padicCollisionConstant
    have := Real.log_pos hℓ1
    positivity
  exact final_contra (V1 := Real.log |(N : ℝ)| / (M * H))
    (V2 := Real.log ‖((X : ℚ) : ℚ_[ℓ])‖ / (M * H)) (θ := θ) (a := A * (1 - η)) (s := s)
    (E1 := E1) (E2 := s / F + kappaL ℓ v / v0) (ρ1 := Real.log M / H)
    (ρ2 := padicCollisionConstant ℓ v / H) h0 hV1 (by unfold kappaL; linarith [hV2])
    hx0 hxθ hs hρ2 (by linarith) (by linarith)

end

end RidoutPadic.Mprime
