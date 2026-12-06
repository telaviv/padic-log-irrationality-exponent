import RidoutPadic.Analytic.Expansion

/-!
# Step 2 and Step 3.1 of Proposition 2.1: coefficient bounds

* `‖[t^k] z_j‖ ≤ ℓ^{−v} (ℓ^{v + 1/(ℓ−1)})^k` (Lemma 1.3 (ii) via `CoeffBound`);
* `‖[t^k] δ_{ji}‖ ≤ e^{−t wᵢ} (e^{t v₀/F} ℓ^{1/(ℓ−1)})^k` (Step 2: `ε_{ji}` at `k = 0`, Lemma 1.3 (iii) for `k ≥ Tᵢ`);
* hence `‖lam(j, s, β; a, d)‖ ≤ e^{−t w·(a−β)} ℓ^{−v d} r₀^s` with `log r₀ = t v₀/F + (v + 2/(ℓ−1)) log ℓ`
  (estimates (2.5), (2.6) combined), and `‖colCoef(a, d; h, α)‖ ≤ ℓ^{d/(ℓ−1)}` (Lemma 1.3 (iv)).
-/

namespace RidoutPadic.Analytic

open PowerSeries OAI.PiExponent

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem coeff_log_cast (k : ℕ) :
    (((coeff k (log ℚ) : ℚ)) : ℚ_[ℓ]) = coeff k (log ℚ_[ℓ]) := by
  have h := congrArg (coeff k) (map_log (Rat.castHom ℚ_[ℓ]))
  rw [coeff_map] at h
  exact h

theorem norm_coeff_log_le {k : ℕ} (hk : k ≠ 0) :
    ‖coeff k (log ℚ_[ℓ])‖ ≤ Real.exp (((k : ℝ) - 1) / ((ℓ : ℝ) - 1) * Real.log ℓ) := by
  rw [coeff_log, if_neg hk]
  have : algebraMap ℚ ℚ_[ℓ] ((-1 : ℚ) ^ (k + 1) / k) = (-1 : ℚ_[ℓ]) ^ (k + 1) * ((k : ℚ_[ℓ]))⁻¹ := by
    simp [div_eq_mul_inv]
  rw [this, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_inv_natCast_le hk

theorem norm_coeff_log_le' (k : ℕ) :
    ‖coeff k (log ℚ_[ℓ])‖ ≤ Real.exp ((k : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine (norm_coeff_log_le hk.ne').trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ (log_ell_pos (ℓ := ℓ)).le
    exact div_le_div_of_nonneg_right (by linarith) ell_sub_one_pos.le

theorem exp_pow_eq (x : ℝ) (k : ℕ) : Real.exp x ^ k = Real.exp (k * x) := by
  rw [← Real.exp_nat_mul]

/-- Lemma 1.3 (ii): `z_j = jΞ + log(1+t)` has `CoeffBound ℓ^{−v} ℓ^{v + 1/(ℓ−1)}`. -/
theorem zSer_bound {Ξ : ℚ_[ℓ]} {v : ℕ} (hΞ : ‖Ξ‖ ≤ Real.exp (-(v : ℝ) * Real.log ℓ)) (j : ℕ) :
    CoeffBound (zSer Ξ j) (Real.exp (-(v : ℝ) * Real.log ℓ))
      (Real.exp (((v : ℝ) + 1 / ((ℓ : ℝ) - 1)) * Real.log ℓ)) := by
  intro k
  simp only [zSer, map_add, coeff_C]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [if_true, coeff_zero_eq_constantCoeff, constantCoeff_log, add_zero, pow_zero, mul_one]
    rw [norm_mul]
    calc ‖(j : ℚ_[ℓ])‖ * ‖Ξ‖ ≤ 1 * ‖Ξ‖ := mul_le_mul_of_nonneg_right (norm_natCast_le_one j)
          (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hΞ
  · rw [if_neg hk.ne', zero_add, exp_pow_eq, ← Real.exp_add]
    refine (norm_coeff_log_le hk.ne').trans (Real.exp_le_exp.mpr ?_)
    have hL := log_ell_pos (ℓ := ℓ)
    have hc : 0 < 1 / ((ℓ : ℝ) - 1) := one_div_pos.mpr ell_sub_one_pos
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_eq_mul_one_div ((k : ℝ) - 1)]
    have : ((k : ℝ) - 1) * (1 / ((ℓ : ℝ) - 1)) ≤
        -(v : ℝ) + k * ((v : ℝ) + 1 / ((ℓ : ℝ) - 1)) := by
      have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      nlinarith
    nlinarith

/-- Step 2: `δ_{ji} = ε_{ji} + τᵢ` has `CoeffBound e^{−t wᵢ} (e^{t v₀/F} ℓ^{1/(ℓ−1)})`. -/
theorem deltaSer_bound {Ξ : ℚ_[ℓ]} {m : ℕ} (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ)
    (j : ℕ) (i : Fin m) {t v0 F : ℝ} {w : Fin m → ℝ} (ht : 0 ≤ t) (hv0 : 0 < v0) (hF : 0 < F)
    (hT : F * w i ≤ (T i : ℝ) * v0) (hq : ¬ ℓ ∣ q i)
    (hpq : ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * w i))) :
    CoeffBound (deltaSer Ξ p q T j i) (Real.exp (-(t * w i)))
      (Real.exp (t * v0 / F + 1 / ((ℓ : ℝ) - 1) * Real.log ℓ)) := by
  intro k
  simp only [deltaSer, zSer, map_sub, map_add, coeff_C, coeff_polyToSeries, truncLog,
    PowerSeries.coeff_trunc]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [if_true, coeff_zero_eq_constantCoeff, constantCoeff_log, pow_zero, mul_one]
    have hq0 : (q i : ℚ_[ℓ]) ≠ 0 := by
      have : q i ≠ 0 := by rintro h; exact hq (h ▸ dvd_zero ℓ)
      exact_mod_cast this
    have hqn : ‖(q i : ℚ_[ℓ])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr hq)
    have hval : ((((j : ℚ) * ((p i : ℚ) / (q i : ℚ)) : ℚ)) : ℚ_[ℓ]) +
        (if 0 < T i then (((coeff 0 (log ℚ)) : ℚ) : ℚ_[ℓ]) else 0) - ((j : ℚ_[ℓ]) * Ξ + 0) =
        (j : ℚ_[ℓ]) * ((q i : ℚ_[ℓ]))⁻¹ * ((p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ) := by
      simp only [coeff_zero_eq_constantCoeff, constantCoeff_log, Rat.cast_zero, ite_self]
      push_cast
      field_simp
      ring
    -- normalise the shape of the goal to `hval`
    have hgoal : ∀ x : ℚ_[ℓ], x = (j : ℚ_[ℓ]) * ((q i : ℚ_[ℓ]))⁻¹ *
        ((p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ) → ‖x‖ ≤ Real.exp (-(t * w i)) := by
      intro x hx
      rw [hx, norm_mul, norm_mul, norm_inv, hqn, inv_one, mul_one]
      calc ‖(j : ℚ_[ℓ])‖ * ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤
            1 * ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ :=
            mul_le_mul_of_nonneg_right (norm_natCast_le_one j) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hpq
    apply hgoal
    rw [← hval]
    simp
  · rw [if_neg hk.ne', if_neg hk.ne', zero_add, zero_add, exp_pow_eq, ← Real.exp_add]
    by_cases hkT : k < T i
    · rw [if_pos hkT, coeff_log_cast, sub_self, norm_zero]
      exact (Real.exp_pos _).le
    · rw [if_neg hkT, Rat.cast_zero, zero_sub, norm_neg]
      refine (norm_coeff_log_le' k).trans (Real.exp_le_exp.mpr ?_)
      have hkT' : (T i : ℝ) ≤ k := by exact_mod_cast not_lt.mp hkT
      have h1 : t * w i ≤ k * (t * v0 / F) := by
        have : w i ≤ k * v0 / F := by
          rw [le_div_iff₀ hF]; nlinarith
        calc t * w i ≤ t * (k * v0 / F) := mul_le_mul_of_nonneg_left this ht
          _ = k * (t * v0 / F) := by ring
      have : (k : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ = k * (1 / ((ℓ : ℝ) - 1) * Real.log ℓ) := by ring
      rw [this]
      nlinarith

/-- `D_{j,a,β} = ∏ binom(aᵢ, βᵢ) δ_{ji}^{aᵢ−βᵢ}` has `CoeffBound e^{−t w·(a−β)}` when `β ≤ a`. -/
theorem shiftCoefficient_bound {m : ℕ} (δ : Fin m → ℚ_[ℓ]⟦X⟧) (β : Fin m → ℕ) (a : Fin m →₀ ℕ)
    {t : ℝ} {w : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hδ : ∀ i, CoeffBound (δ i) (Real.exp (-(t * w i))) r) (hβa : ∀ i, β i ≤ a i) :
    CoeffBound (RowTranslation.shiftCoefficient δ (InterpolationMatrix.exponentVector β) a)
      (Real.exp (-(t * ∑ i, w i * ((a i : ℝ) - β i)))) r := by
  classical
  rw [RowTranslation.shiftCoefficient_eq]
  have hprod := CoeffBound.prod (Finset.univ : Finset (Fin m)) hr
    (f := fun i => ((a i).choose (InterpolationMatrix.exponentVector β i) : ℚ_[ℓ]⟦X⟧) *
      δ i ^ (a i - InterpolationMatrix.exponentVector β i))
    (C := fun i => Real.exp (-(t * w i)) ^ (a i - β i))
    (fun i _ => by
      simp only [InterpolationMatrix.exponentVector_apply]
      exact ((hδ i).pow hr _).natCast_mul _)
  convert hprod using 1
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin m)), Real.exp (-(t * w i)) ^ (a i - β i) =
      Real.exp (-(t * (w i * ((a i : ℝ) - β i)))) := by
    intro i _
    rw [exp_pow_eq, Nat.cast_sub (hβa i)]
    ring_nf
  rw [Finset.prod_congr rfl hfac, ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem shiftCoefficient_eq_zero {m : ℕ} (δ : Fin m → ℚ_[ℓ]⟦X⟧) (β : Fin m → ℕ) (a : Fin m →₀ ℕ)
    (h : ¬ ∀ i, β i ≤ a i) :
    RowTranslation.shiftCoefficient δ (InterpolationMatrix.exponentVector β) a = 0 := by
  classical
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [RowTranslation.shiftCoefficient_eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt hi]

/-- The radius `r₀ = e^{t v₀/F} ℓ^{v + 2/(ℓ−1)}`. -/
noncomputable def logRadius (ℓ v : ℕ) (t v0 F : ℝ) : ℝ :=
  t * v0 / F + ((v : ℝ) + 2 / ((ℓ : ℝ) - 1)) * Real.log ℓ

/-- (2.5) and (2.6): `‖lam‖ ≤ e^{−t w·(a−β)} ℓ^{−v d} r₀^s` (and `lam = 0` unless `β ≤ a`). -/
theorem norm_lam_le {R : ℚ} {Ξ : ℚ_[ℓ]} {v : ℕ} (hlog : LogData ℓ R Ξ v) {m : ℕ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ) {t v0 F : ℝ} {w : Fin m → ℝ}
    (ht : 0 ≤ t) (hv0 : 0 < v0) (hF : 0 < F) (hT : ∀ i, F * w i ≤ (T i : ℝ) * v0)
    (hq : ∀ i, ¬ ℓ ∣ q i)
    (hpq : ∀ i, ‖(p i : ℚ_[ℓ]) - (q i : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * w i)))
    (j s : ℕ) (β : Fin m → ℕ) (a : Fin m →₀ ℕ) (d : ℕ) :
    ‖lam Ξ p q T j s β a d‖ ≤
      if ∀ i, β i ≤ a i then
        Real.exp (-(t * ∑ i, w i * ((a i : ℝ) - β i)) - (v : ℝ) * d * Real.log ℓ +
          s * logRadius ℓ v t v0 F)
      else 0 := by
  split_ifs with hβa
  · have hL := log_ell_pos (ℓ := ℓ)
    have hc : 0 < 1 / ((ℓ : ℝ) - 1) := one_div_pos.mpr ell_sub_one_pos
    have hΞ : ‖Ξ‖ ≤ Real.exp (-(v : ℝ) * Real.log ℓ) := by
      refine hlog.norm_le.trans (le_of_eq ?_)
      have hℓ0 : (0 : ℝ) < ℓ := by linarith [one_lt_ell (ℓ := ℓ)]
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hℓ0, ← Real.exp_neg]
      ring_nf
    set r0 := Real.exp (logRadius ℓ v t v0 F)
    have hr0 : 0 ≤ r0 := (Real.exp_pos _).le
    have hD := shiftCoefficient_bound (deltaSer Ξ p q T j) β a (Real.exp_pos _).le
      (fun i => deltaSer_bound p q T j i ht hv0 hF (hT i) (hq i) (hpq i)) hβa
    have hD' := hD.mono le_rfl (Real.exp_pos _).le (r' := r0) (Real.exp_le_exp.mpr (by
      simp only [logRadius]
      have : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      have h2 : 2 / ((ℓ : ℝ) - 1) = 1 / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) - 1) := by ring
      rw [h2]; nlinarith))
    have hz := ((zSer_bound hΞ j).pow (Real.exp_pos _).le d).mono le_rfl
      (Real.exp_pos _).le (r' := r0) (Real.exp_le_exp.mpr (by
      simp only [logRadius]
      have h0 : 0 ≤ t * v0 / F := div_nonneg (mul_nonneg ht hv0.le) hF.le
      have h2 : 2 / ((ℓ : ℝ) - 1) = 1 / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) - 1) := by ring
      rw [h2]; nlinarith))
    have hprod := hD'.mul hr0 hz s
    unfold lam
    refine hprod.trans (le_of_eq ?_)
    simp only [r0]
    rw [exp_pow_eq, exp_pow_eq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · unfold lam
    rw [shiftCoefficient_eq_zero _ β a hβa, zero_mul, map_zero, norm_zero]

/-- Lemma 1.3 (iv): `‖colCoef(a, d; h, α)‖ ≤ ℓ^{d/(ℓ−1)}`. -/
theorem norm_colCoef_le {m : ℕ} (a : Fin m →₀ ℕ) (d h : ℕ) (α : Fin m → ℕ) :
    ‖colCoef ℓ a d h α‖ ≤ Real.exp ((d : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ) := by
  unfold colCoef
  rw [norm_mul, norm_prod]
  have hp : ∏ i, ‖((α i).choose (a i) : ℚ_[ℓ])‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => norm_natCast_le_one _)
  have hite : ‖(if colDeg a α ≤ d then (h : ℚ_[ℓ]) ^ (d - colDeg a α) /
      ((d - colDeg a α).factorial : ℚ_[ℓ]) else 0)‖ ≤
      Real.exp ((d : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ) := by
    split_ifs with hk
    · rw [div_eq_mul_inv, norm_mul, norm_pow]
      calc ‖(h : ℚ_[ℓ])‖ ^ (d - colDeg a α) * ‖((d - colDeg a α).factorial : ℚ_[ℓ])⁻¹‖ ≤
            1 * Real.exp (((d - colDeg a α : ℕ) : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ) :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one h))
              (norm_inv_factorial_le _) (norm_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ (log_ell_pos (ℓ := ℓ)).le
          apply div_le_div_of_nonneg_right _ ell_sub_one_pos.le
          exact_mod_cast Nat.sub_le d _
    · rw [norm_zero]; exact (Real.exp_pos _).le
  calc (∏ i, ‖((α i).choose (a i) : ℚ_[ℓ])‖) * ‖_‖ ≤ 1 * Real.exp ((d : ℝ) / ((ℓ : ℝ) - 1) *
        Real.log ℓ) := mul_le_mul hp hite (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end RidoutPadic.Analytic
