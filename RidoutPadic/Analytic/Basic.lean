import Mathlib

/-!
# `ℓ`-adic norm estimates for Proposition 2.1 (paper, §2, §1.5)

* `‖1/k‖_ℓ ≤ ℓ^{(k−1)/(ℓ−1)}` and `‖1/n!‖_ℓ ≤ ℓ^{n/(ℓ−1)}` (paper, §2);
* `CoeffBound f C r`: `‖[t^k] f‖ ≤ C rᵏ` for all `k` (a radius-`r⁻¹` Gauss-norm bound), stable under products
  (ultrametric) — this packages Lemma 1.3 (ii), (iii);
* the ultrametric determinant bound `‖det N‖ ≤ ∏_j b_j` when column `j` is bounded by `b_j`.
-/

namespace RidoutPadic.Analytic

open PowerSeries

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem one_lt_ell : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt

theorem ell_sub_one_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith [one_lt_ell (ℓ := ℓ)]

theorem log_ell_pos : 0 < Real.log ℓ := Real.log_pos one_lt_ell

theorem norm_natCast_le_one (n : ℕ) : ‖(n : ℚ_[ℓ])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := ℓ) (n : ℤ)

theorem norm_intCast_le_one (n : ℤ) : ‖(n : ℚ_[ℓ])‖ ≤ 1 := Padic.norm_int_le_one n

theorem norm_inv_natCast_eq {n : ℕ} (hn : n ≠ 0) :
    ‖((n : ℚ_[ℓ]))⁻¹‖ = (ℓ : ℝ) ^ (padicValNat ℓ n) := by
  have hn' : (n : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hn
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_natCast, zpow_neg,
    inv_inv, zpow_natCast]

theorem norm_inv_natCast_le_exp {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : (padicValNat ℓ n : ℝ) ≤ c) :
    ‖((n : ℚ_[ℓ]))⁻¹‖ ≤ Real.exp (c * Real.log ℓ) := by
  rw [norm_inv_natCast_eq hn]
  have hℓ0 : (0 : ℝ) < ℓ := by linarith [one_lt_ell (ℓ := ℓ)]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hℓ0, mul_comm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (log_ell_pos (ℓ := ℓ)).le)

/-- paper, §2: `v_ℓ(k) ≤ (k−1)/(ℓ−1)`. -/
theorem padicValNat_le_div (k : ℕ) (hk : k ≠ 0) :
    (padicValNat ℓ k : ℝ) ≤ ((k : ℝ) - 1) / ((ℓ : ℝ) - 1) := by
  rw [le_div_iff₀ ell_sub_one_pos]
  set v := padicValNat ℓ k
  have hdvd : ℓ ^ v ∣ k := pow_padicValNat_dvd
  have hle : ℓ ^ v ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd
  have hle' : ((ℓ : ℝ)) ^ v ≤ k := by exact_mod_cast hle
  have hb := one_add_mul_le_pow (a := (ℓ : ℝ) - 1) (by linarith [one_lt_ell (ℓ := ℓ)]) v
  simp only [add_sub_cancel] at hb
  linarith

theorem norm_inv_natCast_le {k : ℕ} (hk : k ≠ 0) :
    ‖((k : ℚ_[ℓ]))⁻¹‖ ≤ Real.exp (((k : ℝ) - 1) / ((ℓ : ℝ) - 1) * Real.log ℓ) :=
  norm_inv_natCast_le_exp hk (padicValNat_le_div k hk)

/-- Legendre: `(ℓ − 1) v_ℓ(n!) ≤ n`. -/
theorem norm_inv_factorial_le (n : ℕ) :
    ‖((n.factorial : ℚ_[ℓ]))⁻¹‖ ≤ Real.exp ((n : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ) := by
  apply norm_inv_natCast_le_exp (Nat.factorial_ne_zero n)
  rw [le_div_iff₀ ell_sub_one_pos]
  have h := sub_one_mul_padicValNat_factorial (p := ℓ) n
  have h' : (ℓ - 1) * padicValNat ℓ n.factorial ≤ n := by rw [h]; exact Nat.sub_le _ _
  have h'' : (((ℓ - 1 : ℕ) : ℝ)) * (padicValNat ℓ n.factorial : ℝ) ≤ n := by exact_mod_cast h'
  have hc : (((ℓ - 1 : ℕ) : ℝ)) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub hℓ.out.one_lt.le]; simp
  rw [hc] at h''
  linarith

/-! ## Coefficient bounds -/

/-- `‖[t^k] f‖ ≤ C rᵏ` for every `k`. -/
def CoeffBound (f : PowerSeries ℚ_[ℓ]) (C r : ℝ) : Prop :=
  ∀ k : ℕ, ‖coeff k f‖ ≤ C * r ^ k

theorem CoeffBound.nonneg {f : PowerSeries ℚ_[ℓ]} {C r : ℝ} (h : CoeffBound f C r) : 0 ≤ C := by
  have := h 0
  simp only [pow_zero, mul_one] at this
  exact (norm_nonneg _).trans this

theorem CoeffBound.mul {f g : PowerSeries ℚ_[ℓ]} {C₁ C₂ r : ℝ} (hr : 0 ≤ r)
    (hf : CoeffBound f C₁ r) (hg : CoeffBound g C₂ r) : CoeffBound (f * g) (C₁ * C₂) r := by
  intro k
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
  · exact mul_nonneg (mul_nonneg hf.nonneg hg.nonneg) (pow_nonneg hr _)
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [norm_mul]
    calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ (C₁ * r ^ x.1) * (C₂ * r ^ x.2) :=
          mul_le_mul (hf _) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf _))
      _ = C₁ * C₂ * r ^ k := by rw [← hx, pow_add]; ring

theorem CoeffBound.one {r : ℝ} (hr : 0 ≤ r) : CoeffBound (1 : PowerSeries ℚ_[ℓ]) 1 r := by
  intro k
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero, one_mul]; exact pow_nonneg hr _

theorem CoeffBound.pow {f : PowerSeries ℚ_[ℓ]} {C r : ℝ} (hr : 0 ≤ r) (hf : CoeffBound f C r)
    (n : ℕ) : CoeffBound (f ^ n) (C ^ n) r := by
  induction n with
  | zero => simpa using CoeffBound.one hr
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hr hf

theorem CoeffBound.prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℚ_[ℓ]} {C : ι → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, CoeffBound (f i) (C i) r) :
    CoeffBound (∏ i ∈ s, f i) (∏ i ∈ s, C i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffBound.one hr
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul hr
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem CoeffBound.C_mul {f : PowerSeries ℚ_[ℓ]} {C r : ℝ} (hf : CoeffBound f C r) {c : ℚ_[ℓ]}
    (hc : ‖c‖ ≤ 1) : CoeffBound (PowerSeries.C c * f) C r := by
  intro k
  rw [coeff_C_mul, norm_mul]
  calc ‖c‖ * ‖coeff k f‖ ≤ 1 * ‖coeff k f‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ C * r ^ k := by rw [one_mul]; exact hf k

theorem CoeffBound.natCast_mul {f : PowerSeries ℚ_[ℓ]} {C r : ℝ} (hf : CoeffBound f C r)
    (n : ℕ) : CoeffBound ((n : PowerSeries ℚ_[ℓ]) * f) C r := by
  have : (n : PowerSeries ℚ_[ℓ]) = PowerSeries.C (n : ℚ_[ℓ]) := by simp
  rw [this]
  exact hf.C_mul (norm_natCast_le_one n)

theorem CoeffBound.mono {f : PowerSeries ℚ_[ℓ]} {C C' r r' : ℝ} (hf : CoeffBound f C r)
    (hC : C ≤ C') (hr : 0 ≤ r) (hr' : r ≤ r') : CoeffBound f C' r' := by
  intro k
  calc ‖coeff k f‖ ≤ C * r ^ k := hf k
    _ ≤ C' * r' ^ k := mul_le_mul hC (pow_le_pow_left₀ hr hr' k) (pow_nonneg hr _)
        (hf.nonneg.trans hC)

/-! ## Ultrametric determinant bound -/

theorem norm_det_le_prod {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℚ_[ℓ])
    (b : n → ℝ) (hb : ∀ i j, ‖N i j‖ ≤ b j) : ‖N.det‖ ≤ ∏ j, b j := by
  have hb0 : ∀ j, 0 ≤ b j := fun j => (norm_nonneg _).trans (hb j j)
  rw [Matrix.det_apply']
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Finset.prod_nonneg (fun j _ => hb0 j))
  intro σ _
  rw [norm_mul, norm_prod]
  calc ‖(((Equiv.Perm.sign σ : ℤ) : ℚ_[ℓ]))‖ * ∏ i, ‖N (σ i) i‖ ≤ 1 * ∏ i, b i :=
        mul_le_mul (norm_intCast_le_one _) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
          (fun i _ => hb _ _)) (Finset.prod_nonneg (fun i _ => norm_nonneg _)) zero_le_one
    _ = ∏ j, b j := one_mul _

end RidoutPadic.Analytic
