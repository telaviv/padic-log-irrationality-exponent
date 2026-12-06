import RidoutPadic.Analytic.Basic

/-!
# The exact `ℓ`-adic translation (paper, §2, Lemma 1.1 and Corollary 1.2)

For `a ∈ ℚ_ℓ` with `Σ (h a)ⁿ / n! = E` and `z = a + log(1+t)`, coefficientwise in `ℚ_ℓ[[t]]`
`E (1+t)^h z^k = Σ_{d ≥ k} h^{d−k}/(d−k)! z^d`; we prove the version multiplied by an arbitrary power series `D`.
The only formal input is Mathlib's `exp(log(1+X)) = 1 + X` (`PowerSeries.subst_exp_log`).
-/

namespace RidoutPadic.Analytic

open PowerSeries

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem coeff_log_pow_eq_zero {e i : ℕ} (h : e < i) :
    coeff e ((log ℚ_[ℓ]) ^ i) = 0 := by
  have hX : (X : ℚ_[ℓ]⟦X⟧) ∣ log ℚ_[ℓ] := by
    rw [X_dvd_iff]; exact constantCoeff_log
  obtain ⟨g, hg⟩ := pow_dvd_pow_of_dvd hX i
  rw [hg, coeff_X_pow_mul']
  simp [not_le.mpr h]

/-- The formal identity `[t^e] (1+t)^h = Σ_{i ≤ e} h^i/i! [t^e] log(1+t)^i`. -/
theorem coeff_one_add_X_pow (h e : ℕ) :
    coeff e ((1 + X : ℚ_[ℓ]⟦X⟧) ^ h) =
      ∑ i ∈ Finset.range (e + 1),
        coeff e ((log ℚ_[ℓ]) ^ i) * ((h : ℚ_[ℓ]) ^ i / (i.factorial : ℚ_[ℓ])) := by
  have h1 : (1 + X : ℚ_[ℓ]⟦X⟧) ^ h = (rescale (h : ℚ_[ℓ]) (exp ℚ_[ℓ])).subst (log ℚ_[ℓ]) := by
    rw [← exp_pow_eq_rescale_exp, subst_pow HasSubst.log, subst_exp_log]
  rw [h1, coeff_subst' HasSubst.log]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (e + 1))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [coeff_rescale, coeff_exp, smul_eq_mul]
    simp only [map_div₀, map_one, map_natCast]
    ring
  · intro i hi
    simp only [Function.mem_support] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hne
    apply hi
    rw [coeff_log_pow_eq_zero (by omega), smul_zero]

/-- The shifted exponential coefficient `g_i(n) = (ha)^{n−i}/(n−i)!` for `n ≥ i`, else `0`. -/
noncomputable def shiftedExpTerm (b : ℚ_[ℓ]) (i n : ℕ) : ℚ_[ℓ] :=
  if i ≤ n then b ^ (n - i) / ((n - i).factorial : ℚ_[ℓ]) else 0

theorem hasSum_shiftedExpTerm {b E : ℚ_[ℓ]}
    (hE : HasSum (fun n : ℕ => b ^ n / (n.factorial : ℚ_[ℓ])) E) (i : ℕ) :
    HasSum (shiftedExpTerm b i) E := by
  rw [← hasSum_nat_add_iff' i]
  have h0 : ∑ n ∈ Finset.range i, shiftedExpTerm b i n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_range] at hn
    simp [shiftedExpTerm, not_le.mpr hn]
  rw [h0, sub_zero]
  convert hE using 1
  funext n
  simp [shiftedExpTerm]

theorem coeff_add_log_pow (a : ℚ_[ℓ]) (n e : ℕ) :
    coeff e ((PowerSeries.C a + log ℚ_[ℓ]) ^ n) =
      ∑ m ∈ Finset.range (n + 1), a ^ (n - m) * (n.choose m : ℚ_[ℓ]) * coeff e ((log ℚ_[ℓ]) ^ m) := by
  rw [add_comm, add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have : (log ℚ_[ℓ]) ^ m * (PowerSeries.C a) ^ (n - m) * ((n.choose m : ℕ) : ℚ_[ℓ]⟦X⟧) =
      PowerSeries.C (a ^ (n - m) * (n.choose m : ℚ_[ℓ])) * (log ℚ_[ℓ]) ^ m := by
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [this, coeff_C_mul]

/-- paper, §2 (Lemma 2.1) with `k = 0`. -/
theorem hasSum_exp_coeff_pow {a E : ℚ_[ℓ]} {h : ℕ}
    (hE : HasSum (fun n : ℕ => ((h : ℚ_[ℓ]) * a) ^ n / (n.factorial : ℚ_[ℓ])) E) (e : ℕ) :
    HasSum (fun n : ℕ => (h : ℚ_[ℓ]) ^ n / (n.factorial : ℚ_[ℓ]) *
        coeff e ((PowerSeries.C a + log ℚ_[ℓ]) ^ n))
      (E * coeff e ((1 + X : ℚ_[ℓ]⟦X⟧) ^ h)) := by
  set c : ℕ → ℚ_[ℓ] := fun i => coeff e ((log ℚ_[ℓ]) ^ i) * ((h : ℚ_[ℓ]) ^ i / (i.factorial : ℚ_[ℓ]))
  have hsum : HasSum (fun n => ∑ i ∈ Finset.range (e + 1), c i * shiftedExpTerm ((h : ℚ_[ℓ]) * a) i n)
      (∑ i ∈ Finset.range (e + 1), c i * E) :=
    hasSum_sum (fun i _ => (hasSum_shiftedExpTerm hE i).mul_left (c i))
  have htarget : (∑ i ∈ Finset.range (e + 1), c i * E) = E * coeff e ((1 + X : ℚ_[ℓ]⟦X⟧) ^ h) := by
    rw [coeff_one_add_X_pow, ← Finset.sum_mul, mul_comm]
  rw [htarget] at hsum
  convert hsum using 1
  funext n
  -- both sides are sums over `range (n + e + 1)` of the same terms
  set f : ℕ → ℚ_[ℓ] := fun i => c i * shiftedExpTerm ((h : ℚ_[ℓ]) * a) i n
  have hR : ∑ i ∈ Finset.range (e + 1), f i = ∑ i ∈ Finset.range (n + e + 1), f i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    simp only [f, c]
    rw [coeff_log_pow_eq_zero (by omega)]
    ring
  have hL : ∑ i ∈ Finset.range (n + 1), f i = ∑ i ∈ Finset.range (n + e + 1), f i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    simp only [f, shiftedExpTerm, if_neg (show ¬ i ≤ n by omega), mul_zero]
  show _ = ∑ i ∈ Finset.range (e + 1), f i
  rw [hR, ← hL, coeff_add_log_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  obtain ⟨r, rfl⟩ : ∃ r, n = i + r := ⟨n - i, by omega⟩
  simp only [f, c, shiftedExpTerm, if_pos (show i ≤ i + r by omega), Nat.add_sub_cancel_left]
  have hfac := Nat.add_choose_mul_factorial_mul_factorial i r
  have hfac' : ((i + r).factorial : ℚ_[ℓ]) =
      ((i + r).choose i : ℚ_[ℓ]) * (i.factorial : ℚ_[ℓ]) * (r.factorial : ℚ_[ℓ]) := by
    rw [← Nat.choose_symm_add] at hfac; exact_mod_cast hfac.symm
  have hi0 : (i.factorial : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hr0 : (r.factorial : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hc0 : ((i + r).choose i : ℚ_[ℓ]) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [hfac']
  field_simp
  ring

/-- paper, §2 (Lemma 2.1) / Corollary 1.2, multiplied by an arbitrary power series `D`: with
`c_d = h^{d−k}/(d−k)!` (`0` for `d < k`),
`Σ_d c_d [t^s] (D z^d) = [t^s] (D · E (1+t)^h z^k)`. -/
theorem hasSum_exp_coeff_mul {a E : ℚ_[ℓ]} {h : ℕ}
    (hE : HasSum (fun n : ℕ => ((h : ℚ_[ℓ]) * a) ^ n / (n.factorial : ℚ_[ℓ])) E)
    (k : ℕ) (D : ℚ_[ℓ]⟦X⟧) (s : ℕ) :
    HasSum (fun d : ℕ => (if k ≤ d then (h : ℚ_[ℓ]) ^ (d - k) / ((d - k).factorial : ℚ_[ℓ]) else 0) *
        coeff s (D * (PowerSeries.C a + log ℚ_[ℓ]) ^ d))
      (coeff s (D * (PowerSeries.C E * (1 + X) ^ h * (PowerSeries.C a + log ℚ_[ℓ]) ^ k))) := by
  set z : ℚ_[ℓ]⟦X⟧ := PowerSeries.C a + log ℚ_[ℓ]
  set P : ℚ_[ℓ]⟦X⟧ := D * z ^ k
  -- Step 2: the convolution with `P`
  have h2 : HasSum (fun n : ℕ => (h : ℚ_[ℓ]) ^ n / (n.factorial : ℚ_[ℓ]) * coeff s (P * z ^ n))
      (coeff s (P * (PowerSeries.C E * (1 + X) ^ h))) := by
    have hterm : ∀ p : ℕ × ℕ, HasSum
        (fun n : ℕ => coeff p.1 P * ((h : ℚ_[ℓ]) ^ n / (n.factorial : ℚ_[ℓ]) * coeff p.2 (z ^ n)))
        (coeff p.1 P * (E * coeff p.2 ((1 + X : ℚ_[ℓ]⟦X⟧) ^ h))) :=
      fun p => (hasSum_exp_coeff_pow hE p.2).mul_left _
    have := hasSum_sum (s := Finset.HasAntidiagonal.antidiagonal s) (fun p _ => hterm p)
    convert this using 1
    · funext n
      rw [coeff_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    · rw [coeff_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [coeff_C_mul]
  -- Step 3: shift the index by `k`
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ d ∈ Finset.range k, (if k ≤ d then (h : ℚ_[ℓ]) ^ (d - k) /
      ((d - k).factorial : ℚ_[ℓ]) else 0) * coeff s (D * z ^ d) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_range] at hd
    simp [not_le.mpr hd]
  rw [h0, sub_zero]
  have htgt : D * (PowerSeries.C E * (1 + X) ^ h * z ^ k) = P * (PowerSeries.C E * (1 + X) ^ h) := by
    simp only [P]; ring
  rw [htgt]
  convert h2 using 1
  funext n
  rw [if_pos (by omega), Nat.add_sub_cancel]
  congr 2
  simp only [P]
  ring

end RidoutPadic.Analytic
