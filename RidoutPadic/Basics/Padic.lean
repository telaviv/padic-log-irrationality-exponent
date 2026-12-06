import RidoutPadic.Basics.LogSeries

/-!
# paper, §2 (ii), (iii): isometry, exponential identity, `r^N ≡ 1`
-/

namespace RidoutPadic.Basics

open scoped BigOperators Nat
open Filter Topology

noncomputable section

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The disc `𝔇_ℓ`: `‖x − 1‖ ≤ ℓ^{−v}` with `(ℓ − 1) v > 1` gives `θ ‖x − 1‖ < 1`. -/
lemma theta_mul_lt_one (x : ℚ_[ℓ]) (v : ℕ) (hv : 1 < ((ℓ : ℝ) - 1) * v)
    (hx : ‖x - 1‖ ≤ (ℓ : ℝ) ^ (-(v : ℤ))) : theta ℓ * ‖x - 1‖ < 1 := by
  have hℓ1 := one_lt_ell (ℓ := ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hs := ell_sub_one_pos (ℓ := ℓ)
  calc theta ℓ * ‖x - 1‖ ≤ theta ℓ * (ℓ : ℝ) ^ (-(v : ℤ)) :=
        mul_le_mul_of_nonneg_left hx theta_pos.le
    _ = (ℓ : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1) + (-(v : ℝ))) := by
        rw [theta, Real.rpow_add hℓ0, ← Real.rpow_intCast]
        push_cast
        rfl
    _ < 1 := by
        apply Real.rpow_lt_one_of_one_lt_of_neg hℓ1
        have : (1 : ℝ) / ((ℓ : ℝ) - 1) < v := by
          rw [div_lt_iff₀ hs]; linarith
        linarith

/-- (ii) Isometry: `‖log x‖ = ‖x − 1‖` on `θ ‖x − 1‖ < 1`. -/
theorem norm_padicLogOne (x : ℚ_[ℓ]) (hq : theta ℓ * ‖x - 1‖ < 1) :
    ‖padicLogOne ℓ x‖ = ‖x - 1‖ := by
  have hx := norm_sub_one_lt_one_of x hq
  have hs := logSeries_hasSum x hx
  have ht : HasSum (fun n => logTerm x (n + 1)) (padicLogOne ℓ x - (x - 1)) := by
    have := (hasSum_nat_add_iff' 1).mpr hs
    simpa [logTerm] using this
  set ρ := ‖x - 1‖ with hρdef
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hθρ : 0 ≤ theta ℓ * ρ := mul_nonneg theta_pos.le hρ0
  have hbound : ∀ n, ‖logTerm x (n + 1)‖ ≤ ρ * (theta ℓ * ρ) := by
    intro n
    rw [norm_logTerm]
    have h1 : ‖(((n + 1 + 1 : ℕ) : ℚ_[ℓ]))⁻¹‖ ≤ theta ℓ ^ (n + 1) := by
      simpa using norm_natCast_inv_le (ℓ := ℓ) (n + 1 + 1) (by omega)
    calc ρ ^ (n + 1 + 1) * ‖(((n + 1 + 1 : ℕ) : ℚ_[ℓ]))⁻¹‖
        ≤ ρ ^ (n + 1 + 1) * theta ℓ ^ (n + 1) := by gcongr
      _ = ρ * (theta ℓ * ρ) ^ (n + 1) := by ring
      _ ≤ ρ * (theta ℓ * ρ) := by
          gcongr
          exact pow_le_of_le_one hθρ hq.le (by omega)
  have htail : ‖padicLogOne ℓ x - (x - 1)‖ ≤ ρ * (theta ℓ * ρ) := by
    rw [← ht.tsum_eq]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hρ0 hθρ) hbound
  by_cases hρ : ρ = 0
  · have hx1 : x - 1 = 0 := norm_eq_zero.mp hρ
    have : padicLogOne ℓ x = 0 := by
      unfold padicLogOne
      simp [hx1]
    rw [this, norm_zero, hρ]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ)
    refine Padic.norm_eq_of_norm_sub_lt_right (lt_of_le_of_lt htail ?_)
    calc ρ * (theta ℓ * ρ) < ρ * 1 := mul_lt_mul_of_pos_left hq hρpos
      _ = ρ := mul_one ρ

/-- (ii) The exponential identity `Σ_n (k log x)ⁿ / n! = x^k` on `θ ‖x − 1‖ < 1`. -/
theorem exp_padicLogOne (x : ℚ_[ℓ]) (hq : theta ℓ * ‖x - 1‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ => ((k : ℚ_[ℓ]) * padicLogOne ℓ x) ^ n / (n.factorial : ℚ_[ℓ])) (x ^ k) := by
  set y := x - 1 with hy
  set t := theta ℓ * ‖y‖ with htdef
  have ht0 : 0 ≤ t := mul_nonneg theta_pos.le (norm_nonneg _)
  set s := Real.sqrt t with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    rw [hsdef, Real.sqrt_lt' one_pos]; simpa using hq
  have hss : s * s = t := Real.mul_self_sqrt ht0
  let d : ℕ → ℕ → ℚ := fun n e => (k : ℚ) ^ n / (n ! : ℚ) * logPowCoeff n e
  let F : ℕ × ℕ → ℚ_[ℓ] := fun p => ((d p.1 p.2 : ℚ) : ℚ_[ℓ]) * y ^ p.2
  have hF0 : ∀ n e, e < n → F (n, e) = 0 := by
    intro n e h
    simp [F, d, logPowCoeff_eq_zero_of_lt h]
  have hFb : ∀ n e, ‖F (n, e)‖ ≤ t ^ e := by
    intro n e
    have h1 : ‖(k : ℚ_[ℓ])‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one' k)
    have h2 : ‖((n ! : ℕ) : ℚ_[ℓ])⁻¹‖ ≤ theta ℓ ^ n := norm_factorial_inv_le n
    have h3 := norm_logPowCoeff_mul_theta (ℓ := ℓ) n e
    have hF : F (n, e) =
        (k : ℚ_[ℓ]) ^ n * ((n ! : ℕ) : ℚ_[ℓ])⁻¹ * ((logPowCoeff n e : ℚ) : ℚ_[ℓ]) * y ^ e := by
      simp only [F, d]
      push_cast
      ring
    rw [hF, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, htdef, mul_pow]
    calc ‖(k : ℚ_[ℓ])‖ ^ n * ‖((n ! : ℕ) : ℚ_[ℓ])⁻¹‖ * ‖((logPowCoeff n e : ℚ) : ℚ_[ℓ])‖ * ‖y‖ ^ e
        ≤ 1 * theta ℓ ^ n * ‖((logPowCoeff n e : ℚ) : ℚ_[ℓ])‖ * ‖y‖ ^ e := by gcongr
      _ = (‖((logPowCoeff n e : ℚ) : ℚ_[ℓ])‖ * theta ℓ ^ n) * ‖y‖ ^ e := by ring
      _ ≤ theta ℓ ^ e * ‖y‖ ^ e := by gcongr
  have hFb' : ∀ p : ℕ × ℕ, ‖F p‖ ≤ s ^ p.1 * s ^ p.2 := by
    rintro ⟨n, e⟩
    by_cases hne : e < n
    · rw [hF0 n e hne, norm_zero]; positivity
    · refine (hFb n e).trans ?_
      rw [← hss, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0 hs1.le (by omega))
        (pow_nonneg hs0 _)
  have hgeo : Summable (fun n : ℕ => s ^ n) := summable_geometric_of_lt_one hs0 hs1
  have hFs : Summable (fun p => ‖F p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFb'
      (Summable.mul_of_nonneg hgeo hgeo (fun _ => pow_nonneg hs0 _) (fun _ => pow_nonneg hs0 _))
  have hF : HasSum F (∑' p, F p) := hFs.of_norm.hasSum
  -- sum over `e` first
  have hA : HasSum (fun n : ℕ => ((k : ℚ_[ℓ]) * padicLogOne ℓ x) ^ n / (n.factorial : ℚ_[ℓ]))
      (∑' p, F p) := by
    refine hF.prod_fiberwise fun n => ?_
    have := (hasSum_logPowCoeff x hq n).mul_left ((k : ℚ_[ℓ]) ^ n / (n.factorial : ℚ_[ℓ]))
    convert this using 1
    · funext e
      simp only [F, d]
      push_cast
      ring
    · ring
  -- sum over `n` first
  have hB : HasSum (fun e : ℕ => ((k.choose e : ℕ) : ℚ_[ℓ]) * y ^ e) (∑' p, F p) := by
    have hF' : HasSum (F ∘ Equiv.prodComm ℕ ℕ) (∑' p, F p) := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF
    refine hF'.prod_fiberwise fun e => ?_
    have hfin : HasSum (fun n : ℕ => F (n, e)) (∑ n ∈ Finset.range (e + 1), F (n, e)) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      exact hF0 n e (by omega)
    have hval : ∑ n ∈ Finset.range (e + 1), F (n, e) = ((k.choose e : ℕ) : ℚ_[ℓ]) * y ^ e := by
      simp only [F]
      rw [← Finset.sum_mul, ← Rat.cast_sum]
      simp only [d]
      rw [formal_exp_log]
      push_cast
      rfl
    rw [← hval]
    exact hfin
  have hC : HasSum (fun e : ℕ => ((k.choose e : ℕ) : ℚ_[ℓ]) * y ^ e) (x ^ k) := by
    have hfin : HasSum (fun e : ℕ => ((k.choose e : ℕ) : ℚ_[ℓ]) * y ^ e)
        (∑ e ∈ Finset.range (k + 1), ((k.choose e : ℕ) : ℚ_[ℓ]) * y ^ e) := by
      refine hasSum_sum_of_ne_finset_zero fun e he => ?_
      rw [Finset.mem_range, not_lt] at he
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    convert hfin using 1
    have : x = y + 1 := by rw [hy]; ring
    rw [this, add_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [one_pow, mul_one]
    ring
  rw [hB.unique hC] at hA
  exact hA

/-! ## (iii) `r^{N_ℓ} ≡ 1` -/

lemma int_sq_mod_eight (a : ℤ) (ha : ¬ (2 : ℤ) ∣ a) : a ^ 2 % 8 = 1 := by
  have h8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by
    rw [pow_two, pow_two, Int.mul_emod]
  rw [this]
  rcases h8 with h | h | h | h <;> rw [h] <;> norm_num

theorem pow_logIndex_sub_one (r : ℚ) (hnum : ¬ (ℓ : ℤ) ∣ r.num) (hden : ¬ ℓ ∣ r.den) :
    ‖(r : ℚ_[ℓ]) ^ logIndex ℓ - 1‖ ≤ (ℓ : ℝ) ^ (-((if ℓ = 2 then 3 else 1 : ℕ) : ℤ)) := by
  have hden0 : (r.den : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast r.den_nz
  have hdenN : ‖(r.den : ℚ_[ℓ])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr hden
  have hkey : ∀ N : ℕ, (r : ℚ_[ℓ]) ^ N - 1 =
      (((r.num ^ N - (r.den : ℤ) ^ N : ℤ)) : ℚ_[ℓ]) / (r.den : ℚ_[ℓ]) ^ N := by
    intro N
    rw [Rat.cast_def]
    push_cast
    rw [div_pow, eq_div_iff (pow_ne_zero _ hden0), sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hden0),
      one_mul]
  rw [hkey, norm_div, norm_pow, hdenN, one_pow, div_one, Padic.norm_int_le_pow_iff_dvd]
  by_cases h2 : ℓ = 2
  · subst h2
    simp only [logIndex, ite_true]
    have ha : ¬ (2 : ℤ) ∣ r.num := by exact_mod_cast hnum
    have hb : ¬ (2 : ℤ) ∣ (r.den : ℤ) := by exact_mod_cast hden
    have h1 := int_sq_mod_eight _ ha
    have h2 := int_sq_mod_eight _ hb
    generalize r.num ^ 2 = A at *
    generalize (r.den : ℤ) ^ 2 = B at *
    push_cast
    omega
  · simp only [logIndex, h2, ite_false, pow_one]
    have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
    have hca : IsCoprime r.num (ℓ : ℤ) :=
      ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hnum).symm
    have hcb : IsCoprime (r.den : ℤ) (ℓ : ℤ) :=
      ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr (by exact_mod_cast hden)).symm
    have ha := Int.ModEq.pow_card_sub_one_eq_one hℓ.out hca
    have hb := Int.ModEq.pow_card_sub_one_eq_one hℓ.out hcb
    exact (hb.trans ha.symm).dvd

end

end RidoutPadic.Basics
