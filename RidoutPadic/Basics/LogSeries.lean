import RidoutPadic.Statements

/-!
# The `ℓ`-adic logarithm series (paper, §2)

Norm bounds for `1/m` and `1/n!` in `ℚ_[ℓ]`, convergence of the log series on `‖x − 1‖ < 1`, the coefficient
bounds for powers of the formal series `log(1 + X)`, and evaluation of those powers at `y = x − 1`.
-/

namespace RidoutPadic.Basics

open scoped BigOperators Nat
open Filter Topology

noncomputable section

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- `θ = ℓ^{1/(ℓ−1)}`. -/
def theta (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1))

lemma one_lt_ell : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt

lemma ell_sub_one_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith [one_lt_ell (ℓ := ℓ)]

lemma one_le_theta : 1 ≤ theta ℓ :=
  Real.one_le_rpow (one_lt_ell (ℓ := ℓ)).le (by have := ell_sub_one_pos (ℓ := ℓ); positivity)

lemma theta_pos : 0 < theta ℓ := lt_of_lt_of_le one_pos one_le_theta

lemma theta_pow_sub_one : theta ℓ ^ (ℓ - 1) = (ℓ : ℝ) := by
  have h1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub hℓ.out.one_lt.le]; simp
  rw [theta, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h1,
    div_mul_cancel₀ _ (ell_sub_one_pos (ℓ := ℓ)).ne', Real.rpow_one]

lemma ell_pow_eq_theta_pow (a : ℕ) : (ℓ : ℝ) ^ a = theta ℓ ^ ((ℓ - 1) * a) := by
  rw [pow_mul, theta_pow_sub_one]

/-- `‖m⁻¹‖ = ℓ^{v_ℓ(m)}`. -/
lemma norm_natCast_inv (m : ℕ) (hm : m ≠ 0) :
    ‖((m : ℚ_[ℓ]))⁻¹‖ = (ℓ : ℝ) ^ (padicValNat ℓ m) := by
  have hm' : (m : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hm
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hm', Padic.valuation_natCast, zpow_neg, inv_inv,
    zpow_natCast]

lemma norm_natCast_inv_le_theta_pow (m b : ℕ) (hm : m ≠ 0) (h : (ℓ - 1) * padicValNat ℓ m ≤ b) :
    ‖((m : ℚ_[ℓ]))⁻¹‖ ≤ theta ℓ ^ b := by
  rw [norm_natCast_inv m hm, ell_pow_eq_theta_pow]
  exact pow_le_pow_right₀ one_le_theta h

/-- Bernoulli: `1 + (ℓ − 1) a ≤ ℓ^a`. -/
lemma one_add_mul_le_ell_pow (a : ℕ) : 1 + (ℓ - 1) * a ≤ ℓ ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : 1 ≤ ℓ ^ a := Nat.one_le_pow _ _ hℓ.out.pos
    have h2 : 2 ≤ ℓ := hℓ.out.two_le
    calc 1 + (ℓ - 1) * (a + 1) = (1 + (ℓ - 1) * a) + (ℓ - 1) := by ring
      _ ≤ ℓ ^ a + (ℓ - 1) * ℓ ^ a := by
          have : (ℓ - 1) ≤ (ℓ - 1) * ℓ ^ a := Nat.le_mul_of_pos_right _ h1
          omega
      _ = ℓ ^ (a + 1) := by
          have h3 : 1 ≤ ℓ := by omega
          rw [pow_succ]
          zify [h3]
          ring

/-- `(ℓ − 1) v_ℓ(m) ≤ m − 1` for `m ≥ 1`. -/
lemma sub_one_mul_padicValNat_le (m : ℕ) (hm : m ≠ 0) : (ℓ - 1) * padicValNat ℓ m ≤ m - 1 := by
  have hdvd : ℓ ^ padicValNat ℓ m ∣ m := pow_padicValNat_dvd
  have hle : ℓ ^ padicValNat ℓ m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
  have := one_add_mul_le_ell_pow (ℓ := ℓ) (padicValNat ℓ m)
  omega

/-- `‖1/m‖ ≤ θ^{m−1}`. -/
lemma norm_natCast_inv_le (m : ℕ) (hm : m ≠ 0) : ‖((m : ℚ_[ℓ]))⁻¹‖ ≤ theta ℓ ^ (m - 1) :=
  norm_natCast_inv_le_theta_pow m _ hm (sub_one_mul_padicValNat_le m hm)

/-- `‖1/n!‖ ≤ θ^n` (Legendre). -/
lemma norm_factorial_inv_le (n : ℕ) : ‖((n ! : ℕ) : ℚ_[ℓ])⁻¹‖ ≤ theta ℓ ^ n := by
  refine norm_natCast_inv_le_theta_pow _ _ (Nat.factorial_ne_zero n) ?_
  rw [sub_one_mul_padicValNat_factorial]
  omega

/-- `‖1/m‖ ≤ m`. -/
lemma norm_natCast_inv_le_self (m : ℕ) (hm : m ≠ 0) : ‖((m : ℚ_[ℓ]))⁻¹‖ ≤ m := by
  rw [norm_natCast_inv m hm]
  have hdvd : ℓ ^ padicValNat ℓ m ∣ m := pow_padicValNat_dvd
  have hle : ℓ ^ padicValNat ℓ m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
  exact_mod_cast hle

lemma norm_natCast_le_one' (k : ℕ) : ‖(k : ℚ_[ℓ])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := ℓ) (k : ℤ)

/-! ## The log series -/

/-- The terms of the log series. -/
def logTerm (x : ℚ_[ℓ]) (n : ℕ) : ℚ_[ℓ] := (-1 : ℚ_[ℓ]) ^ n * (x - 1) ^ (n + 1) / ((n : ℚ_[ℓ]) + 1)

lemma norm_logTerm (x : ℚ_[ℓ]) (n : ℕ) :
    ‖logTerm x n‖ = ‖x - 1‖ ^ (n + 1) * ‖(((n + 1 : ℕ) : ℚ_[ℓ]))⁻¹‖ := by
  rw [logTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow]
  push_cast
  rfl

lemma norm_logTerm_le (x : ℚ_[ℓ]) (n : ℕ) : ‖logTerm x n‖ ≤ ‖x - 1‖ ^ (n + 1) * (n + 1 : ℕ) := by
  rw [norm_logTerm]
  gcongr
  exact norm_natCast_inv_le_self _ (Nat.succ_ne_zero n)

lemma summable_logTerm (x : ℚ_[ℓ]) (hx : ‖x - 1‖ < 1) : Summable (logTerm x) := by
  refine Summable.of_norm_bounded (g := fun n => ‖x - 1‖ ^ (n + 1) * ((n + 1 : ℕ) : ℝ)) ?_
    (norm_logTerm_le x)
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ‖x - 1‖)
    (by rwa [norm_norm])
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr fun n => ?_
  simp only [pow_one]
  push_cast
  ring

theorem logSeries_hasSum (x : ℚ_[ℓ]) (hx : ‖x - 1‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℚ_[ℓ]) ^ n * (x - 1) ^ (n + 1) / ((n : ℚ_[ℓ]) + 1))
      (padicLogOne ℓ x) :=
  (summable_logTerm x hx).hasSum

/-! ## Powers of the formal logarithm -/

/-- `c(n, e) = [t^e] log(1+t)^n ∈ ℚ`. -/
def logPowCoeff (n e : ℕ) : ℚ := PowerSeries.coeff e (PowerSeries.log ℚ ^ n)

lemma logPowCoeff_zero_left (e : ℕ) : logPowCoeff 0 e = if e = 0 then 1 else 0 := by
  simp [logPowCoeff, PowerSeries.coeff_one]

lemma logPowCoeff_one (e : ℕ) :
    logPowCoeff 1 e = if e = 0 then 0 else (-1 : ℚ) ^ (e + 1) / e := by
  simp [logPowCoeff]

lemma logPowCoeff_succ (n e : ℕ) :
    logPowCoeff (n + 1) e =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, logPowCoeff n p.1 * logPowCoeff 1 p.2 := by
  rw [logPowCoeff, pow_succ, PowerSeries.coeff_mul]
  simp only [logPowCoeff, pow_one]

lemma logPowCoeff_eq_zero_of_lt {n e : ℕ} (h : e < n) : logPowCoeff n e = 0 := by
  obtain ⟨g, hg⟩ : (PowerSeries.X : PowerSeries ℚ) ∣ PowerSeries.log ℚ :=
    PowerSeries.X_dvd_iff.mpr PowerSeries.constantCoeff_log
  rw [logPowCoeff, hg, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

lemma norm_logPowCoeff_one_mul_theta (e : ℕ) :
    ‖((logPowCoeff 1 e : ℚ) : ℚ_[ℓ])‖ * theta ℓ ≤ theta ℓ ^ e := by
  rw [logPowCoeff_one]
  split_ifs with he
  · simp only [Rat.cast_zero, norm_zero, zero_mul]; exact (pow_pos theta_pos _).le
  · have : ‖(((-1 : ℚ) ^ (e + 1) / e : ℚ) : ℚ_[ℓ])‖ = ‖((e : ℚ_[ℓ]))⁻¹‖ := by
      push_cast
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [this]
    calc ‖((e : ℚ_[ℓ]))⁻¹‖ * theta ℓ ≤ theta ℓ ^ (e - 1) * theta ℓ := by
          exact mul_le_mul_of_nonneg_right (norm_natCast_inv_le e he) theta_pos.le
      _ = theta ℓ ^ e := by rw [← pow_succ]; congr 1; omega

/-- `‖c(n, e)‖ ≤ θ^{e − n}`. -/
lemma norm_logPowCoeff_mul_theta (n e : ℕ) :
    ‖((logPowCoeff n e : ℚ) : ℚ_[ℓ])‖ * theta ℓ ^ n ≤ theta ℓ ^ e := by
  induction n generalizing e with
  | zero =>
    rw [logPowCoeff_zero_left]
    split_ifs
    · simpa using one_le_pow₀ one_le_theta
    · simp only [Rat.cast_zero, norm_zero, zero_mul]; exact (pow_pos theta_pos _).le
  | succ n ih =>
    have hpos : 0 < theta ℓ ^ (n + 1) := pow_pos theta_pos _
    rw [logPowCoeff_succ, Rat.cast_sum, ← le_div_iff₀ hpos]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (pow_pos theta_pos _).le hpos.le) ?_
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [le_div_iff₀ hpos, Rat.cast_mul, norm_mul, ← hp]
    calc ‖((logPowCoeff n p.1 : ℚ) : ℚ_[ℓ])‖ * ‖((logPowCoeff 1 p.2 : ℚ) : ℚ_[ℓ])‖ *
          theta ℓ ^ (n + 1)
        = (‖((logPowCoeff n p.1 : ℚ) : ℚ_[ℓ])‖ * theta ℓ ^ n) *
            (‖((logPowCoeff 1 p.2 : ℚ) : ℚ_[ℓ])‖ * theta ℓ) := by ring
      _ ≤ theta ℓ ^ p.1 * theta ℓ ^ p.2 :=
          mul_le_mul (ih p.1) (norm_logPowCoeff_one_mul_theta p.2)
            (mul_nonneg (norm_nonneg _) theta_pos.le) (pow_pos theta_pos _).le
      _ = theta ℓ ^ (p.1 + p.2) := (pow_add _ _ _).symm

lemma norm_logPowCoeff_term_le (n e : ℕ) (y : ℚ_[ℓ]) :
    ‖((logPowCoeff n e : ℚ) : ℚ_[ℓ]) * y ^ e‖ ≤ (theta ℓ * ‖y‖) ^ e := by
  rw [norm_mul, norm_pow, mul_pow]
  gcongr
  calc ‖((logPowCoeff n e : ℚ) : ℚ_[ℓ])‖
      ≤ ‖((logPowCoeff n e : ℚ) : ℚ_[ℓ])‖ * theta ℓ ^ n :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one_le_theta)
    _ ≤ _ := norm_logPowCoeff_mul_theta n e

lemma summable_norm_logPowCoeff_term (n : ℕ) (y : ℚ_[ℓ]) (hq : theta ℓ * ‖y‖ < 1) :
    Summable (fun e => ‖((logPowCoeff n e : ℚ) : ℚ_[ℓ]) * y ^ e‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => norm_logPowCoeff_term_le n e y)
    (summable_geometric_of_lt_one (by have := theta_pos (ℓ := ℓ); positivity) hq)

/-- The log series as the evaluation of the formal series `log(1 + X)` at `x − 1`. -/
lemma hasSum_logPowCoeff_one (x : ℚ_[ℓ]) (hx : ‖x - 1‖ < 1) :
    HasSum (fun e => ((logPowCoeff 1 e : ℚ) : ℚ_[ℓ]) * (x - 1) ^ e) (padicLogOne ℓ x) := by
  rw [← hasSum_nat_add_iff' 1]
  convert logSeries_hasSum x hx using 1
  · funext n
    rw [logPowCoeff_one, if_neg (Nat.succ_ne_zero n)]
    push_cast
    ring
  · simp [logPowCoeff_one]

lemma norm_sub_one_lt_one_of (x : ℚ_[ℓ]) (hq : theta ℓ * ‖x - 1‖ < 1) : ‖x - 1‖ < 1 :=
  lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) one_le_theta) hq

/-- Evaluation of `log(1 + X)^n` at `x − 1` is `(log x)^n`. -/
lemma hasSum_logPowCoeff (x : ℚ_[ℓ]) (hq : theta ℓ * ‖x - 1‖ < 1) (n : ℕ) :
    HasSum (fun e => ((logPowCoeff n e : ℚ) : ℚ_[ℓ]) * (x - 1) ^ e) (padicLogOne ℓ x ^ n) := by
  have hx : ‖x - 1‖ < 1 := norm_sub_one_lt_one_of x hq
  induction n with
  | zero =>
    simp only [logPowCoeff_zero_left, pow_zero]
    convert hasSum_ite_eq 0 (1 : ℚ_[ℓ]) using 1
    funext e
    split_ifs with he
    · subst he; simp
    · simp
  | succ n ih =>
    have hs := (summable_norm_logPowCoeff_term (n + 1) (x - 1) hq).of_norm
    convert hs.hasSum using 1
    have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_logPowCoeff_term n (x - 1) hq) (summable_norm_logPowCoeff_term 1 (x - 1) hq)
    rw [pow_succ, ← ih.tsum_eq, ← (hasSum_logPowCoeff_one x hx).tsum_eq, h1]
    congr 1
    funext e
    rw [logPowCoeff_succ, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    push_cast
    ring

/-! ## The formal identity `exp(k log(1 + X)) = (1 + X)^k` -/

lemma coeff_one_add_X_pow (k e : ℕ) :
    PowerSeries.coeff e ((1 + PowerSeries.X : PowerSeries ℚ) ^ k) = (k.choose e : ℚ) := by
  have hright : (1 + PowerSeries.X : PowerSeries ℚ) ^ k =
      (((1 : Polynomial ℚ) + Polynomial.X) ^ k : Polynomial ℚ) := by
    simp
  rw [hright, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

lemma formal_exp_log (k e : ℕ) :
    ∑ n ∈ Finset.range (e + 1), (k : ℚ) ^ n / (n ! : ℚ) * logPowCoeff n e = (k.choose e : ℚ) := by
  have hsub := PowerSeries.HasSubst.log (A := ℚ)
  have h1 : PowerSeries.subst (PowerSeries.log ℚ)
      (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ)) = (1 + PowerSeries.X) ^ k := by
    rw [← PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.subst_pow hsub,
      PowerSeries.subst_exp_log]
  have h2 := congrArg (PowerSeries.coeff e) h1
  rw [PowerSeries.coeff_subst' hsub, coeff_one_add_X_pow] at h2
  rw [← h2, finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1))]
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, logPowCoeff, div_eq_mul_inv]
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hne
    apply hn
    have : logPowCoeff n e = 0 := logPowCoeff_eq_zero_of_lt (by omega)
    rw [logPowCoeff] at this
    simp [this]

end

end RidoutPadic.Basics
