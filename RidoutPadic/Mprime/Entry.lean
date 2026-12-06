-- Adapted from r52367950-max/rational-log-irrationality (Apache-2.0), files
-- OAI/NumberTheory/PiExponent/Approximation/MatrixArithmetic.lean and Arithmetic.lean; modified.
import RidoutPadic.Interface

/-!
# The rational entry and the cleared entry (paper, §6, [R] (3.1))

* `ratEntry_eq_binomial`: `[t^s u^β] (y(1+t))^h ∏ (cᵢ + Gᵢ + uᵢ)^{αᵢ} = ∏ binom(αᵢ, βᵢ) ·
  [t^s] (y(1+t))^h ∏ (cᵢ + Gᵢ)^{αᵢ − βᵢ}` (zero unless `β ≤ α`).
* `clearedMinor_eq`: for `β ≤ α` the cleared entry is
  `D_H · ∏ binom(αᵢ, βᵢ) · [t^s] R₁^{jh} R₂^{(K−1−j)h} (1+t)^h ∏ (j pᵢ + qᵢ Gᵢ)^{αᵢ−βᵢ}`.
-/

open OAI.PiExponent

namespace RidoutPadic.Mprime

noncomputable section

open scoped BigOperators

theorem ratEntry_eq_binomial {m : ℕ} (y : ℚ) (c : Fin m → ℚ) (G : Fin m → Polynomial ℚ)
    (s : ℕ) (b : Fin m → ℕ) (h : ℕ) (a : Fin m → ℕ) :
    ratEntry y c G s b h a =
      (∏ i, ((a i).choose (b i) : ℚ)) *
        (((Polynomial.C y * (1 + Polynomial.X)) ^ h *
          ∏ i, (Polynomial.C (c i) + G i) ^ (a i - b i)).coeff s) := by
  classical
  have hexp := RowTranslation.shiftCoefficient_eq
    (fun i => Polynomial.C (c i) + G i)
    (InterpolationMatrix.exponentVector b) (InterpolationMatrix.exponentVector a)
  rw [RowTranslation.shiftCoefficient, RowTranslation.shift_monomial_one] at hexp
  simp only [InterpolationMatrix.exponentVector_apply] at hexp
  have hp : (MvPolynomial.C ((Polynomial.C y * (1 + Polynomial.X)) ^ h) *
      ∏ i, (MvPolynomial.C (Polynomial.C (c i) + G i) + MvPolynomial.X i) ^ a i).coeff
        (InterpolationMatrix.exponentVector b) =
      (Polynomial.C y * (1 + Polynomial.X)) ^ h * ∏ i,
        ((a i).choose (b i) : Polynomial ℚ) * (Polynomial.C (c i) + G i) ^ (a i - b i) := by
    rw [MvPolynomial.coeff_C_mul]
    simpa only [add_comm] using
      congrArg (fun x => (Polynomial.C y * (1 + Polynomial.X)) ^ h * x) hexp
  rw [ratEntry, hp, Finset.prod_mul_distrib]
  have hc : (∏ i, ((a i).choose (b i) : Polynomial ℚ)) =
      Polynomial.C (∏ i, ((a i).choose (b i) : ℚ)) := by simp
  rw [hc]
  rw [show (Polynomial.C y * (1 + Polynomial.X)) ^ h *
      (Polynomial.C (∏ i, ((a i).choose (b i) : ℚ)) *
        ∏ i, (Polynomial.C (c i) + G i) ^ (a i - b i)) =
      Polynomial.C (∏ i, ((a i).choose (b i) : ℚ)) *
        ((Polynomial.C y * (1 + Polynomial.X)) ^ h *
          ∏ i, (Polynomial.C (c i) + G i) ^ (a i - b i)) by ring]
  rw [Polynomial.coeff_C_mul]

theorem ratEntry_eq_zero_of_not_le {m : ℕ} (y : ℚ) (c : Fin m → ℚ) (G : Fin m → Polynomial ℚ)
    (s : ℕ) (b : Fin m → ℕ) (h : ℕ) (a : Fin m → ℕ) (hba : ¬ ∀ i, b i ≤ a i) :
    ratEntry y c G s b h a = 0 := by
  classical
  push Not at hba
  obtain ⟨i, hi⟩ := hba
  rw [ratEntry_eq_binomial]
  have hprod : (∏ k, ((a k).choose (b k) : ℚ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Nat.choose_eq_zero_of_lt hi]
  rw [hprod, zero_mul]

/-- The integer polynomial factor of a cleared entry (before the common denominator). -/
def clearedPoly {m : ℕ} (K : ℕ) (R : ℚ) (p : Fin m → ℤ) (q T : Fin m → ℕ) (j h : ℕ)
    (d : Fin m → ℕ) : Polynomial ℚ :=
  Polynomial.C ((R.num : ℚ) ^ (j * h) * (R.den : ℚ) ^ ((K - 1 - j) * h)) *
    (1 + Polynomial.X) ^ h *
    ∏ i, (Polynomial.C ((j : ℚ) * (p i : ℚ)) + Polynomial.C (q i : ℚ) * truncLog (T i)) ^ d i

/-- The cleared entry for `β ≤ α` ([R] (3.1)). -/
theorem clearedMinor_eq {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ) (R : ℚ)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H)
    (hq : ∀ i, 0 < q i)
    (ρ σ : InterpolationMatrix.Row K v0 θ w H)
    (hle : ∀ i : Fin m, ρ.2.1 i.succ ≤ (selection σ).1 i.succ) :
    clearedMinor K w0 v0 θ H w T R p q selection ρ σ =
      (clearingDenominator w T H : ℚ) *
        (∏ i : Fin m, (((selection σ).1 i.succ).choose (ρ.2.1 i.succ) : ℚ)) *
        (clearedPoly K R p q T ρ.1.val ((selection σ).1 0)
          (fun i : Fin m => (selection σ).1 i.succ - ρ.2.1 i.succ)).coeff (ρ.2.1 0) := by
  classical
  set j := ρ.1.val with hj
  set h := (selection σ).1 0 with hh
  set α : Fin m → ℕ := fun i => (selection σ).1 i.succ with hα
  set β : Fin m → ℕ := fun i => ρ.2.1 i.succ with hβ
  have hjK : j ≤ K - 1 := by have := ρ.1.isLt; omega
  have hqQ : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
  have hden : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_ne_zero
  unfold clearedMinor ratMinor
  rw [ratEntry_eq_binomial]
  unfold ratColumnScale ratRowScale clearedPoly
  simp only
  -- the scalar identity
  have hratio : (∏ i, (q i : ℚ) ^ α i) / (∏ i, (q i : ℚ) ^ β i) =
      ∏ i, (q i : ℚ) ^ (α i - β i) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [div_eq_mul_inv, ← pow_sub₀ (q i : ℚ) (hqQ i) (hle i)]
  have hR : (R.den : ℚ) ^ ((K - 1) * h) * (R ^ j) ^ h =
      (R.num : ℚ) ^ (j * h) * (R.den : ℚ) ^ ((K - 1 - j) * h) := by
    have hsplit : (K - 1) * h = (K - 1 - j) * h + j * h := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hjK]
    calc (R.den : ℚ) ^ ((K - 1) * h) * (R ^ j) ^ h
        = (R.den : ℚ) ^ ((K - 1 - j) * h) * ((R * (R.den : ℚ)) ^ (j * h)) := by
          rw [hsplit, pow_add, ← pow_mul, mul_pow]; ring
      _ = (R.num : ℚ) ^ (j * h) * (R.den : ℚ) ^ ((K - 1 - j) * h) := by
          rw [Rat.mul_den_eq_num]; ring
  have hpoly : Polynomial.C ((R.den : ℚ) ^ ((K - 1) * h) * ∏ i, (q i : ℚ) ^ (α i - β i)) *
      ((Polynomial.C (R ^ j) * (1 + Polynomial.X)) ^ h *
        ∏ i, (Polynomial.C ((j : ℚ) * ((p i : ℚ) / (q i : ℚ))) + truncLog (T i)) ^ (α i - β i)) =
      Polynomial.C ((R.num : ℚ) ^ (j * h) * (R.den : ℚ) ^ ((K - 1 - j) * h)) *
        (1 + Polynomial.X) ^ h *
        ∏ i, (Polynomial.C ((j : ℚ) * (p i : ℚ)) + Polynomial.C (q i : ℚ) * truncLog (T i)) ^
          (α i - β i) := by
    have hfac : ∀ i, (Polynomial.C ((j : ℚ) * (p i : ℚ)) + Polynomial.C (q i : ℚ) * truncLog (T i)) =
        Polynomial.C (q i : ℚ) *
          (Polynomial.C ((j : ℚ) * ((p i : ℚ) / (q i : ℚ))) + truncLog (T i)) := by
      intro i
      rw [mul_add, ← Polynomial.C_mul]
      congr 2
      field_simp [hqQ i]
    simp_rw [hfac, mul_pow, Finset.prod_mul_distrib, ← hR]
    simp only [map_mul, map_pow, map_prod]
    ring
  rw [← hpoly, Polynomial.coeff_C_mul, ← hratio]
  ring
