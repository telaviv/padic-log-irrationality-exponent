-- Adapted from r52367950-max/rational-log-irrationality (Apache-2.0), file
-- OAI/NumberTheory/PiExponent/Approximation/Arithmetic.lean (Gaussian-integer clearing); modified (over ℚ, ℤ).
import RidoutPadic.Mprime.Entry

/-!
# The cleared minor is integral (paper, §6, [R] (3.1))

`lcm(1..T)·truncLog T ∈ ℤ[t]`, `αᵢ − βᵢ ≤ αᵢ ≤ ⌊H/wᵢ⌋`, so `D_H · clearedPoly ∈ ℤ[t]`; and
`det M̃ = det(diag · M · diag)`.
-/

open OAI.PiExponent

namespace RidoutPadic.Mprime

noncomputable section

open scoped BigOperators

/-- Rational polynomials with integer coefficients. -/
abbrev ZPoly : Subring (Polynomial ℚ) := (Polynomial.mapRingHom (Int.castRingHom ℚ)).range

theorem C_int_mem (z : ℤ) : Polynomial.C (z : ℚ) ∈ ZPoly :=
  ⟨Polynomial.C z, by simp⟩

theorem C_nat_mem (z : ℕ) : Polynomial.C (z : ℚ) ∈ ZPoly :=
  ⟨Polynomial.C (z : ℤ), by simp⟩

theorem lcm_mul_log_coeff_int (T k : ℕ) (hk : k ≤ T) :
    (Nat.lcmUpto T : ℚ) * PowerSeries.coeff k (PowerSeries.log ℚ) ∈ (Int.castRingHom ℚ).range := by
  by_cases hk0 : k = 0
  · exact ⟨0, by simp [hk0, PowerSeries.coeff_log]⟩
  obtain ⟨c, hc⟩ := Arithmetic.dvd_lcmUpto_of_pos_le (Nat.pos_of_ne_zero hk0) hk
  refine ⟨(-1) ^ (k + 1) * (c : ℤ), ?_⟩
  rw [PowerSeries.coeff_log, ite_eq_right_iff.mpr (fun h => absurd h hk0), hc]
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, eq_ratCast, Rat.cast_id,
    Nat.cast_mul]
  field_simp

theorem lcm_mul_truncLog_mem (T : ℕ) :
    Polynomial.C (Nat.lcmUpto T : ℚ) * truncLog T ∈ ZPoly := by
  apply (Polynomial.mem_map_range (Int.castRingHom ℚ)).mpr
  intro k
  rw [Polynomial.coeff_C_mul, truncLog, PowerSeries.coeff_trunc]
  split_ifs with hk
  · exact lcm_mul_log_coeff_int T k hk.le
  · exact ⟨0, by simp⟩

theorem lcm_mul_factor_mem (T q : ℕ) (z : ℤ) :
    Polynomial.C (Nat.lcmUpto T : ℚ) *
      (Polynomial.C (z : ℚ) + Polynomial.C (q : ℚ) * truncLog T) ∈ ZPoly := by
  have h := ZPoly.add_mem (ZPoly.mul_mem (C_nat_mem (Nat.lcmUpto T)) (C_int_mem z))
    (ZPoly.mul_mem (C_nat_mem q) (lcm_mul_truncLog_mem T))
  convert h using 1
  ring

theorem lcm_pow_mul_factor_pow_mem (L e d : ℕ) (f : Polynomial ℚ) (hd : d ≤ e)
    (hf : Polynomial.C (L : ℚ) * f ∈ ZPoly) :
    Polynomial.C ((L : ℚ) ^ e) * f ^ d ∈ ZPoly := by
  have h := ZPoly.mul_mem (ZPoly.pow_mem (C_nat_mem L) (e - d)) (ZPoly.pow_mem hf d)
  have he : e = (e - d) + d := (Nat.sub_add_cancel hd).symm
  rw [he, map_pow, pow_add]
  simpa only [mul_pow, mul_assoc, map_pow] using h

theorem clearedPoly_mem {m : ℕ} (K : ℕ) (R : ℚ) (p : Fin m → ℤ) (q T : Fin m → ℕ) (j h : ℕ)
    (d e : Fin m → ℕ) (hd : ∀ i, d i ≤ e i) :
    Polynomial.C (∏ i, (Nat.lcmUpto (T i) : ℚ) ^ e i) * clearedPoly K R p q T j h d ∈ ZPoly := by
  have hprod : Polynomial.C (∏ i, (Nat.lcmUpto (T i) : ℚ) ^ e i) *
      ∏ i, (Polynomial.C ((j : ℚ) * (p i : ℚ)) + Polynomial.C (q i : ℚ) * truncLog (T i)) ^ d i ∈
        ZPoly := by
    have h : (∏ i : Fin m, Polynomial.C ((Nat.lcmUpto (T i) : ℚ) ^ e i) *
        (Polynomial.C ((j : ℚ) * (p i : ℚ)) + Polynomial.C (q i : ℚ) * truncLog (T i)) ^ d i) ∈
          ZPoly := prod_mem (fun i _ => lcm_pow_mul_factor_pow_mem
      (Nat.lcmUpto (T i)) (e i) (d i)
      (Polynomial.C ((j : ℚ) * (p i : ℚ)) + Polynomial.C (q i : ℚ) * truncLog (T i)) (hd i)
      (by
        have := lcm_mul_factor_mem (T i) (q i) ((j : ℤ) * p i)
        simpa only [Int.cast_mul, Int.cast_natCast] using this))
    simpa only [← Finset.prod_mul_distrib, map_prod] using h
  have hN : Polynomial.C ((R.num : ℚ) ^ (j * h) * (R.den : ℚ) ^ ((K - 1 - j) * h)) ∈ ZPoly := by
    have := C_int_mem (R.num ^ (j * h) * (R.den : ℤ) ^ ((K - 1 - j) * h))
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using this
  have hX : (1 + Polynomial.X : Polynomial ℚ) ^ h ∈ ZPoly :=
    ZPoly.pow_mem ⟨1 + Polynomial.X, by simp⟩ h
  have h := ZPoly.mul_mem (ZPoly.mul_mem hN hX) hprod
  unfold clearedPoly
  convert h using 1
  ring

theorem clearedMinor_entry_int {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i)
    (ρ σ : InterpolationMatrix.Row K v0 θ w H) :
    ∃ n : ℤ, clearedMinor K w0 v0 θ H w T R p q selection ρ σ = n := by
  classical
  by_cases hle : ∀ i : Fin m, ρ.2.1 i.succ ≤ (selection σ).1 i.succ
  · rw [clearedMinor_eq K w0 v0 θ H w T R p q selection hq ρ σ hle]
    have hd : ∀ i : Fin m, (selection σ).1 i.succ - ρ.2.1 i.succ ≤ ⌊H / w i⌋₊ := fun i =>
      (Nat.sub_le _ _).trans (MatrixArithmetic.column_coordinate_le_floor hw0 hw (selection σ) i)
    have hmem := clearedPoly_mem K R p q T ρ.1.val ((selection σ).1 0)
      (fun i : Fin m => (selection σ).1 i.succ - ρ.2.1 i.succ) (fun i => ⌊H / w i⌋₊) hd
    have hc := (Polynomial.mem_map_range (Int.castRingHom ℚ)).mp hmem (ρ.2.1 0)
    rw [Polynomial.coeff_C_mul] at hc
    obtain ⟨z, hz⟩ := hc
    refine ⟨(∏ i : Fin m, (((selection σ).1 i.succ).choose (ρ.2.1 i.succ) : ℤ)) * z, ?_⟩
    have hD : (clearingDenominator w T H : ℚ) = ∏ i, (Nat.lcmUpto (T i) : ℚ) ^ ⌊H / w i⌋₊ := by
      simp [clearingDenominator]
    rw [hD]
    simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    rw [show ((Int.castRingHom ℚ) z) = (z : ℚ) from rfl] at hz
    rw [hz]
    ring
  · refine ⟨0, ?_⟩
    unfold clearedMinor ratMinor
    rw [ratEntry_eq_zero_of_not_le _ _ _ _ _ _ _ (by
      intro h; exact hle (fun i => h i))]
    simp

theorem clearedMinor_det {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H) :
    (clearedMinor K w0 v0 θ H w T R p q selection).det =
      (clearingDenominator w T H : ℚ) ^ Fintype.card (InterpolationMatrix.Row K v0 θ w H) *
        (∏ σ : InterpolationMatrix.Row K v0 θ w H,
          ratColumnScale K R q ((selection σ).1 0) (fun i => (selection σ).1 i.succ)) /
        (∏ ρ : InterpolationMatrix.Row K v0 θ w H, ratRowScale q (fun i => ρ.2.1 i.succ)) *
        (ratMinor K w0 v0 θ H w T R p q selection).det := by
  classical
  set r : InterpolationMatrix.Row K v0 θ w H → ℚ :=
    fun ρ => (clearingDenominator w T H : ℚ) / ratRowScale q (fun i => ρ.2.1 i.succ) with hr
  set c : InterpolationMatrix.Row K v0 θ w H → ℚ :=
    fun σ => ratColumnScale K R q ((selection σ).1 0) (fun i => (selection σ).1 i.succ) with hc
  have hA : clearedMinor K w0 v0 θ H w T R p q selection =
      fun ρ σ => r ρ * (c σ * ratMinor K w0 v0 θ H w T R p q selection ρ σ) := by
    funext ρ σ
    simp only [clearedMinor, hr, hc]
    ring
  have hdet : Matrix.det (fun ρ σ => r ρ * (c σ * ratMinor K w0 v0 θ H w T R p q selection ρ σ)) =
      (∏ ρ, r ρ) * (∏ σ, c σ) * (ratMinor K w0 v0 θ H w T R p q selection).det := by
    calc
      _ = (∏ ρ, r ρ) * (Matrix.of fun ρ σ =>
            c σ * ratMinor K w0 v0 θ H w T R p q selection ρ σ).det :=
        Matrix.det_mul_column r _
      _ = _ := by rw [Matrix.det_mul_row c]; ring
  rw [hA, hdet]
  simp only [hr, hc, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  ring

end

end RidoutPadic.Mprime
