import RidoutPadic.Analytic.ExpSeries
import RidoutPadic.Interface
import OAI.NumberTheory.PiExponent.Approximation.RowTranslation

/-!
# Step 1 of Proposition 2.1: each entry of `ratMinor` as a convergent bilinear series

For a row `(j, s, β)` and a column `(h, α)` the entry `[t^s u^β] (R^j(1+t))^h ∏ᵢ (j pᵢ/qᵢ + Gᵢ + uᵢ)^{αᵢ}`, mapped to
`ℚ_ℓ`, equals `Σ_d Σ_a colCoef(a, d; h, α) · lam(j, s, β; a, d)` (paper, §4, (2.4)), where
* `lam(j, s, β; a, d) = [t^s] (D_{j,a,β} z_j^d)`, `z_j = jΞ + log(1+t)`, `D_{j,a,β} = ∏ᵢ binom(aᵢ, βᵢ) δ_{ji}^{aᵢ−βᵢ}`,
  `δ_{ji} = j pᵢ/qᵢ + Gᵢ − z_j` (so `δ_{ji} = ε_{ji} + τᵢ` in the paper's notation): **independent of the column**;
* `colCoef(a, d; h, α) = binom(α, a) h^{d−k}/(d−k)!` (`k = |α| − |a|`, `0` if `d < k`): **independent of `j`**.

The polynomial algebra (`shift`, `shiftCoefficient`) is the base library's `OAI.PiExponent.RowTranslation`.
-/

namespace RidoutPadic.Analytic

open PowerSeries OAI.PiExponent

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- `ℚ[t] → ℚ_ℓ[[t]]`. -/
noncomputable def polyToSeries (ℓ : ℕ) [Fact ℓ.Prime] : Polynomial ℚ →+* PowerSeries ℚ_[ℓ] :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (Rat.castHom ℚ_[ℓ]))

theorem coeff_polyToSeries (P : Polynomial ℚ) (s : ℕ) :
    coeff s (polyToSeries ℓ P) = ((P.coeff s : ℚ) : ℚ_[ℓ]) := by
  simp [polyToSeries, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

theorem ratEntry_cast {m : ℕ} (y : ℚ) (c : Fin m → ℚ) (G : Fin m → Polynomial ℚ) (s : ℕ)
    (b : Fin m → ℕ) (h : ℕ) (a : Fin m → ℕ) :
    ((ratEntry y c G s b h a : ℚ) : ℚ_[ℓ]) =
      coeff s ((MvPolynomial.C ((PowerSeries.C (y : ℚ_[ℓ]) * (1 + X)) ^ h) *
          ∏ i, (MvPolynomial.C (PowerSeries.C (c i : ℚ_[ℓ]) + polyToSeries ℓ (G i)) +
            MvPolynomial.X i) ^ (a i)).coeff (InterpolationMatrix.exponentVector b)) := by
  unfold ratEntry
  rw [← coeff_polyToSeries, ← MvPolynomial.coeff_map]
  congr 2
  simp [polyToSeries, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

/-- `z_j = jΞ + log(1+t)`. -/
noncomputable def zSer (Ξ : ℚ_[ℓ]) (j : ℕ) : ℚ_[ℓ]⟦X⟧ :=
  PowerSeries.C ((j : ℚ_[ℓ]) * Ξ) + log ℚ_[ℓ]

/-- `δ_{ji} = j pᵢ/qᵢ + Gᵢ(t) − z_j(t)`. -/
noncomputable def deltaSer (Ξ : ℚ_[ℓ]) {m : ℕ} (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ)
    (j : ℕ) (i : Fin m) : ℚ_[ℓ]⟦X⟧ :=
  PowerSeries.C ((((j : ℚ) * ((p i : ℚ) / (q i : ℚ)) : ℚ) : ℚ_[ℓ])) +
    polyToSeries ℓ (truncLog (T i)) - zSer Ξ j

/-- The row coefficients `lam(j, s, β; a, d) = [t^s] (D_{j,a,β} z_j^d)`. -/
noncomputable def lam (Ξ : ℚ_[ℓ]) {m : ℕ} (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ)
    (j s : ℕ) (β : Fin m → ℕ) (a : Fin m →₀ ℕ) (d : ℕ) : ℚ_[ℓ] :=
  coeff s (RowTranslation.shiftCoefficient (deltaSer Ξ p q T j)
    (InterpolationMatrix.exponentVector β) a * (zSer Ξ j) ^ d)

/-- `k = |α| − |a|` (truncated). -/
def colDeg {m : ℕ} (a : Fin m →₀ ℕ) (α : Fin m → ℕ) : ℕ := ∑ i, (α i - a i)

/-- The column coefficients `colCoef(a, d; h, α) = binom(α, a) h^{d−k}/(d−k)!`. -/
noncomputable def colCoef (ℓ : ℕ) [Fact ℓ.Prime] {m : ℕ} (a : Fin m →₀ ℕ) (d h : ℕ)
    (α : Fin m → ℕ) : ℚ_[ℓ] :=
  (∏ i, ((α i).choose (a i) : ℚ_[ℓ])) *
    (if colDeg a α ≤ d then (h : ℚ_[ℓ]) ^ (d - colDeg a α) /
      ((d - colDeg a α).factorial : ℚ_[ℓ]) else 0)

theorem exp_hasSum_of_logData {R : ℚ} {Ξ : ℚ_[ℓ]} {v : ℕ} (hlog : LogData ℓ R Ξ v) (j h : ℕ) :
    HasSum (fun n : ℕ => ((h : ℚ_[ℓ]) * ((j : ℚ_[ℓ]) * Ξ)) ^ n / (n.factorial : ℚ_[ℓ]))
      ((R : ℚ_[ℓ]) ^ (j * h)) := by
  have hk := hlog.exp_eq (j * h)
  have : ((j * h : ℕ) : ℚ_[ℓ]) * Ξ = (h : ℚ_[ℓ]) * ((j : ℚ_[ℓ]) * Ξ) := by push_cast; ring
  rw [this] at hk
  exact hk

/-- **Step 1** (paper, §4, (2.4)): the entry is a convergent series. -/
theorem entry_hasSum {R : ℚ} {Ξ : ℚ_[ℓ]} {v : ℕ} (hlog : LogData ℓ R Ξ v) {m : ℕ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (T : Fin m → ℕ) (j s : ℕ) (β : Fin m → ℕ) (h : ℕ)
    (α : Fin m → ℕ) (𝒜 : Finset (Fin m →₀ ℕ)) (h𝒜 : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ 𝒜) :
    HasSum (fun d : ℕ => ∑ a ∈ 𝒜, colCoef ℓ a d h α * lam Ξ p q T j s β a d)
      (((ratEntry (R ^ j) (fun i => (j : ℚ) * ((p i : ℚ) / (q i : ℚ))) (fun i => truncLog (T i))
        s β h α : ℚ) : ℚ_[ℓ])) := by
  classical
  rw [ratEntry_cast]
  set z := zSer Ξ j with hz
  set δ := deltaSer Ξ p q T j with hδ
  set P : MvPolynomial (Fin m) ℚ_[ℓ]⟦X⟧ :=
    RowTranslation.shift (fun _ => z) (MvPolynomial.monomial (InterpolationMatrix.exponentVector α) 1)
    with hP
  have hprod : (∏ i, (MvPolynomial.C (PowerSeries.C ((((j : ℚ) * ((p i : ℚ) / (q i : ℚ)) : ℚ) :
        ℚ_[ℓ])) + polyToSeries ℓ (truncLog (T i))) + MvPolynomial.X i) ^ (α i)) =
      RowTranslation.shift δ P := by
    rw [hP, RowTranslation.shift_add, RowTranslation.shift_monomial_one]
    apply Finset.prod_congr rfl
    intro i _
    rw [InterpolationMatrix.exponentVector_apply, add_comm (MvPolynomial.C _)]
    congr 3
    simp [hδ, hz, deltaSer]
  have hPcoeff : ∀ a, P.coeff a = ∏ i, ((α i).choose (a i) : ℚ_[ℓ]⟦X⟧) * z ^ (α i - a i) := by
    intro a
    have : P.coeff a = RowTranslation.shiftCoefficient (fun _ => z) a
        (InterpolationMatrix.exponentVector α) := rfl
    rw [this, RowTranslation.shiftCoefficient_eq]
    simp
  have hsupp : P.support ⊆ 𝒜 := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, hPcoeff] at ha
    apply h𝒜
    intro i
    by_contra hlt
    apply ha
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Nat.choose_eq_zero_of_lt (not_le.mp hlt)]
  rw [hprod, MvPolynomial.coeff_C_mul, RowTranslation.coeff_shift_over δ P _ 𝒜 hsupp,
    Finset.mul_sum, map_sum]
  have hE := exp_hasSum_of_logData hlog j h
  have hall := hasSum_sum (s := 𝒜) (fun a _ =>
    (hasSum_exp_coeff_mul hE (colDeg a α)
      (RowTranslation.shiftCoefficient δ (InterpolationMatrix.exponentVector β) a) s).mul_left
      (∏ i, ((α i).choose (a i) : ℚ_[ℓ])))
  convert hall using 1
  · funext d
    apply Finset.sum_congr rfl
    intro a _
    simp only [colCoef, lam, hδ, zSer]
    ring
  · apply Finset.sum_congr rfl
    intro a _
    rw [hPcoeff, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hc : (∏ i, ((α i).choose (a i) : ℚ_[ℓ]⟦X⟧)) =
        PowerSeries.C (∏ i, ((α i).choose (a i) : ℚ_[ℓ])) := by simp
    have hy : (PowerSeries.C (((R ^ j : ℚ)) : ℚ_[ℓ]) * (1 + X)) ^ h =
        PowerSeries.C ((R : ℚ_[ℓ]) ^ (j * h)) * (1 + X) ^ h := by
      rw [mul_pow, ← map_pow]; push_cast; rw [pow_mul]
    rw [hc, hy, ← coeff_C_mul]
    congr 1
    simp only [colDeg, hz, zSer]
    ring

end RidoutPadic.Analytic
