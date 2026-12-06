import RidoutPadic.Interface

/-!
# `ratMinor` is the base library's `centeredRationalMatrix` (entries cast `ℚ → ℂ`)
-/

namespace RidoutPadic.Basics

open OAI.PiExponent

noncomputable section

lemma map_truncLog (T : ℕ) :
    (truncLog T).map (Rat.castHom ℂ) = InterpolationMatrix.truncatedLog T := by
  rw [truncLog, InterpolationMatrix.truncatedLog, ← PowerSeries.trunc_map, PowerSeries.map_log]

lemma ratEntry_cast {m : ℕ} (y : ℚ) (c : Fin m → ℚ) (G : Fin m → Polynomial ℚ) (s : ℕ)
    (b : Fin m → ℕ) (h : ℕ) (a : Fin m → ℕ) :
    ((ratEntry y c G s b h a : ℚ) : ℂ) =
      ((MvPolynomial.C ((Polynomial.C (y : ℂ) * (1 + Polynomial.X)) ^ h) *
          ∏ i, (MvPolynomial.C (Polynomial.C ((c i : ℚ) : ℂ) + (G i).map (Rat.castHom ℂ)) +
            MvPolynomial.X i) ^ a i).coeff
        (InterpolationMatrix.exponentVector b)).coeff s := by
  let φ : Polynomial ℚ →+* Polynomial ℂ := Polynomial.mapRingHom (Rat.castHom ℂ)
  have hmap : MvPolynomial.map φ
      (MvPolynomial.C ((Polynomial.C y * (1 + Polynomial.X)) ^ h) *
        ∏ i, (MvPolynomial.C (Polynomial.C (c i) + G i) + MvPolynomial.X i) ^ a i) =
      MvPolynomial.C ((Polynomial.C (y : ℂ) * (1 + Polynomial.X)) ^ h) *
        ∏ i, (MvPolynomial.C (Polynomial.C ((c i : ℚ) : ℂ) + (G i).map (Rat.castHom ℂ)) +
          MvPolynomial.X i) ^ a i := by
    simp [φ, map_prod]
  rw [ratEntry, ← hmap, MvPolynomial.coeff_map]
  simp [φ, Polynomial.coeff_map]

theorem ratMinor_bridge' : RatMinorBridgeStatement := by
  intro m K w0 v0 θ H w T R p q selection
  rw [← Rat.coe_castHom, RingHom.map_det]
  congr 1
  ext ρ σ
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom, ratMinor, ratEntry_cast]
  simp only [IrrationalityReview.OAIFormalLogAdapter.centeredRationalMatrix,
    IrrationalityReview.OAIFormalLogAdapter.centeredEntry,
    IrrationalityReview.OAIFormalLogAdapter.centeredMonomialImage, map_truncLog]
  have hR : ((R ^ ρ.1.val : ℚ) : ℂ) = ((R.num : ℂ) / ((R.den : ℤ) : ℂ)) ^ ρ.1.val := by
    rw [Rat.cast_pow, Rat.cast_def]
    push_cast
    rfl
  rw [hR]
  push_cast
  rfl

end

end RidoutPadic.Basics
