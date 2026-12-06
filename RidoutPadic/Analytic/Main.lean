import RidoutPadic.Analytic.Bounds
import RidoutPadic.Analytic.Collision

/-!
# W2: paper, Proposition 4.1 (the `ℓ`-adic analytic bound (2.2))

Proof outline (paper, §4):
1. (`entry_hasSum`) every entry of `ratMinor` (mapped to `ℚ_ℓ`) is `Σ_d Σ_a colCoef(a, d; σ) lam(ρ; a, d)`, so the
   matrix is the limit of the finite products `Λ_D C_D` (`a ∈ 𝒜`, `d < D`); `det` is continuous.
2. (`norm_lam_le`, `norm_colCoef_le`) `‖lam(ρ; a, d)‖ ≤ e^{−t w·(a−β)} ℓ^{−v d} r₀^s`, `‖colCoef‖ ≤ ℓ^{d/(ℓ−1)}`.
3. (`norm_det_mul_le`) `‖det(Λ_D C_D)‖ ≤ max` over injective `ρ ↦ (a_ρ, d_ρ)` of the product of row bounds
   (collisions vanish, no counting factor).
4. (`collision_dichotomy`) the exponent is at most `M H (E_ℓ + max(…))`.
Passing to the limit `D → ∞` gives (2.2).
-/

namespace RidoutPadic.Analytic

open PowerSeries OAI.PiExponent Filter Topology

theorem padicAnalytic : RidoutPadic.PadicAnalyticStatement := by
  intro ℓ hℓ m K w0 v0 θ F H A η t v w T R Ξ p q selection hw0 hv0 hθ hF hH hA hη hη1 ht hw hT
    hlog hq hpq hdet
  classical
  have hL := log_ell_pos (ℓ := ℓ)
  have hℓ1 := ell_sub_one_pos (ℓ := ℓ)
  have hc : 0 ≤ padicCollisionConstant ℓ v := by
    unfold padicCollisionConstant
    have h1 := hlog.depth_gt
    have h2 : 1 / ((ℓ : ℝ) - 1) < v := by
      rw [div_lt_iff₀ hℓ1]; linarith
    have h3 : 0 ≤ (v : ℝ) - 1 / ((ℓ : ℝ) - 1) := by linarith
    positivity
  have hx0 : (((ratMinor K w0 v0 θ H w T R p q selection).det : ℚ) : ℚ_[ℓ]) ≠ 0 := by
    exact_mod_cast hdet
  have hE0 : 0 ≤ t / F + ((v : ℝ) + 2 / ((ℓ : ℝ) - 1)) * Real.log ℓ / v0 := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card (InterpolationMatrix.Row K v0 θ w H)) with hM0 | hMpos
  · -- no rows: the left side is `0`
    simp only [hM0, Nat.cast_zero, zero_mul, div_zero, mul_zero, zero_div, zero_add]
    exact add_nonneg hE0 (le_trans (div_nonneg hc hH.le) (le_max_left _ _))
  set M : ℕ := Fintype.card (InterpolationMatrix.Row K v0 θ w H) with hMdef
  set Mm := ratMinor K w0 v0 θ H w T R p q selection with hMm
  set c := padicCollisionConstant ℓ v with hcdef
  set N : ℕ := (realWeightedSimplex w (A * H)).card with hNdef
  set E : ℝ := t / F + ((v : ℝ) + 2 / ((ℓ : ℝ) - 1)) * Real.log ℓ / v0 with hEdef
  have hMH : 0 < (M : ℝ) * H := mul_pos (by exact_mod_cast hMpos) hH
  suffices key : ‖((Mm.det : ℚ) : ℚ_[ℓ])‖ ≤ Real.exp ((M : ℝ) * H * (E +
      max (-c * η ^ 2 * (M : ℝ) / (H * (N : ℝ)) + c / H)
        (-(t * (A * (1 - η) - rowWeightMean K v0 θ w H))))) by
    rw [div_le_iff₀ hMH]
    have := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hx0)).mpr key
    linarith
  -- the data of the expansion
  let hf : (InterpolationMatrix.Row K v0 θ w H) → ℕ := fun σ => (selection σ).1 0
  let αf : (InterpolationMatrix.Row K v0 θ w H) → Fin m → ℕ := fun σ i => (selection σ).1 i.succ
  let βf : (InterpolationMatrix.Row K v0 θ w H) → Fin m → ℕ := fun ρ i => ρ.2.1 i.succ
  let sf : (InterpolationMatrix.Row K v0 θ w H) → ℕ := fun ρ => ρ.2.1 0
  let 𝒜 : Finset (Fin m →₀ ℕ) :=
    Finset.univ.biUnion (fun σ : (InterpolationMatrix.Row K v0 θ w H) => Finset.Iic (InterpolationMatrix.exponentVector (αf σ)))
  have h𝒜 : ∀ σ : (InterpolationMatrix.Row K v0 θ w H), ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ αf σ i) → a ∈ 𝒜 := by
    intro σ a ha
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_Iic.mpr ?_⟩
    exact Finsupp.le_def.mpr (fun i => by simpa using ha i)
  let Λ : ∀ D : ℕ, Matrix (InterpolationMatrix.Row K v0 θ w H) (↥𝒜 × Fin D) ℚ_[ℓ] := fun D ρ x =>
    lam Ξ p q T ρ.1.val (sf ρ) (βf ρ) x.1.1 x.2.val
  let Cm : ∀ D : ℕ, Matrix (↥𝒜 × Fin D) (InterpolationMatrix.Row K v0 θ w H) ℚ_[ℓ] := fun D x σ =>
    colCoef ℓ x.1.1 x.2.val (hf σ) (αf σ)
  have hpartial : ∀ D ρ σ, (Λ D * Cm D) ρ σ =
      ∑ d ∈ Finset.range D, ∑ a ∈ 𝒜,
        colCoef ℓ a d (hf σ) (αf σ) * lam Ξ p q T ρ.1.val (sf ρ) (βf ρ) a d := by
    intro D ρ σ
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_coe_sort 𝒜]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  -- Step 1: convergence of the finite products to the matrix
  have htend : Tendsto (fun D => Λ D * Cm D) atTop (𝓝 (Mm.map (fun x : ℚ => (x : ℚ_[ℓ])))) := by
    refine tendsto_pi_nhds.2 (fun ρ => tendsto_pi_nhds.2 (fun σ => ?_))
    have hs := (entry_hasSum hlog p q T ρ.1.val (sf ρ) (βf ρ) (hf σ) (αf σ) 𝒜
      (h𝒜 σ)).tendsto_sum_nat
    show Tendsto (fun D => (Λ D * Cm D) ρ σ) atTop _
    simp only [hpartial]
    exact hs
  have hcast : ((Mm.det : ℚ) : ℚ_[ℓ]) = (Mm.map (fun x : ℚ => (x : ℚ_[ℓ]))).det := by
    have := (Rat.castHom ℚ_[ℓ]).map_det Mm
    simpa using this
  have hlim : Tendsto (fun D => ‖(Λ D * Cm D).det‖) atTop (𝓝 ‖((Mm.det : ℚ) : ℚ_[ℓ])‖) := by
    rw [hcast]
    exact (continuous_norm.tendsto _).comp
      (((Continuous.matrix_det continuous_id).tendsto _).comp htend)
  refine le_of_tendsto' hlim (fun D => ?_)
  -- Steps 2–4 for the finite product `Λ_D C_D`
  apply norm_det_mul_le (Λ D) (Cm D)
    (fun x => Real.exp ((x.2.val : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ))
    (fun x σ => norm_colCoef_le _ _ _ _) (Real.exp_pos _).le
  intro P hP
  set wa : ↥𝒜 → ℝ := fun g => ∑ i, w i * ((g.1 i : ℕ) : ℝ) with hwadef
  set wb : (InterpolationMatrix.Row K v0 θ w H) → ℝ := fun ρ => ∑ i, w i * ((βf ρ i : ℕ) : ℝ) with hwbdef
  set cost : (InterpolationMatrix.Row K v0 θ w H) → ℝ := fun ρ => (sf ρ : ℝ) * logRadius ℓ v t v0 F with hcostdef
  set fexp : (InterpolationMatrix.Row K v0 θ w H) → ℝ := fun ρ =>
    -(2 * c) * ((P ρ).2.val : ℝ) - t * (wa (P ρ).1 - wb ρ) + cost ρ with hfexpdef
  have hrow : ∀ ρ, Real.exp (((P ρ).2.val : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ) * ‖Λ D ρ (P ρ)‖ ≤
      if ∀ i, βf ρ i ≤ (P ρ).1.1 i then Real.exp (fexp ρ) else 0 := by
    intro ρ
    have hl := norm_lam_le hlog p q T ht hv0 hF hT hq hpq ρ.1.val (sf ρ) (βf ρ) (P ρ).1.1
      (P ρ).2.val
    split_ifs at hl ⊢ with hβa
    · refine (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      congr 1
      have hsum : ∑ i, w i * (((P ρ).1.1 i : ℝ) - (βf ρ i : ℝ)) = wa (P ρ).1 - wb ρ := by
        simp only [hwadef, hwbdef, mul_sub, Finset.sum_sub_distrib]
      rw [hsum]
      simp only [hfexpdef, hcostdef, hcdef, padicCollisionConstant]
      ring
    · have h0 : ‖Λ D ρ (P ρ)‖ = 0 := le_antisymm hl (norm_nonneg _)
      rw [h0, mul_zero]
  have hprod_le : ∏ ρ, (Real.exp (((P ρ).2.val : ℝ) / ((ℓ : ℝ) - 1) * Real.log ℓ) *
      ‖Λ D ρ (P ρ)‖) ≤ ∏ ρ, (if ∀ i, βf ρ i ≤ (P ρ).1.1 i then Real.exp (fexp ρ) else 0) :=
    Finset.prod_le_prod₀ (fun ρ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun ρ _ => hrow ρ)
  refine hprod_le.trans ?_
  by_cases hall : ∀ ρ, ∀ i, βf ρ i ≤ (P ρ).1.1 i
  · rw [Finset.prod_congr rfl (fun ρ _ => if_pos (hall ρ)), ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hinj : Function.Injective (fun ρ => ((P ρ).1, (P ρ).2.val)) := by
      intro ρ ρ' h
      apply hP
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    have hwa : ∀ g, 0 ≤ wa g := fun g =>
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
    have hab : ∀ ρ, wb ρ ≤ wa (P ρ).1 := fun ρ =>
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hall ρ i)
        (hw i).le)
    have hcost : ∀ ρ, cost ρ ≤ H * E := by
      intro ρ
      have hrw := InterpolationMatrix.row_weight_lt hv0 hθ hw ρ
      have hβ0 : 0 ≤ (∑ i, w i * (ρ.2.1 i.succ : ℝ)) / θ :=
        div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))) hθ.le
      have hs : (sf ρ : ℝ) ≤ H / v0 := by
        rw [le_div_iff₀ hv0]
        have : v0 * (sf ρ : ℝ) < H := by simp only [sf]; linarith
        linarith
      have hlr : 0 ≤ logRadius ℓ v t v0 F := by unfold logRadius; positivity
      calc cost ρ ≤ H / v0 * logRadius ℓ v t v0 F := mul_le_mul_of_nonneg_right hs hlr
        _ = H * E := by
          simp only [hEdef, logRadius]
          field_simp
    have hN : (Finset.univ.filter fun g : ↥𝒜 => wa g ≤ A * H).card ≤ N := by
      apply Finset.card_le_card_of_injOn (fun g : ↥𝒜 => (⇑(g.1) : Fin m → ℕ))
      · intro g hg
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg
        simp only [Finset.mem_coe]
        exact (mem_realWeightedSimplex hw).mpr hg
      · intro g _ g' _ h
        exact Subtype.ext (DFunLike.coe_injective h)
    have hcomb := collision_dichotomy (fun ρ => (P ρ).1) (fun ρ => (P ρ).2.val) hinj wa wb cost
      (c := c) (t := t) (H := H) (A := A) (η := η) (E := E) (N := N) hc ht hH hA hη hwa hab hcost
      hN hMpos
    have hW : rowWeightMean K v0 θ w H = (∑ ρ, wb ρ) / ((M : ℝ) * H) := by
      unfold rowWeightMean
      congr 1
      apply Finset.sum_congr rfl
      intro ρ _
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    rw [hW]
    exact hcomb
  · push Not at hall
    obtain ⟨ρ, i, hi⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ ρ)
      (if_neg (fun h => absurd (h i) (not_le.mpr hi)))]
    exact (Real.exp_pos _).le

end RidoutPadic.Analytic
