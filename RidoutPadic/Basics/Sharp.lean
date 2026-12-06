import RidoutPadic.Basics.Padic

/-!
# Sharpness of the exponent 2 from irrationality (paper, Proposition 7.1(b))

Dirichlet's pigeonhole on `p − q z mod ℓⁿ` with `0 ≤ p, q ≤ ⌊ℓ^{n/2}⌋`, then division by the gcd; heights are unbounded
because `‖a − bξ‖` is bounded below on the finitely many pairs of small height (irrationality).
-/

namespace RidoutPadic.Basics

open scoped BigOperators Nat

noncomputable section

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- `‖log_ℓ r‖ ≤ 1`. -/
lemma norm_logL_le_one (r : ℚ) (hnum : ¬ (ℓ : ℤ) ∣ r.num) (hden : ¬ ℓ ∣ r.den) :
    ‖logL ℓ r‖ ≤ 1 := by
  have h3 := pow_logIndex_sub_one (ℓ := ℓ) r hnum hden
  have hℓ2 := hℓ.out.two_le
  set D : ℕ := if ℓ = 2 then 3 else 1 with hD
  have hDv : 1 < ((ℓ : ℝ) - 1) * D := by
    by_cases h2 : ℓ = 2
    · subst h2; simp only [hD]; norm_num
    · have : 3 ≤ ℓ := by omega
      have : (3 : ℝ) ≤ ℓ := by exact_mod_cast this
      simp only [hD, if_neg h2, Nat.cast_one, mul_one]
      linarith
  have hq := theta_mul_lt_one _ D hDv h3
  have hP := norm_padicLogOne _ hq
  have hN0 : logIndex ℓ ≠ 0 := by unfold logIndex; split_ifs <;> omega
  rw [logL, div_eq_mul_inv, norm_mul, hP]
  calc ‖(r : ℚ_[ℓ]) ^ logIndex ℓ - 1‖ * ‖((logIndex ℓ : ℚ_[ℓ]))⁻¹‖
      ≤ (ℓ : ℝ) ^ (-(D : ℤ)) * (logIndex ℓ : ℝ) :=
        mul_le_mul h3 (norm_natCast_inv_le_self _ hN0) (norm_nonneg _) (by positivity)
    _ ≤ 1 := by
      by_cases h2 : ℓ = 2
      · subst h2; simp only [hD, logIndex]; norm_num
      · have hℓ0 : (0 : ℝ) < ℓ := by positivity
        simp only [hD, logIndex, if_neg h2, Nat.cast_one, zpow_neg, zpow_one]
        rw [Nat.cast_sub (by omega), inv_mul_le_iff₀ hℓ0]
        simp

/-- Dirichlet's pigeonhole in `ℤ_ℓ`. -/
lemma dirichlet (ξ : ℚ_[ℓ]) (hξ : ‖ξ‖ ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℤ, b ≠ 0 ∧ (((max |a| |b| : ℤ) : ℝ)) ^ 2 ≤ (ℓ : ℝ) ^ n ∧
      ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * ξ‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ‖ξ - (z : ℚ_[ℓ])‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
    let x : ℤ_[ℓ] := ⟨ξ, hξ⟩
    refine ⟨(PadicInt.appr x n : ℤ), ?_⟩
    have h := PadicInt.appr_spec n x
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast] at h
    have h2 : ((x - (PadicInt.appr x n : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ]) =
        ξ - (((PadicInt.appr x n : ℕ) : ℤ) : ℚ_[ℓ]) := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
      push_cast
      rfl
    rw [PadicInt.norm_def, h2] at h
    exact h
  set M : ℕ := ℓ ^ n with hM
  set B : ℕ := Nat.sqrt M with hB
  have hM0 : M ≠ 0 := pow_ne_zero _ hℓ.out.ne_zero
  have : NeZero M := ⟨hM0⟩
  have hM1 : 1 < M := Nat.one_lt_pow (by omega) hℓ.out.one_lt
  let f : Fin (B + 1) × Fin (B + 1) → ZMod M :=
    fun pq => ((pq.1 : ℕ) : ZMod M) - ((pq.2 : ℕ) : ZMod M) * (z : ZMod M)
  have hcard : Fintype.card (ZMod M) < Fintype.card (Fin (B + 1) × Fin (B + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    have := Nat.lt_succ_sqrt' M
    rw [← hB, Nat.succ_eq_add_one, sq] at this
    exact this
  obtain ⟨u, w, huw, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  set a : ℤ := ((u.1 : ℕ) : ℤ) - ((w.1 : ℕ) : ℤ) with ha
  set b : ℤ := ((u.2 : ℕ) : ℤ) - ((w.2 : ℕ) : ℤ) with hb
  have hdvd : (M : ℤ) ∣ a - b * z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [f] at hf
    push_cast [ha, hb]
    linear_combination hf
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  have hw1 := w.1.isLt
  have hw2 := w.2.isLt
  have haB : |a| ≤ B := by rw [abs_le]; constructor <;> omega
  have hbB : |b| ≤ B := by rw [abs_le]; constructor <;> omega
  have hBM : B < M := Nat.sqrt_lt_self hM1
  have hb0 : b ≠ 0 := by
    intro hb0
    have ha0 : a ≠ 0 := by
      intro ha0
      apply huw
      ext <;> omega
    have hdvd' : (M : ℤ) ∣ a := by simpa [hb0] using hdvd
    exact ha0 (Int.eq_zero_of_abs_lt_dvd hdvd' (by omega))
  refine ⟨a, b, hb0, ?_, ?_⟩
  · have hmax : max |a| |b| ≤ (B : ℤ) := max_le haB hbB
    have hmax0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
    have hB2 := Nat.sqrt_le' M
    have : ((max |a| |b| : ℤ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hmax
    calc (((max |a| |b| : ℤ) : ℝ)) ^ 2 ≤ (B : ℝ) ^ 2 := by
          gcongr
      _ ≤ (M : ℝ) := by exact_mod_cast hB2
      _ = (ℓ : ℝ) ^ n := by rw [hM]; push_cast; rfl
  · have h1 : ‖(((a - b * z : ℤ)) : ℚ_[ℓ])‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
      have := (Padic.norm_int_le_pow_iff_dvd (p := ℓ) (a - b * z) n).mpr (by exact_mod_cast hdvd)
      rwa [zpow_neg, zpow_natCast] at this
    have h2 : ‖(b : ℚ_[ℓ]) * ((z : ℚ_[ℓ]) - ξ)‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
      rw [norm_mul, ← norm_neg ((z : ℚ_[ℓ]) - ξ), neg_sub]
      calc ‖(b : ℚ_[ℓ])‖ * ‖ξ - (z : ℚ_[ℓ])‖ ≤ 1 * ((ℓ : ℝ) ^ n)⁻¹ :=
            mul_le_mul (Padic.norm_int_le_one b) hz (norm_nonneg _) zero_le_one
        _ = ((ℓ : ℝ) ^ n)⁻¹ := one_mul _
    calc ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * ξ‖
        = ‖(((a - b * z : ℤ)) : ℚ_[ℓ]) + (b : ℚ_[ℓ]) * ((z : ℚ_[ℓ]) - ξ)‖ := by
          congr 1; push_cast; ring
      _ ≤ max ‖(((a - b * z : ℤ)) : ℚ_[ℓ])‖ ‖(b : ℚ_[ℓ]) * ((z : ℚ_[ℓ]) - ξ)‖ :=
          Padic.nonarchimedean _ _
      _ ≤ ((ℓ : ℝ) ^ n)⁻¹ := max_le h1 h2

/-- Division by the gcd. -/
lemma reduce_pair (ξ : ℚ_[ℓ]) (n : ℕ) (a b : ℤ) (hb : b ≠ 0)
    (hH : (((max |a| |b| : ℤ) : ℝ)) ^ 2 ≤ (ℓ : ℝ) ^ n)
    (happ : ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * ξ‖ ≤ ((ℓ : ℝ) ^ n)⁻¹) :
    ∃ a' b' : ℤ, b' ≠ 0 ∧ Int.gcd a' b' = 1 ∧
      ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * ξ‖ ≤ ((((max |a'| |b'| : ℤ) : ℝ)) ^ 2)⁻¹ ∧
      ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * ξ‖ ^ 2 ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
  set g : ℕ := Int.gcd a b with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right a hb
  set a' := a / (g : ℤ)
  set b' := b / (g : ℤ)
  have ha : a = g * a' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hb' : b = g * b' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hb'0 : b' ≠ 0 := by rintro h; rw [h, mul_zero] at hb'; exact hb hb'
  have hcop : Int.gcd a' b' = 1 := Int.gcd_div_gcd_div_gcd hg0
  refine ⟨a', b', hb'0, hcop, ?_⟩
  set H' : ℤ := max |a'| |b'| with hH'
  have hH'1 : (1 : ℝ) ≤ (H' : ℝ) := by
    have : 1 ≤ |b'| := Int.one_le_abs hb'0
    exact_mod_cast this.trans (le_max_right _ _)
  have hmax : max |a| |b| = (g : ℤ) * H' := by
    rw [ha, hb', abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ g),
      ← mul_max_of_nonneg _ _ (by positivity : (0 : ℤ) ≤ g)]
  rw [hmax] at hH
  push_cast at hH
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
  have hX : (0 : ℝ) < (ℓ : ℝ) ^ n := by have := hℓ.out.pos; positivity
  -- `‖a' − b' ξ‖ ≤ g ℓ^{−n}`
  have hred : ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * ξ‖ ≤ (g : ℝ) * ((ℓ : ℝ) ^ n)⁻¹ := by
    have hgne : ((g : ℕ) : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hg0.ne'
    have hdecomp : (a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * ξ =
        ((g : ℕ) : ℚ_[ℓ])⁻¹ * ((a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * ξ) := by
      rw [ha, hb']
      push_cast
      rw [mul_assoc ((g : ℕ) : ℚ_[ℓ]), ← mul_sub, ← mul_assoc, inv_mul_cancel₀ hgne, one_mul]
    rw [hdecomp, norm_mul, mul_comm, mul_comm (g : ℝ)]
    exact mul_le_mul happ (norm_natCast_inv_le_self g hg0.ne') (norm_nonneg _) (by positivity)
  have hnn := norm_nonneg ((a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * ξ)
  constructor
  · refine hred.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hX, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (g : ℝ) * (H' : ℝ) ^ 2 ≤ (g : ℝ) * (g : ℝ) * (H' : ℝ) ^ 2 := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) hgR
      _ = ((g : ℝ) * (H' : ℝ)) ^ 2 := by ring
      _ ≤ (ℓ : ℝ) ^ n := hH
  · calc ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * ξ‖ ^ 2 ≤ ((g : ℝ) * ((ℓ : ℝ) ^ n)⁻¹) ^ 2 := by gcongr
      _ = (g : ℝ) ^ 2 * ((ℓ : ℝ) ^ n)⁻¹ * ((ℓ : ℝ) ^ n)⁻¹ := by ring
      _ ≤ (ℓ : ℝ) ^ n * ((ℓ : ℝ) ^ n)⁻¹ * ((ℓ : ℝ) ^ n)⁻¹ := by
          gcongr
          calc (g : ℝ) ^ 2 ≤ ((g : ℝ) * (H' : ℝ)) ^ 2 := by
                gcongr
                exact le_mul_of_one_le_right (by positivity) hH'1
            _ ≤ _ := hH
      _ = ((ℓ : ℝ) ^ n)⁻¹ := by rw [mul_inv_cancel₀ hX.ne', one_mul]

theorem sharp_of_irrational' : StatementIrrational → StatementSharp := by
  intro hirr ℓ hℓ r hr0 hr1 hnum hden H₀
  set ξ := logL ℓ r with hξdef
  have hξ : ‖ξ‖ ≤ 1 := norm_logL_le_one r hnum hden
  have hpos : ∀ a b : ℤ, b ≠ 0 → 0 < ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * ξ‖ := by
    intro a b hb
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    apply hirr ℓ r hr0 hr1 hnum hden ((a : ℚ) / b)
    have hb' : (b : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hb
    push_cast
    rw [h]
    field_simp
    exact hξdef.symm
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℤ, b ≠ 0 → |a| ≤ H₀ → |b| ≤ H₀ →
      δ ≤ ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * ξ‖ := by
    let T : Finset (ℤ × ℤ) := ((Finset.Icc (-(H₀ : ℤ)) H₀) ×ˢ (Finset.Icc (-(H₀ : ℤ)) H₀)).filter
      (fun p : ℤ × ℤ => p.2 ≠ 0)
    have hmem : ∀ a b : ℤ, b ≠ 0 → |a| ≤ H₀ → |b| ≤ H₀ → (a, b) ∈ T := by
      intro a b hb ha hb'
      rw [abs_le] at ha hb'
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨ha, hb'⟩, hb⟩
    by_cases hT : T.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ :=
        Finset.exists_min_image T (fun p : ℤ × ℤ => ‖(p.1 : ℚ_[ℓ]) - (p.2 : ℚ_[ℓ]) * ξ‖) hT
      refine ⟨_, hpos p0.1 p0.2 (Finset.mem_filter.mp hp0).2, fun a b hb ha hb' => ?_⟩
      exact hmin (a, b) (hmem a b hb ha hb')
    · exact ⟨1, one_pos, fun a b hb ha hb' => absurd ⟨(a, b), hmem a b hb ha hb'⟩ hT⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((ℓ : ℝ) ^ n)⁻¹ < δ ^ 2 := by
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos hδ 2) (inv_lt_one_of_one_lt₀ hℓ1)
    exact ⟨n, by rwa [inv_pow] at hn⟩
  obtain ⟨a, b, hb, hH, happ⟩ := dirichlet ξ hξ (n + 1) (by omega)
  obtain ⟨a', b', hb', hcop, hbd, hsq⟩ := reduce_pair ξ (n + 1) a b hb hH happ
  refine ⟨a', b', hb', hcop, ?_, hbd⟩
  by_contra hlt
  rw [not_le] at hlt
  have ha' : |a'| ≤ H₀ := (le_max_left _ _).trans hlt.le
  have hb'' : |b'| ≤ H₀ := (le_max_right _ _).trans hlt.le
  have h1 := hδle a' b' hb' ha' hb''
  have h2 : δ ^ 2 ≤ ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * ξ‖ ^ 2 := by gcongr
  have h3 : ((ℓ : ℝ) ^ (n + 1))⁻¹ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.one_lt.le
    gcongr
    omega
  linarith

end

end RidoutPadic.Basics
