import RidoutPadic.Assembly.Machine

/-!
# Theorem M in the window, for normalised `R` and `ℓ ∤ b` (paper, §6; `MixedCoreStatement`)

Suppose `MixedCoreStatement` fails for `(ℓ, R, Ξ, v, C, ε)`: there are pairs `(a, b)` with `b` arbitrarily large,
`ℓ ∤ b`, `|a − b log R| ≤ C b` and `|log R − a/b| · |a − bΞ|_ℓ ≤ b^{−2−ε}`.

* **Window wrinkle.** If `|log R − a/b| > 1`, then `MprimeCoreStatement` (with `ε/2`) and `H(a, b) ≤ (C + |log R| + 1) b`
  contradict the failure for `b` large. So the bad pairs have `|log R − a/b| ≤ 1`, i.e. archimedean exponent `≥ 0`.
* **Profiles without compactness.** Put `s = 2 + ε/2`, `δ = ε/4`, `N = ⌈s/δ⌉`. Each bad pair has a level `k ≤ N`:
  `|log R − a/b| ≤ b^{−kδ}`, and `> b^{−(k+1)δ}` unless `k = N`. Some level `k` carries cofinally many bad pairs
  (finite pigeonhole). With `ν = min(kδ, s)` and `t = s − ν`, those pairs satisfy `|log R − a/b| ≤ b^{−ν}` and
  `|a − bΞ|_ℓ ≤ e^{−t ⌈log b⌉}` (for `b` large), with `ν + t = s` exactly.
* **Machine.** `no_pData` (paper, §§5–7) gives the contradiction.
-/

set_option autoImplicit false

namespace RidoutPadic.Assembly

open Filter
open scoped Topology

noncomputable section

theorem logData_norm_le_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {R : ℚ} {Ξ : ℚ_[ℓ]} {v : ℕ}
    (h : LogData ℓ R Ξ v) : ‖Ξ‖ ≤ 1 := by
  refine h.norm_le.trans ?_
  apply zpow_le_one_of_nonpos₀
  · exact_mod_cast hℓ.out.one_lt.le
  · simp

theorem norm_natCast_le_one' {ℓ : ℕ} [Fact ℓ.Prime] (b : ℕ) : ‖(b : ℚ_[ℓ])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := ℓ) (b : ℤ)
  simpa using this

theorem norm_sub_mul_le_one {ℓ : ℕ} [Fact ℓ.Prime] {Ξ : ℚ_[ℓ]} (hΞ : ‖Ξ‖ ≤ 1) (a : ℤ) (b : ℕ) :
    ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le (Padic.norm_int_le_one a) ?_)
  rw [norm_neg, norm_mul]
  calc ‖(b : ℚ_[ℓ])‖ * ‖Ξ‖ ≤ 1 * 1 :=
        mul_le_mul (norm_natCast_le_one' b) hΞ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem eventually_le_rpow (c δ : ℝ) (hδ : 0 < δ) : ∀ᶠ b : ℕ in atTop, c ≤ (b : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- `b^{−(2+ε)} < (C' b)^{−(2+ε/2)}` once `C'^{2+ε/2} < b^{ε/2}`. -/
theorem rpow_absorb {b C' ε : ℝ} (hb : 0 < b) (hC' : 0 < C')
    (hbig : C' ^ (2 + ε / 2) < b ^ (ε / 2)) :
    b ^ (-(2 + ε)) < (C' * b) ^ (-(2 + ε / 2)) := by
  rw [Real.mul_rpow hC'.le hb.le]
  have h1 : b ^ (-(2 + ε)) = b ^ (-(2 + ε / 2)) * (b ^ (ε / 2))⁻¹ := by
    rw [← Real.rpow_neg hb.le, ← Real.rpow_add hb]
    congr 1; ring
  have h2 : C' ^ (-(2 + ε / 2)) = (C' ^ (2 + ε / 2))⁻¹ := Real.rpow_neg hC'.le _
  rw [h1, h2, mul_comm]
  have hp : 0 < b ^ (-(2 + ε / 2)) := Real.rpow_pos_of_pos hb _
  have hc : 0 < C' ^ (2 + ε / 2) := Real.rpow_pos_of_pos hC' _
  apply mul_lt_mul_of_pos_right _ hp
  exact inv_strictAnti₀ hc hbig

theorem mixedCore_of_aux (analytic : PadicAnalyticStatement) (bridge : RatMinorBridgeStatement)
    (cleared : ClearedIntegralityStatement) (mprime : MprimeCoreStatement) :
    MixedCoreStatement := by
  classical
  intro ℓ _ R Ξ v hR hne hnum hden hlog C hC ε hε
  set ξ : ℝ := Real.log (R : ℝ) with hξ
  set C' : ℝ := C + |ξ| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hΞ1 : ‖Ξ‖ ≤ 1 := logData_norm_le_one hlog
  set s : ℝ := 2 + ε / 2 with hs
  set δ : ℝ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set N : ℕ := ⌈s / δ⌉₊ with hN
  -- `MprimeCoreStatement` at `ε / 2`
  obtain ⟨H₀, hH₀⟩ := mprime ℓ R Ξ v hR hne hnum hden hlog (ε / 2) (by linarith)
  -- the thresholds
  have hev : ∀ᶠ b : ℕ in atTop, H₀ ≤ b ∧ 1 ≤ b ∧ C' ^ (2 + ε / 2) < (b : ℝ) ^ (ε / 2) ∧
      Real.exp s ≤ (b : ℝ) ^ (ε / 4) := by
    refine (eventually_ge_atTop H₀).and ((eventually_ge_atTop 1).and
      (((eventually_le_rpow (C' ^ (2 + ε / 2) + 1) (ε / 2) (by positivity)).mono ?_).and
        (eventually_le_rpow (Real.exp s) (ε / 4) (by positivity))))
    intro b hb
    linarith
  obtain ⟨QA, hQA⟩ := Filter.eventually_atTop.mp hev
  by_contra hfail
  push Not at hfail
  -- the window wrinkle: bad pairs with large `b` have `|ξ − a/b| ≤ 1`
  have hwin : ∀ a : ℤ, ∀ b : ℕ, QA ≤ b → ¬ ℓ ∣ b → |(a : ℝ) - (b : ℝ) * ξ| ≤ C * b →
      |ξ - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ (b : ℝ) ^ (-(2 + ε)) →
      |ξ - (a : ℝ) / b| ≤ 1 := by
    intro a b hb hdvd hw hbad
    obtain ⟨hbH, hb1, hbig, -⟩ := hQA b hb
    by_contra hgt
    push Not at hgt
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
    have hH : (H₀ : ℤ) ≤ max |a| (b : ℤ) := le_trans (by exact_mod_cast hbH) (le_max_right _ _)
    have hm := hH₀ a b (by omega) hdvd hH
    set Hab : ℝ := ((max |a| (b : ℤ) : ℤ) : ℝ) with hHab
    have hHab_eq : Hab = max |(a : ℝ)| (b : ℝ) := by
      rw [hHab]; push_cast; rfl
    have hbHab : (b : ℝ) ≤ Hab := by rw [hHab_eq]; exact le_max_right _ _
    have hHabC : Hab ≤ C' * b := by
      rw [hHab_eq]
      apply max_le
      · have h1 : |(a : ℝ)| ≤ |(a : ℝ) - (b : ℝ) * ξ| + |(b : ℝ) * ξ| := by
          have := abs_add_le ((a : ℝ) - (b : ℝ) * ξ) ((b : ℝ) * ξ)
          simpa using this
        rw [abs_mul, abs_of_pos hbpos] at h1
        nlinarith [abs_nonneg ξ]
      · nlinarith [abs_nonneg ξ]
    have hHabpos : 0 < Hab := lt_of_lt_of_le hbpos hbHab
    have h1 : (C' * b) ^ (-(2 + ε / 2)) ≤ Hab ^ (-(2 + ε / 2)) :=
      Real.rpow_le_rpow_of_nonpos hHabpos hHabC (by linarith)
    have h2 := rpow_absorb hbpos hC'pos hbig
    have h3 : ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤
        |ξ - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
      have := mul_le_mul_of_nonneg_right hgt.le (norm_nonneg ((a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ))
      linarith
    linarith
  -- levels
  let Good : ℕ → ℤ → ℕ → Prop := fun k a b =>
    ¬ ℓ ∣ b ∧ |(a : ℝ) - (b : ℝ) * ξ| ≤ C * b ∧
      |ξ - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ (b : ℝ) ^ (-(2 + ε)) ∧
      |ξ - (a : ℝ) / b| ≤ (b : ℝ) ^ (-((k : ℝ) * δ)) ∧
      (k = N ∨ (b : ℝ) ^ (-(((k : ℝ) + 1) * δ)) < |ξ - (a : ℝ) / b|)
  have hlevel : ∃ k, k ≤ N ∧ ∀ Q : ℕ, ∃ a : ℤ, ∃ b : ℕ, Q ≤ b ∧ Good k a b := by
    by_contra hno
    have hQ : ∀ k : ℕ, ∃ Q : ℕ, k ≤ N → ∀ a : ℤ, ∀ b : ℕ, Q ≤ b → ¬ Good k a b := by
      intro k
      by_cases hk : k ≤ N
      · have h1 : ¬ ∀ Q : ℕ, ∃ a : ℤ, ∃ b : ℕ, Q ≤ b ∧ Good k a b := fun h => hno ⟨k, hk, h⟩
        push Not at h1
        obtain ⟨Q, hQ⟩ := h1
        exact ⟨Q, fun _ a b hb hg => hQ a b hb hg⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose Qf hQf using hQ
    let Qs : ℕ := QA + ∑ k ∈ Finset.range (N + 1), Qf k
    obtain ⟨a, b, hb, hdvd, hw, hbad⟩ := hfail Qs
    have hbA : QA ≤ b := le_trans (Nat.le_add_right _ _) hb
    have hle1 := hwin a b hbA hdvd hw hbad
    have hex : ∃ k : ℕ, k = N ∨ (b : ℝ) ^ (-(((k : ℝ) + 1) * δ)) < |ξ - (a : ℝ) / b| :=
      ⟨N, Or.inl rfl⟩
    let k := Nat.find hex
    have hkspec : k = N ∨ (b : ℝ) ^ (-(((k : ℝ) + 1) * δ)) < |ξ - (a : ℝ) / b| :=
      Nat.find_spec hex
    have hkN : k ≤ N := Nat.find_min' hex (Or.inl rfl)
    have hkle : |ξ - (a : ℝ) / b| ≤ (b : ℝ) ^ (-((k : ℝ) * δ)) := by
      by_cases hk0 : k = 0
      · rw [hk0]
        simpa using hle1
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hmin := Nat.find_min hex (show j < k by omega)
        push Not at hmin
        have h2 := hmin.2
        have hkj : (k : ℝ) = (j : ℝ) + 1 := by rw [hj]; push_cast; ring
        rw [hkj]
        exact h2
    have hQk : Qf k ≤ b := by
      have h1 : Qf k ≤ ∑ j ∈ Finset.range (N + 1), Qf j :=
        Finset.single_le_sum (f := Qf) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
    exact hQf k hkN a b hQk ⟨hdvd, hw, hbad, hkle, hkspec⟩
  obtain ⟨k, hkN, hk⟩ := hlevel
  -- the exponents
  set nu : ℝ := min ((k : ℝ) * δ) s with hnu
  set t : ℝ := s - nu with ht
  have hs2 : 2 < s := by linarith
  have hnu0 : 0 ≤ nu := le_min (by positivity) (by linarith)
  have hnus : nu ≤ s := min_le_right _ _
  have ht0 : 0 ≤ t := by linarith
  have hts : t ≤ s := by linarith
  have hsum : nu + t = s := by ring
  have hNs : s ≤ (N : ℝ) * δ := by
    have := Nat.le_ceil (s / δ)
    rw [← hN] at this
    rwa [div_le_iff₀ hδ0] at this
  have hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
      |Real.log (R : ℝ) - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) ∧
      ‖(p : ℚ_[ℓ]) - (q : ℚ_[ℓ]) * Ξ‖ ≤ Real.exp (-(t * (⌈Real.log q⌉₊ : ℝ))) ∧ ¬ ℓ ∣ q := by
    intro Q
    obtain ⟨a, b, hb, hdvd, hw, hprod, hle, hor⟩ := hk (max Q QA)
    have hbA : QA ≤ b := le_trans (le_max_right _ _) hb
    obtain ⟨-, hb1, -, hexp⟩ := hQA b hbA
    have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hbpos : (0 : ℝ) < b := by linarith
    refine ⟨a, b, le_trans (le_max_left _ _) hb, ?_, ?_, hdvd⟩
    · refine hle.trans ?_
      apply Real.rpow_le_rpow_of_exponent_le hb1r
      have : nu ≤ (k : ℝ) * δ := min_le_left _ _
      linarith
    · by_cases hks : s ≤ (k : ℝ) * δ
      · -- `t = 0`
        have hnu_eq : nu = s := min_eq_right hks
        have ht_eq : t = 0 := by rw [ht, hnu_eq]; ring
        rw [ht_eq, zero_mul, neg_zero, Real.exp_zero]
        exact norm_sub_mul_le_one hΞ1 a b
      · push Not at hks
        have hnu_eq : nu = (k : ℝ) * δ := min_eq_left hks.le
        have hlt : (b : ℝ) ^ (-(((k : ℝ) + 1) * δ)) < |ξ - (a : ℝ) / b| := by
          rcases hor with hkN' | hlt
          · exfalso
            rw [hkN'] at hks
            linarith
          · exact hlt
        have hpos : 0 < |ξ - (a : ℝ) / b| := lt_trans (Real.rpow_pos_of_pos hbpos _) hlt
        have hn : ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ (b : ℝ) ^ (-(2 + ε)) / |ξ - (a : ℝ) / b| := by
          rw [le_div_iff₀ hpos]
          linarith [mul_comm (|ξ - (a : ℝ) / b|) ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖]
        have h2 : (b : ℝ) ^ (-(2 + ε)) / |ξ - (a : ℝ) / b| ≤
            (b : ℝ) ^ (-(2 + ε)) / (b : ℝ) ^ (-(((k : ℝ) + 1) * δ)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hbpos.le _)
            (Real.rpow_pos_of_pos hbpos _) hlt.le
        have h3 : (b : ℝ) ^ (-(2 + ε)) / (b : ℝ) ^ (-(((k : ℝ) + 1) * δ)) =
            (b : ℝ) ^ (-t) * (b : ℝ) ^ (-(ε / 4)) := by
          rw [← Real.rpow_sub hbpos, ← Real.rpow_add hbpos]
          congr 1
          rw [ht, hnu_eq, hs, hδ]
          ring
        have h4 : (b : ℝ) ^ (-(ε / 4)) ≤ Real.exp (-t) := by
          rw [Real.rpow_neg hbpos.le, Real.exp_neg]
          apply inv_anti₀ (Real.exp_pos t)
          exact (Real.exp_le_exp.mpr hts).trans hexp
        have h5 : (b : ℝ) ^ (-t) = Real.exp (-(t * Real.log b)) := by
          rw [Real.rpow_def_of_pos hbpos]
          congr 1; ring
        have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1r
        have h6 : (⌈Real.log (b : ℝ)⌉₊ : ℝ) ≤ Real.log b + 1 := (Nat.ceil_lt_add_one hlogb).le
        have h7 : (b : ℝ) ^ (-t) * (b : ℝ) ^ (-(ε / 4)) ≤
            Real.exp (-(t * Real.log b)) * Real.exp (-t) := by
          rw [h5]
          exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        have h8 : Real.exp (-(t * Real.log b)) * Real.exp (-t) ≤
            Real.exp (-(t * (⌈Real.log (b : ℝ)⌉₊ : ℝ))) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        calc ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ≤ (b : ℝ) ^ (-(2 + ε)) / |ξ - (a : ℝ) / b| := hn
          _ ≤ _ := h2
          _ = _ := h3
          _ ≤ _ := h7
          _ ≤ _ := h8
  obtain ⟨d0⟩ := RationalLogReview.Parameters.exists_rational_log_fixed_parameters R s
    (machineLambda ℓ v) RationalLogReview.Analytic.collisionConstant hs2 (machineLambda_pos ℓ v)
    RationalLogReview.Analytic.collisionConstant_pos
  obtain ⟨D⟩ := exists_pData ℓ R Ξ s nu t (machineLambda ℓ v)
    RationalLogReview.Analytic.collisionConstant (by linarith) (machineLambda_pos ℓ v) d0 hbad
  exact no_pData analytic bridge cleared hR hne hden hlog hnu0 ht0 hsum hs2 D

end

end RidoutPadic.Assembly
