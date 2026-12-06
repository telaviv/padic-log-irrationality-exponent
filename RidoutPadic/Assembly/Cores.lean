import RidoutPadic.Assembly.Mixed
import RidoutLog.Final

/-!
# From the cores to the frozen statements (paper, §§5–7, `D = ∅`, `P = {ℓ}`)

* **Normalisation** (§1.3): `R = r^N`, `N = logIndex ℓ`, `Ξ = padicLogOne ℓ R = N · log_ℓ r`, and
  `LogData ℓ R Ξ (logDepth ℓ)` from `PadicBasicsStatement`.
* **Global forms** (Lemma 4.5, adapted). The cores give the bounds for `ℓ ∤ b` and `b` (resp. `H(a, b)`) large.
  * Scaling by a fixed `k ≡ 1 mod ℓ` (`k ≥` the thresholds) turns them into bounds with a constant, for all `b ≥ 1`
    with `ℓ ∤ b`: `|ka − kbΞ|_ℓ = |a − bΞ|_ℓ` and `|log R − ka/(kb)| = |log R − a/b|`.
  * For `b = ℓ^e b'` with `ℓ ∤ b'`: if `ℓ^e ∣ a`, strip `ℓ^e` (`|a − bΞ|_ℓ = ℓ^{−e} |a′ − b′Ξ|_ℓ`); otherwise
    `|a − bΞ|_ℓ ≥ |a|_ℓ > ℓ^{−e}`, which suffices for M′, and for M is paired with Theorem R for `log R` at the prime
    `ℓ` (`RidoutLog.log_primePart_bound`, `|log R − a/b| > ℓ^{v_ℓ(b)} b^{−2−ε}`).
* **Transfer** (Lemma 4.3): apply the `R`-bounds to `(N a, b)`.
* **Irrationality** (Lemma 4.2): if `Ξ = c ∈ ℚ`, the pair `(num c, den c)` has `|a − bΞ|_ℓ = 0`, against the global
  form of M′.
* **M3** (§4.5): split at `|log r − a/b| ≤ 1` (Theorem M with window `1`) versus `> 1` (Theorem M′).
-/

set_option autoImplicit false

namespace RidoutPadic.Assembly

open Filter

noncomputable section

/-! ### Elementary helpers -/

theorem norm_mul_cancel_unit {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk : ¬ ℓ ∣ k) (x : ℚ_[ℓ]) :
    ‖(k : ℚ_[ℓ]) * x‖ = ‖x‖ := by
  rw [norm_mul, padicNorm_natCast_eq_one hk, one_mul]

theorem norm_gt_of_not_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {Ξ : ℚ_[ℓ]} (hΞ : ‖Ξ‖ ≤ 1) {a : ℤ}
    {b e : ℕ} (hb : ℓ ^ e ∣ b) (ha : ¬ ((ℓ : ℤ) ^ e) ∣ a) :
    (ℓ : ℝ) ^ (-(e : ℤ)) < ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
  have h1 : (ℓ : ℝ) ^ (-(e : ℤ)) < ‖(a : ℚ_[ℓ])‖ := by
    by_contra h
    push Not at h
    exact ha ((Padic.norm_int_le_pow_iff_dvd a e).mp h)
  have hb' : ‖(b : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(e : ℤ)) := by
    have hbz : ((ℓ : ℤ) ^ e) ∣ (b : ℤ) := by exact_mod_cast hb
    have := (Padic.norm_int_le_pow_iff_dvd (b : ℤ) e).mpr hbz
    simpa using this
  have h2 : ‖(b : ℚ_[ℓ]) * Ξ‖ ≤ (ℓ : ℝ) ^ (-(e : ℤ)) := by
    rw [norm_mul]
    calc ‖(b : ℚ_[ℓ])‖ * ‖Ξ‖ ≤ (ℓ : ℝ) ^ (-(e : ℤ)) * 1 :=
          mul_le_mul hb' hΞ (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h3 : ‖(a : ℚ_[ℓ])‖ ≤ max ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ ‖(b : ℚ_[ℓ]) * Ξ‖ := by
    have := Padic.nonarchimedean ((a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ) ((b : ℚ_[ℓ]) * Ξ)
    simpa using this
  rcases le_max_iff.mp h3 with h | h
  · linarith
  · linarith

theorem exists_split (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {b : ℕ} (hb : 0 < b) :
    ∃ e b' : ℕ, b = ℓ ^ e * b' ∧ 0 < b' ∧ ¬ ℓ ∣ b' :=
  ⟨b.factorization ℓ, b / ℓ ^ (b.factorization ℓ),
    (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm,
    Nat.div_pos (Nat.ordProj_le _ hb.ne') (pow_pos hℓ.out.pos _),
    Nat.not_dvd_ordCompl hℓ.out hb.ne'⟩

theorem not_dvd_one_add_mul {ℓ : ℕ} (hℓ : ℓ.Prime) (n : ℕ) : ¬ ℓ ∣ ℓ * n + 1 := by
  intro h
  have : ℓ ∣ 1 := (Nat.dvd_add_right (dvd_mul_right ℓ n)).mp h
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

theorem pow_split_le {L X κ : ℝ} (hL : 1 ≤ L) (hX : 0 < X) (hκ : 1 ≤ κ) :
    (L * X) ^ (-κ) ≤ L⁻¹ * X ^ (-κ) := by
  rw [Real.mul_rpow (by linarith) hX.le]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX.le _)
  calc L ^ (-κ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = L⁻¹ := Real.rpow_neg_one L

theorem exists_rpow_ge (c δ : ℝ) (hδ : 0 < δ) : ∃ X : ℕ, ∀ y : ℝ, (X : ℝ) ≤ y → c ≤ y ^ δ := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hδ).eventually_ge_atTop c)
  exact ⟨⌈X⌉₊, fun y hy => hX y ((Nat.le_ceil X).trans hy)⟩

/-- `H^{−(κ+δ)} < c₀ H^{−κ}` once `1/c₀ < H^δ`. -/
theorem rpow_lt_of_big {H c₀ κ δ : ℝ} (hH : 0 < H) (hc₀ : 0 < c₀) (hbig : 1 / c₀ < H ^ δ) :
    H ^ (-(κ + δ)) < c₀ * H ^ (-κ) := by
  have h1 : H ^ (-(κ + δ)) = H ^ (-κ) * (H ^ δ)⁻¹ := by
    rw [← Real.rpow_neg hH.le δ, ← Real.rpow_add hH]
    congr 1; ring
  rw [h1, mul_comm c₀]
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hH _)
  have h2 : (H ^ δ)⁻¹ < (1 / c₀)⁻¹ := inv_strictAnti₀ (by positivity) hbig
  simpa using h2

theorem intMax_cast (a : ℤ) (b : ℕ) :
    (((max |a| (b : ℤ)) : ℤ) : ℝ) = max |(a : ℝ)| (b : ℝ) := by
  push_cast; rfl

/-! ### Global forms of the cores for normalised `R` -/

section Global

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {R : ℚ} {Ξ : ℚ_[ℓ]} {v : ℕ}

/-- **Global M′ for `R`**: `c · H(a, b)^{−2−ε} ≤ |a − bΞ|_ℓ` for all `a` and all `b ≥ 1`. -/
theorem global_mprime (mprime : MprimeCoreStatement)
    (hR : 0 < R) (hne : R ≠ 1) (hnum : ¬ (ℓ : ℤ) ∣ R.num) (hden : ¬ ℓ ∣ R.den)
    (hlog : LogData ℓ R Ξ v) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ a : ℤ, ∀ b : ℕ, 0 < b →
      c * (max |(a : ℝ)| (b : ℝ)) ^ (-(2 + ε)) ≤ ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
  obtain ⟨H₀, hH₀⟩ := mprime ℓ R Ξ v hR hne hnum hden hlog ε hε
  set k : ℕ := ℓ * H₀ + 1 with hk_def
  have hk : ¬ ℓ ∣ k := not_dvd_one_add_mul hℓ.out H₀
  have hk1 : 1 ≤ k := by omega
  have hkH : H₀ ≤ k := by
    have := hℓ.out.one_lt
    nlinarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set c : ℝ := (k : ℝ) ^ (-(2 + ε)) with hc_def
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hkr (by linarith)
  have hcop : ∀ a : ℤ, ∀ b : ℕ, 0 < b → ¬ ℓ ∣ b →
      c * (max |(a : ℝ)| (b : ℝ)) ^ (-(2 + ε)) ≤ ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
    intro a b hb hbl
    have hkb : ¬ ℓ ∣ k * b := fun h => ((Nat.Prime.dvd_mul hℓ.out).mp h).elim hk hbl
    have hH : (H₀ : ℤ) ≤ max |(k : ℤ) * a| ((k * b : ℕ) : ℤ) :=
      le_trans (by exact_mod_cast hkH.trans (Nat.le_mul_of_pos_right k hb)) (le_max_right _ _)
    have hm := hH₀ ((k : ℤ) * a) (k * b) (Nat.mul_pos (by omega) hb) hkb hH
    have hHeq : (((max |(k : ℤ) * a| ((k * b : ℕ) : ℤ)) : ℤ) : ℝ) =
        (k : ℝ) * max |(a : ℝ)| (b : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k),
        mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ k)]
    have hX : 0 ≤ max |(a : ℝ)| (b : ℝ) := le_trans (abs_nonneg _) (le_max_left _ _)
    rw [hHeq, Real.mul_rpow (by positivity) hX] at hm
    have hnorm : ‖((((k : ℤ) * a : ℤ)) : ℚ_[ℓ]) - (((k * b : ℕ)) : ℚ_[ℓ]) * Ξ‖ =
        ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
      have : ((((k : ℤ) * a : ℤ)) : ℚ_[ℓ]) - (((k * b : ℕ)) : ℚ_[ℓ]) * Ξ =
          (k : ℚ_[ℓ]) * ((a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ) := by push_cast; ring
      rw [this, norm_mul_cancel_unit hk]
    rw [hnorm] at hm
    exact hm.le
  refine ⟨c, hc0, hc1, ?_⟩
  intro a b hb
  obtain ⟨e, b', rfl, hb'0, hb'ℓ⟩ := exists_split ℓ hb
  have hLe : (1 : ℝ) ≤ (ℓ : ℝ) ^ e := one_le_pow₀ (by exact_mod_cast hℓ.out.one_lt.le)
  by_cases ha : ((ℓ : ℤ) ^ e) ∣ a
  · obtain ⟨a', rfl⟩ := ha
    have h1 := hcop a' b' hb'0 hb'ℓ
    have hHeq : max |((((ℓ : ℤ) ^ e * a' : ℤ)) : ℝ)| (((ℓ ^ e * b' : ℕ)) : ℝ) =
        (ℓ : ℝ) ^ e * max |(a' : ℝ)| (b' : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    have hnorm : ‖((((ℓ : ℤ) ^ e * a' : ℤ)) : ℚ_[ℓ]) - (((ℓ ^ e * b' : ℕ)) : ℚ_[ℓ]) * Ξ‖ =
        ((ℓ : ℝ) ^ e)⁻¹ * ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * Ξ‖ := by
      have : ((((ℓ : ℤ) ^ e * a' : ℤ)) : ℚ_[ℓ]) - (((ℓ ^ e * b' : ℕ)) : ℚ_[ℓ]) * Ξ =
          (ℓ : ℚ_[ℓ]) ^ e * ((a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * Ξ) := by push_cast; ring
      rw [this, norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    rw [hHeq, hnorm]
    have hX : 0 < max |(a' : ℝ)| (b' : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hb'0) (le_max_right _ _)
    have h2 := pow_split_le hLe hX (show (1 : ℝ) ≤ 2 + ε by linarith)
    calc c * ((ℓ : ℝ) ^ e * max |(a' : ℝ)| (b' : ℝ)) ^ (-(2 + ε)) ≤
        c * (((ℓ : ℝ) ^ e)⁻¹ * (max |(a' : ℝ)| (b' : ℝ)) ^ (-(2 + ε))) :=
          mul_le_mul_of_nonneg_left h2 hc0.le
      _ = ((ℓ : ℝ) ^ e)⁻¹ * (c * (max |(a' : ℝ)| (b' : ℝ)) ^ (-(2 + ε))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · have h1 := norm_gt_of_not_dvd (logData_norm_le_one hlog) (b := ℓ ^ e * b')
      (Nat.dvd_mul_right _ _) ha
    set H := max |(a : ℝ)| (((ℓ ^ e * b' : ℕ)) : ℝ) with hH_def
    have hb1' : (1 : ℝ) ≤ b' := by exact_mod_cast hb'0
    have hbH : (((ℓ ^ e * b' : ℕ)) : ℝ) ≤ H := le_max_right _ _
    have hLb : (ℓ : ℝ) ^ e ≤ (((ℓ ^ e * b' : ℕ)) : ℝ) := by
      push_cast
      nlinarith
    have hH1 : 1 ≤ H := hLe.trans (hLb.trans hbH)
    have h2 : H ^ (-(2 + ε)) ≤ H ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    have h3 : H ^ (-1 : ℝ) ≤ (ℓ : ℝ) ^ (-(e : ℤ)) := by
      rw [Real.rpow_neg_one, zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (hLb.trans hbH)
    have h4 : c * H ^ (-(2 + ε)) ≤ H ^ (-(2 + ε)) := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ H by linarith) (-(2 + ε))
      nlinarith
    linarith

/-- **Global M for `R`**: `c · b^{−2−ε} ≤ |log R − a/b| · |a − bΞ|_ℓ` for all `a`, `b ≥ 1` in the window `C`. -/
theorem global_mixed (mixed : MixedCoreStatement)
    (hR : 0 < R) (hne : R ≠ 1) (hnum : ¬ (ℓ : ℤ) ∣ R.num) (hden : ¬ ℓ ∣ R.den)
    (hlog : LogData ℓ R Ξ v) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℤ, ∀ b : ℕ, 0 < b →
      |(a : ℝ) - (b : ℝ) * Real.log (R : ℝ)| ≤ C * b →
      c * (b : ℝ) ^ (-(2 + ε)) ≤
        |Real.log (R : ℝ) - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
  set ξ : ℝ := Real.log (R : ℝ) with hξ
  obtain ⟨Q, hQ⟩ := mixed ℓ R Ξ v hR hne hnum hden hlog C hC ε hε
  have hRid := RidoutLog.log_primePart_bound R hR hne {ℓ} (by simpa using hℓ.out) ε hε
  obtain ⟨QR, hQR⟩ := Filter.eventually_atTop.mp hRid
  set k : ℕ := ℓ * (Q + QR) + 1 with hk_def
  have hk : ¬ ℓ ∣ k := not_dvd_one_add_mul hℓ.out (Q + QR)
  have hk1 : 1 ≤ k := by omega
  have hkQ : Q + QR ≤ k := by
    have := hℓ.out.one_lt
    nlinarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  set c : ℝ := (k : ℝ) ^ (-(2 + ε)) with hc_def
  have hc0 : 0 < c := Real.rpow_pos_of_pos hkpos _
  -- scaling identities
  have hscale_rpow : ∀ b : ℕ, (((k * b : ℕ)) : ℝ) ^ (-(2 + ε)) = c * (b : ℝ) ^ (-(2 + ε)) := by
    intro b
    push_cast
    rw [Real.mul_rpow hkpos.le (Nat.cast_nonneg _)]
  have hscale_frac : ∀ (a : ℤ) (b : ℕ), 0 < b →
      ξ - (((k : ℤ) * a : ℤ) : ℝ) / ((k * b : ℕ) : ℝ) = ξ - (a : ℝ) / b := by
    intro a b hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    push_cast
    rw [mul_div_mul_left _ _ hkpos.ne']
  have hcop : ∀ a : ℤ, ∀ b : ℕ, 0 < b → ¬ ℓ ∣ b → |(a : ℝ) - (b : ℝ) * ξ| ≤ C * b →
      c * (b : ℝ) ^ (-(2 + ε)) ≤ |ξ - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
    intro a b hb hbl hw
    have hkb : ¬ ℓ ∣ k * b := fun h => ((Nat.Prime.dvd_mul hℓ.out).mp h).elim hk hbl
    have hwin : |((((k : ℤ) * a : ℤ)) : ℝ) - (((k * b : ℕ)) : ℝ) * ξ| ≤ C * ((k * b : ℕ) : ℝ) := by
      have : ((((k : ℤ) * a : ℤ)) : ℝ) - (((k * b : ℕ)) : ℝ) * ξ =
          (k : ℝ) * ((a : ℝ) - (b : ℝ) * ξ) := by push_cast; ring
      rw [this, abs_mul, abs_of_pos hkpos]
      push_cast
      nlinarith
    have hm := hQ ((k : ℤ) * a) (k * b) (le_trans (by omega) (Nat.le_mul_of_pos_right k hb))
      hkb hwin
    rw [hscale_rpow, hscale_frac a b hb] at hm
    have hnorm : ‖((((k : ℤ) * a : ℤ)) : ℚ_[ℓ]) - (((k * b : ℕ)) : ℚ_[ℓ]) * Ξ‖ =
        ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
      have : ((((k : ℤ) * a : ℤ)) : ℚ_[ℓ]) - (((k * b : ℕ)) : ℚ_[ℓ]) * Ξ =
          (k : ℚ_[ℓ]) * ((a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ) := by push_cast; ring
      rw [this, norm_mul_cancel_unit hk]
    rw [hnorm] at hm
    exact hm.le
  refine ⟨c, hc0, ?_⟩
  intro a b hb hw
  obtain ⟨e, b', rfl, hb'0, hb'ℓ⟩ := exists_split ℓ hb
  have hLe : (1 : ℝ) ≤ (ℓ : ℝ) ^ e := one_le_pow₀ (by exact_mod_cast hℓ.out.one_lt.le)
  have hLpos : (0 : ℝ) < (ℓ : ℝ) ^ e := by linarith
  have hb'r : (0 : ℝ) < b' := by exact_mod_cast hb'0
  by_cases ha : ((ℓ : ℤ) ^ e) ∣ a
  · obtain ⟨a', rfl⟩ := ha
    have hw' : |(a' : ℝ) - (b' : ℝ) * ξ| ≤ C * b' := by
      have : ((((ℓ : ℤ) ^ e * a' : ℤ)) : ℝ) - (((ℓ ^ e * b' : ℕ)) : ℝ) * ξ =
          (ℓ : ℝ) ^ e * ((a' : ℝ) - (b' : ℝ) * ξ) := by push_cast; ring
      rw [this, abs_mul, abs_of_pos hLpos] at hw
      push_cast at hw
      have : (ℓ : ℝ) ^ e * |(a' : ℝ) - (b' : ℝ) * ξ| ≤ (ℓ : ℝ) ^ e * (C * b') := by linarith
      exact le_of_mul_le_mul_left this hLpos
    have h1 := hcop a' b' hb'0 hb'ℓ hw'
    have hfrac : ξ - ((((ℓ : ℤ) ^ e * a' : ℤ)) : ℝ) / (((ℓ ^ e * b' : ℕ)) : ℝ) =
        ξ - (a' : ℝ) / b' := by
      push_cast
      rw [mul_div_mul_left _ _ hLpos.ne']
    have hnorm : ‖((((ℓ : ℤ) ^ e * a' : ℤ)) : ℚ_[ℓ]) - (((ℓ ^ e * b' : ℕ)) : ℚ_[ℓ]) * Ξ‖ =
        ((ℓ : ℝ) ^ e)⁻¹ * ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * Ξ‖ := by
      have : ((((ℓ : ℤ) ^ e * a' : ℤ)) : ℚ_[ℓ]) - (((ℓ ^ e * b' : ℕ)) : ℚ_[ℓ]) * Ξ =
          (ℓ : ℚ_[ℓ]) ^ e * ((a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * Ξ) := by push_cast; ring
      rw [this, norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    rw [hfrac, hnorm]
    have hbsplit : (((ℓ ^ e * b' : ℕ)) : ℝ) = (ℓ : ℝ) ^ e * b' := by push_cast; ring
    rw [hbsplit]
    have h2 := pow_split_le hLe hb'r (show (1 : ℝ) ≤ 2 + ε by linarith)
    calc c * ((ℓ : ℝ) ^ e * b') ^ (-(2 + ε)) ≤ c * (((ℓ : ℝ) ^ e)⁻¹ * (b' : ℝ) ^ (-(2 + ε))) :=
          mul_le_mul_of_nonneg_left h2 hc0.le
      _ = ((ℓ : ℝ) ^ e)⁻¹ * (c * (b' : ℝ) ^ (-(2 + ε))) := by ring
      _ ≤ ((ℓ : ℝ) ^ e)⁻¹ * (|ξ - (a' : ℝ) / b'| * ‖(a' : ℚ_[ℓ]) - (b' : ℚ_[ℓ]) * Ξ‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · have h1 := norm_gt_of_not_dvd (logData_norm_le_one hlog) (b := ℓ ^ e * b')
      (Nat.dvd_mul_right _ _) ha
    -- Theorem R for `log R` at the prime `ℓ`, applied to `(k a, k b)`
    set b := ℓ ^ e * b' with hb_def
    have hbpos : 0 < b := by positivity
    have hkbQR : QR ≤ k * b := le_trans (by omega) (Nat.le_mul_of_pos_right k hbpos)
    have hRb := hQR (k * b) hkbQR ((k : ℤ) * a)
    rw [Finset.prod_singleton, hscale_frac a b hbpos, hscale_rpow] at hRb
    have hfac : e ≤ (k * b).factorization ℓ := by
      rw [← Nat.Prime.pow_dvd_iff_le_factorization hℓ.out (by positivity)]
      exact Dvd.dvd.mul_left (Nat.dvd_mul_right _ _) _
    have hLfac : (ℓ : ℝ) ^ e ≤ ((ℓ ^ (k * b).factorization ℓ : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_right₀ (by exact_mod_cast hℓ.out.one_lt.le) hfac
    have hcb : 0 ≤ c * (b : ℝ) ^ (-(2 + ε)) :=
      mul_nonneg hc0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 : (ℓ : ℝ) ^ e * (c * (b : ℝ) ^ (-(2 + ε))) ≤ |ξ - (a : ℝ) / b| := by
      have := mul_le_mul_of_nonneg_right hLfac hcb
      linarith
    have h1' : ((ℓ : ℝ) ^ e)⁻¹ ≤ ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ := by
      rw [zpow_neg, zpow_natCast] at h1
      exact h1.le
    calc c * (b : ℝ) ^ (-(2 + ε)) =
        ((ℓ : ℝ) ^ e * (c * (b : ℝ) ^ (-(2 + ε)))) * ((ℓ : ℝ) ^ e)⁻¹ := by
          field_simp
      _ ≤ |ξ - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * Ξ‖ :=
          mul_le_mul h2 h1' (by positivity) (abs_nonneg _)

end Global

/-! ### Normalisation `r ↦ R = r^N` -/

section Normalise

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem logIndex_pos : 0 < logIndex ℓ := by
  unfold logIndex
  split_ifs with h
  · norm_num
  · have := hℓ.out.two_le
    omega

theorem normalise (basics : PadicBasicsStatement) {r : ℚ} (hr : 0 < r) (hne : r ≠ 1)
    (hnum : ¬ (ℓ : ℤ) ∣ r.num) (hden : ¬ ℓ ∣ r.den) :
    0 < r ^ logIndex ℓ ∧ r ^ logIndex ℓ ≠ 1 ∧ ¬ (ℓ : ℤ) ∣ (r ^ logIndex ℓ).num ∧
      ¬ ℓ ∣ (r ^ logIndex ℓ).den ∧
      LogData ℓ (r ^ logIndex ℓ) (padicLogOne ℓ ((r ^ logIndex ℓ : ℚ) : ℚ_[ℓ])) (logDepth ℓ) := by
  have hN := logIndex_pos (ℓ := ℓ)
  refine ⟨pow_pos hr _, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hne ((pow_eq_one_iff_of_nonneg hr.le hN.ne').mp h)
  · rw [Rat.num_pow]
    intro h
    exact hnum ((Nat.prime_iff_prime_int.mp hℓ.out).dvd_of_dvd_pow h)
  · rw [Rat.den_pow]
    intro h
    exact hden (hℓ.out.dvd_of_dvd_pow h)
  · have hdepth : 1 < ((ℓ : ℝ) - 1) * (logDepth ℓ : ℕ) := by
      unfold logDepth
      split_ifs with h
      · subst h; norm_num
      · have h3 : (3 : ℝ) ≤ ℓ := by
          have : 3 ≤ ℓ := by have := hℓ.out.two_le; omega
          exact_mod_cast this
        push_cast
        linarith
    have h3 := basics.2.2 ℓ r hnum hden
    have hcast : ((r ^ logIndex ℓ : ℚ) : ℚ_[ℓ]) = (r : ℚ_[ℓ]) ^ logIndex ℓ := by push_cast; rfl
    rw [← hcast] at h3
    obtain ⟨hiso, hexp⟩ := basics.2.1 ℓ ((r ^ logIndex ℓ : ℚ) : ℚ_[ℓ]) (logDepth ℓ) hdepth h3
    exact ⟨hdepth, hiso ▸ h3, hexp⟩

theorem padicLog_eq (r : ℚ) :
    padicLogOne ℓ ((r ^ logIndex ℓ : ℚ) : ℚ_[ℓ]) = (logIndex ℓ : ℚ_[ℓ]) * logL ℓ r := by
  have hN : (logIndex ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (logIndex_pos (ℓ := ℓ)).ne'
  unfold logL
  rw [Rat.cast_pow]
  field_simp

/-- Transfer of the `ℓ`-adic factor: `|N a − bΞ|_ℓ ≤ |a − b log_ℓ r|_ℓ`. -/
theorem transfer_norm_le (r : ℚ) (a : ℤ) (b : ℕ) :
    ‖((((logIndex ℓ : ℤ) * a : ℤ)) : ℚ_[ℓ]) - (b : ℚ_[ℓ]) *
        padicLogOne ℓ ((r ^ logIndex ℓ : ℚ) : ℚ_[ℓ])‖ ≤
      ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ := by
  rw [padicLog_eq]
  have : ((((logIndex ℓ : ℤ) * a : ℤ)) : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * ((logIndex ℓ : ℚ_[ℓ]) * logL ℓ r) =
      (logIndex ℓ : ℚ_[ℓ]) * ((a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r) := by push_cast; ring
  rw [this, norm_mul]
  calc ‖(logIndex ℓ : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ ≤
      1 * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ :=
        mul_le_mul_of_nonneg_right (norm_natCast_le_one' _) (norm_nonneg _)
    _ = _ := one_mul _

omit hℓ in
theorem log_pow_eq (r : ℚ) :
    Real.log (((r ^ logIndex ℓ : ℚ)) : ℝ) = (logIndex ℓ : ℝ) * Real.log (r : ℝ) := by
  push_cast
  rw [Real.log_pow]

end Normalise

/-! ### The frozen statements -/

theorem statementMprime_of (basics : PadicBasicsStatement) (mprime : MprimeCoreStatement) :
    StatementMprime := by
  intro ℓ _ r hr hne hnum hden ε hε
  obtain ⟨hR, hRne, hRnum, hRden, hlog⟩ := normalise basics hr hne hnum hden
  set N : ℕ := logIndex ℓ with hN_def
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast logIndex_pos (ℓ := ℓ)
  obtain ⟨c, hc0, -, hc⟩ := global_mprime mprime hR hRne hRnum hRden hlog (ε := ε / 2)
    (by linarith)
  set c₀ : ℝ := c * (N : ℝ) ^ (-(2 + ε / 2)) with hc₀_def
  have hc₀ : 0 < c₀ := mul_pos hc0 (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨X, hX⟩ := exists_rpow_ge (1 / c₀ + 1) (ε / 2) (by linarith)
  -- the case `b > 0`
  have key : ∀ a : ℤ, ∀ b : ℕ, 0 < b → (X : ℝ) ≤ max |(a : ℝ)| (b : ℝ) →
      (max |(a : ℝ)| (b : ℝ)) ^ (-(2 + ε)) < ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ := by
    intro a b hb hXH
    set H := max |(a : ℝ)| (b : ℝ) with hH_def
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    have hHpos : 0 < H := lt_of_lt_of_le hbr (le_max_right _ _)
    have h1 := hc ((N : ℤ) * a) b hb
    have h2 := transfer_norm_le (ℓ := ℓ) r a b
    set H' := max |((((N : ℤ) * a : ℤ)) : ℝ)| (b : ℝ) with hH'_def
    have hH'pos : 0 < H' := lt_of_lt_of_le hbr (le_max_right _ _)
    have hH'le : H' ≤ (N : ℝ) * H := by
      apply max_le
      · push_cast
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < N)]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      · calc (b : ℝ) ≤ H := le_max_right _ _
          _ ≤ (N : ℝ) * H := le_mul_of_one_le_left hHpos.le hN1
    have h3 : ((N : ℝ) * H) ^ (-(2 + ε / 2)) ≤ H' ^ (-(2 + ε / 2)) :=
      Real.rpow_le_rpow_of_nonpos hH'pos hH'le (by linarith)
    rw [Real.mul_rpow (by linarith) hHpos.le] at h3
    have h4 : c₀ * H ^ (-(2 + ε / 2)) ≤ ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ := by
      have := mul_le_mul_of_nonneg_left h3 hc0.le
      calc c₀ * H ^ (-(2 + ε / 2)) = c * ((N : ℝ) ^ (-(2 + ε / 2)) * H ^ (-(2 + ε / 2))) := by
            rw [hc₀_def]; ring
        _ ≤ c * H' ^ (-(2 + ε / 2)) := this
        _ ≤ _ := h1.trans h2
    have h5 : H ^ (-((2 + ε / 2) + ε / 2)) < c₀ * H ^ (-(2 + ε / 2)) := by
      apply rpow_lt_of_big hHpos hc₀
      have := hX H hXH
      linarith
    have h6 : -(2 + ε) = -((2 + ε / 2) + ε / 2) := by ring
    rw [h6]
    linarith
  refine ⟨X + 1, ?_⟩
  intro a b hb0 hH
  have hHr : (X : ℝ) ≤ ((max |a| |b| : ℤ) : ℝ) := by
    have : ((X : ℤ)) ≤ max |a| |b| := by omega
    exact_mod_cast this
  rcases lt_or_gt_of_ne hb0 with hneg | hpos
  · -- negate both
    have hk := key (-a) b.natAbs (Int.natAbs_pos.mpr hb0) (by
      have : ((max |a| |b| : ℤ) : ℝ) = max |((-a : ℤ) : ℝ)| ((b.natAbs : ℕ) : ℝ) := by
        push_cast
        rw [abs_neg, Nat.cast_natAbs, Int.cast_abs]
      rw [← this]; exact hHr)
    have hbn : ((b.natAbs : ℕ) : ℚ_[ℓ]) = -(b : ℚ_[ℓ]) := by
      rw [Nat.cast_natAbs, abs_of_neg hneg]
      push_cast; ring
    have hHeq : ((max |a| |b| : ℤ) : ℝ) = max |((-a : ℤ) : ℝ)| ((b.natAbs : ℕ) : ℝ) := by
      push_cast
      rw [abs_neg, Nat.cast_natAbs, Int.cast_abs]
    rw [hHeq]
    have hn : ‖((-a : ℤ) : ℚ_[ℓ]) - ((b.natAbs : ℕ) : ℚ_[ℓ]) * logL ℓ r‖ =
        ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ := by
      rw [hbn]
      have : ((-a : ℤ) : ℚ_[ℓ]) - -(b : ℚ_[ℓ]) * logL ℓ r =
          -((a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r) := by push_cast; ring
      rw [this, norm_neg]
    rw [← hn]
    exact hk
  · have hbn : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hpos.le
    have hk := key a b.natAbs (Int.natAbs_pos.mpr hb0) (by
      have : ((max |a| |b| : ℤ) : ℝ) = max |(a : ℝ)| ((b.natAbs : ℕ) : ℝ) := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← this]; exact hHr)
    have hHeq : ((max |a| |b| : ℤ) : ℝ) = max |(a : ℝ)| ((b.natAbs : ℕ) : ℝ) := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hbq : ((b.natAbs : ℕ) : ℚ_[ℓ]) = (b : ℚ_[ℓ]) := by
      rw [show ((b.natAbs : ℕ) : ℚ_[ℓ]) = (((b.natAbs : ℕ) : ℤ) : ℚ_[ℓ]) from
        (Int.cast_natCast _).symm, hbn]
    rw [hHeq]
    rw [hbq] at hk
    exact hk

theorem statementM_of (basics : PadicBasicsStatement) (mixed : MixedCoreStatement) :
    StatementM := by
  intro ℓ _ r hr hne hnum hden C hC ε hε
  obtain ⟨hR, hRne, hRnum, hRden, hlog⟩ := normalise basics hr hne hnum hden
  set N : ℕ := logIndex ℓ with hN_def
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast logIndex_pos (ℓ := ℓ)
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨c, hc0, hc⟩ := global_mixed mixed hR hRne hRnum hRden hlog (C := (N : ℝ) * C)
    (ε := ε / 2) (by positivity) (by linarith)
  set c₀ : ℝ := c / N with hc₀_def
  have hc₀ : 0 < c₀ := div_pos hc0 hNpos
  obtain ⟨X, hX⟩ := exists_rpow_ge (1 / c₀ + 1) (ε / 2) (by linarith)
  refine ⟨X + 1, ?_⟩
  intro a b hb hw
  have hbpos : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hXb : (X : ℝ) ≤ b := by exact_mod_cast (by omega : X ≤ b)
  have hlogR := log_pow_eq (ℓ := ℓ) r
  have hw' : |((((N : ℤ) * a : ℤ)) : ℝ) - (b : ℝ) * Real.log (((r ^ N : ℚ)) : ℝ)| ≤
      ((N : ℝ) * C) * b := by
    rw [hlogR]
    have : ((((N : ℤ) * a : ℤ)) : ℝ) - (b : ℝ) * ((N : ℝ) * Real.log (r : ℝ)) =
        (N : ℝ) * ((a : ℝ) - (b : ℝ) * Real.log (r : ℝ)) := by push_cast; ring
    rw [this, abs_mul, abs_of_pos hNpos]
    nlinarith
  have h1 := hc ((N : ℤ) * a) b hbpos hw'
  have h2 := transfer_norm_le (ℓ := ℓ) r a b
  have hfrac : |Real.log (((r ^ N : ℚ)) : ℝ) - ((((N : ℤ) * a : ℤ)) : ℝ) / b| =
      (N : ℝ) * |Real.log (r : ℝ) - (a : ℝ) / b| := by
    rw [hlogR]
    have : (N : ℝ) * Real.log (r : ℝ) - ((((N : ℤ) * a : ℤ)) : ℝ) / b =
        (N : ℝ) * (Real.log (r : ℝ) - (a : ℝ) / b) := by push_cast; ring
    rw [this, abs_mul, abs_of_pos hNpos]
  rw [hfrac] at h1
  have h3 : c₀ * (b : ℝ) ^ (-(2 + ε / 2)) ≤
      |Real.log (r : ℝ) - (a : ℝ) / b| * ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖ := by
    have h4 : (N : ℝ) * |Real.log (r : ℝ) - (a : ℝ) / b| *
        ‖((((N : ℤ) * a : ℤ)) : ℚ_[ℓ]) - (b : ℚ_[ℓ]) *
          padicLogOne ℓ ((r ^ N : ℚ) : ℚ_[ℓ])‖ ≤
        (N : ℝ) * (|Real.log (r : ℝ) - (a : ℝ) / b| *
          ‖(a : ℚ_[ℓ]) - (b : ℚ_[ℓ]) * logL ℓ r‖) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hNpos.le
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h5 := h1.trans h4
    rw [hc₀_def, div_mul_eq_mul_div, div_le_iff₀ hNpos]
    linarith
  have h6 : (b : ℝ) ^ (-((2 + ε / 2) + ε / 2)) < c₀ * (b : ℝ) ^ (-(2 + ε / 2)) := by
    apply rpow_lt_of_big hbr hc₀
    have := hX b hXb
    linarith
  have h7 : -(2 + ε) = -((2 + ε / 2) + ε / 2) := by ring
  rw [h7]
  linarith

theorem statementM3_of (hMprime : StatementMprime) (hM : StatementM) : StatementM3 := by
  intro ℓ _ r hr hne hnum hden ε hε
  set ξ : ℝ := Real.log (r : ℝ) with hξ
  obtain ⟨H₁, hH₁⟩ := hMprime ℓ r hr hne hnum hden ε hε
  obtain ⟨Q, hQ⟩ := hM ℓ r hr hne hnum hden 1 one_pos ε hε
  refine ⟨H₁ + ⌈(1 + |ξ|) * Q⌉₊, ?_⟩
  intro a b hb hH
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  set H : ℝ := ((max |a| (b : ℤ) : ℤ) : ℝ) with hH_def
  have hHeq : H = max |(a : ℝ)| (b : ℝ) := intMax_cast a b
  have hbH : (b : ℝ) ≤ H := by rw [hHeq]; exact le_max_right _ _
  by_cases hsmall : |ξ - (a : ℝ) / b| ≤ 1
  · -- Theorem M with window `1`
    have hwin : |(a : ℝ) - (b : ℝ) * ξ| ≤ 1 * b := by
      have : (a : ℝ) - (b : ℝ) * ξ = -((b : ℝ) * (ξ - (a : ℝ) / b)) := by
        field_simp
        ring
      rw [this, abs_neg, abs_mul, abs_of_pos hbr]
      nlinarith
    have hHle : H ≤ (1 + |ξ|) * b := by
      rw [hHeq]
      apply max_le
      · have h1 : |(a : ℝ)| ≤ |(a : ℝ) - (b : ℝ) * ξ| + |(b : ℝ) * ξ| := by
          have := abs_add_le ((a : ℝ) - (b : ℝ) * ξ) ((b : ℝ) * ξ)
          simpa using this
        rw [abs_mul, abs_of_pos hbr] at h1
        nlinarith
      · nlinarith [abs_nonneg ξ]
    have hQb : Q ≤ b := by
      have h1 : ((H₁ + ⌈(1 + |ξ|) * Q⌉₊ : ℕ) : ℝ) ≤ H := by
        rw [hH_def]
        exact_mod_cast hH
      have h2 : (1 + |ξ|) * Q ≤ ((H₁ + ⌈(1 + |ξ|) * Q⌉₊ : ℕ) : ℝ) := by
        push_cast
        have := Nat.le_ceil ((1 + |ξ|) * Q)
        have : (0 : ℝ) ≤ H₁ := Nat.cast_nonneg _
        linarith
      have h3 : (1 + |ξ|) * (Q : ℝ) ≤ (1 + |ξ|) * b := by linarith
      have h4 : (Q : ℝ) ≤ b := le_of_mul_le_mul_left h3 (by positivity)
      exact_mod_cast h4
    have hm := hQ a b hQb hwin
    rw [min_eq_right hsmall]
    have h5 : H ^ (-(2 + ε)) ≤ (b : ℝ) ^ (-(2 + ε)) :=
      Real.rpow_le_rpow_of_nonpos hbr hbH (by linarith)
    linarith
  · -- Theorem M′
    push Not at hsmall
    rw [min_eq_left hsmall.le, one_mul]
    have e : |((b : ℕ) : ℤ)| = ((b : ℕ) : ℤ) := abs_of_nonneg (by positivity)
    have hH' : (H₁ : ℤ) ≤ max |a| |((b : ℕ) : ℤ)| := by rw [e]; omega
    have := hH₁ a b (by exact_mod_cast hb.ne') hH'
    rw [e] at this
    simp only [Int.cast_natCast] at this
    exact this

theorem statementIrrational_of (basics : PadicBasicsStatement) (mprime : MprimeCoreStatement) :
    StatementIrrational := by
  intro ℓ _ r hr hne hnum hden x hx
  obtain ⟨hR, hRne, hRnum, hRden, hlog⟩ := normalise basics hr hne hnum hden
  obtain ⟨c, hc0, -, hc⟩ := global_mprime mprime hR hRne hRnum hRden hlog (ε := 1) one_pos
  set y : ℚ := (logIndex ℓ : ℚ) * x with hy
  have hΞ : padicLogOne ℓ (((r ^ logIndex ℓ : ℚ)) : ℚ_[ℓ]) = (y : ℚ_[ℓ]) := by
    rw [padicLog_eq, hx, hy]
    push_cast
    ring
  have h := hc y.num y.den y.pos
  rw [hΞ] at h
  have hzero : (y.num : ℚ_[ℓ]) - (y.den : ℚ_[ℓ]) * (y : ℚ_[ℓ]) = 0 := by
    have : ((y.num : ℚ) - (y.den : ℚ) * y : ℚ) = 0 := by
      rw [Rat.den_mul_eq_num]; ring
    have h2 : (((y.num : ℚ) - (y.den : ℚ) * y : ℚ) : ℚ_[ℓ]) = 0 := by rw [this, Rat.cast_zero]
    push_cast at h2
    exact h2
  rw [hzero, norm_zero] at h
  have hpos : 0 < c * (max |(y.num : ℝ)| (y.den : ℝ)) ^ (-(2 + (1 : ℝ))) := by
    apply mul_pos hc0
    apply Real.rpow_pos_of_pos
    exact lt_of_lt_of_le (by exact_mod_cast y.pos) (le_max_right _ _)
  linarith

end

end RidoutPadic.Assembly
