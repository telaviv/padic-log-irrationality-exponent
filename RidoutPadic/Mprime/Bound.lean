import RidoutPadic.Mprime.Cleared

/-!
# The place `∞`: Lemma 4.4 of the paper (Hadamard on the cleared integer matrix)

* coefficientwise domination of polynomials (`Dom`), stable under `+`, `*`, powers and products; then
  `|[t^s] f| ≤ g(1)` (the ℓ¹ bound of paper, Lemma 5.1, step 1);
* the cleared entry bound `|M̃(ρ, σ)| ≤ D_H · exp(H·E₁ + H − w·β_ρ)`;
* the Leibniz bound `|det A| ≤ M! ∏_ρ B_ρ` (in place of Hadamard's `M^{M/2}`; `log M!/(MH) → 0` as well).
-/

open OAI.PiExponent

namespace RidoutPadic.Mprime

noncomputable section

open scoped BigOperators
open Polynomial

/-! ## Leibniz bound -/

theorem abs_det_le_factorial_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : ι → ℝ) (hB : ∀ i j, |A i j| ≤ B i) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℝ) * ∏ i, B i := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, B i := by
        apply Finset.sum_le_sum
        intro σ _
        have habs : |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = |∏ i, A (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [habs, Finset.abs_prod]
        calc ∏ i, |A (σ i) i| ≤ ∏ i, B (σ i) :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hB _ _)
          _ = ∏ i, B i := Equiv.prod_comp σ B
    _ = ((Fintype.card ι).factorial : ℝ) * ∏ i, B i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-! ## Coefficientwise domination -/

/-- `g` dominates `f` coefficientwise in absolute value. -/
def Dom (f g : Polynomial ℚ) : Prop := ∀ n, |f.coeff n| ≤ g.coeff n

theorem Dom.nonneg {f g : Polynomial ℚ} (h : Dom f g) (n : ℕ) : 0 ≤ g.coeff n :=
  (abs_nonneg _).trans (h n)

theorem Dom.mul {f g f' g' : Polynomial ℚ} (h : Dom f g) (h' : Dom f' g') :
    Dom (f * f') (g * g') := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) (h.nonneg _)

theorem Dom.add {f g f' g' : Polynomial ℚ} (h : Dom f g) (h' : Dom f' g') :
    Dom (f + f') (g + g') := by
  intro n
  simp only [coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h n) (h' n))

theorem Dom.C (a : ℚ) : Dom (Polynomial.C a) (Polynomial.C |a|) := by
  intro n
  simp only [coeff_C]
  split_ifs <;> simp

theorem Dom.self {f : Polynomial ℚ} (hf : ∀ n, 0 ≤ f.coeff n) : Dom f f :=
  fun n => (abs_of_nonneg (hf n)).le

theorem Dom.one : Dom 1 1 := by
  simpa using Dom.C 1

theorem Dom.pow {f g : Polynomial ℚ} (h : Dom f g) (k : ℕ) : Dom (f ^ k) (g ^ k) := by
  induction k with
  | zero => simpa using Dom.one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem Dom.prod {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℚ)
    (h : ∀ i ∈ s, Dom (f i) (g i)) : Dom (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dom.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem coeff_le_eval_one {g : Polynomial ℚ} (hg : ∀ n, 0 ≤ g.coeff n) (n : ℕ) :
    g.coeff n ≤ g.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hn : n < g.natDegree + 1
  · exact Finset.single_le_sum (fun i _ => hg i) (Finset.mem_range.mpr hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_nonneg fun i _ => hg i

theorem Dom.abs_coeff_le {f g : Polynomial ℚ} (h : Dom f g) (n : ℕ) : |f.coeff n| ≤ g.eval 1 :=
  (h n).trans (coeff_le_eval_one h.nonneg n)

/-- The dominating polynomial of `truncLog T`. -/
def geomSum (T : ℕ) : Polynomial ℚ := ∑ n ∈ Finset.range T, X ^ n

theorem geomSum_coeff (T k : ℕ) : (geomSum T).coeff k = if k < T then 1 else 0 := by
  simp only [geomSum, finsetSum_coeff, coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem geomSum_eval (T : ℕ) : (geomSum T).eval 1 = T := by
  simp [geomSum, eval_finsetSum]

theorem dom_truncLog (T : ℕ) : Dom (truncLog T) (geomSum T) := by
  intro k
  rw [geomSum_coeff, truncLog, PowerSeries.coeff_trunc, PowerSeries.coeff_log]
  split_ifs with h1 h2
  · simp
  · simp only [eq_ratCast, Rat.cast_id]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    have hk : (1 : ℚ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h2
    exact div_le_one_of_le₀ hk (by positivity)
  · simp

theorem dom_one_add_X : Dom (1 + X) (1 + X) := by
  apply Dom.self
  intro n
  rw [coeff_add, coeff_one, coeff_X]
  split_ifs <;> norm_num

/-- The dominating polynomial of `clearedPoly`. -/
def clearedDom {m : ℕ} (K : ℕ) (R : ℚ) (p : Fin m → ℤ) (q T : Fin m → ℕ) (j h : ℕ)
    (d : Fin m → ℕ) : Polynomial ℚ :=
  Polynomial.C |(R.num : ℚ) ^ (j * h) * (R.den : ℚ) ^ ((K - 1 - j) * h)| *
    (1 + X) ^ h *
    ∏ i, (Polynomial.C |(j : ℚ) * (p i : ℚ)| + Polynomial.C (q i : ℚ) * geomSum (T i)) ^ d i

theorem dom_clearedPoly {m : ℕ} (K : ℕ) (R : ℚ) (p : Fin m → ℤ) (q T : Fin m → ℕ) (j h : ℕ)
    (d : Fin m → ℕ) : Dom (clearedPoly K R p q T j h d) (clearedDom K R p q T j h d) := by
  unfold clearedPoly clearedDom
  refine ((Dom.C _).mul (dom_one_add_X.pow h)).mul ?_
  apply Dom.prod
  intro i _
  apply Dom.pow
  refine (Dom.C _).add ?_
  have hq : Dom (Polynomial.C (q i : ℚ)) (Polynomial.C (q i : ℚ)) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (q i) : (0 : ℚ) ≤ q i)] using Dom.C (q i : ℚ)
  exact hq.mul (dom_truncLog (T i))

theorem clearedDom_eval {m : ℕ} (K : ℕ) (R : ℚ) (p : Fin m → ℤ) (q T : Fin m → ℕ) (j h : ℕ)
    (d : Fin m → ℕ) :
    (clearedDom K R p q T j h d).eval 1 =
      |(R.num : ℚ)| ^ (j * h) * (R.den : ℚ) ^ ((K - 1 - j) * h) * 2 ^ h *
        ∏ i, ((j : ℚ) * |(p i : ℚ)| + (q i : ℚ) * (T i : ℚ)) ^ d i := by
  unfold clearedDom
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_prod, geomSum_eval]
  rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg R.den : (0 : ℚ) ≤ R.den)]
  congr 1
  · norm_num
  · apply Finset.prod_congr rfl
    intro i _
    rw [abs_mul, Nat.abs_cast]

/-- Rational entry bound (paper, Lemma 5.1, step 1). -/
theorem abs_clearedMinor_le {m : ℕ} (K : ℕ) (w0 v0 θ H : ℝ) (w : Fin m → ℝ) (T : Fin m → ℕ)
    (R : ℚ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (selection : InterpolationMatrix.Row K v0 θ w H → InterpolationMatrix.Column w0 w H)
    (hq : ∀ i, 0 < q i)
    (ρ σ : InterpolationMatrix.Row K v0 θ w H)
    (hle : ∀ i : Fin m, ρ.2.1 i.succ ≤ (selection σ).1 i.succ) :
    |clearedMinor K w0 v0 θ H w T R p q selection ρ σ| ≤
      (clearingDenominator w T H : ℚ) *
        (∏ i : Fin m, (((selection σ).1 i.succ).choose (ρ.2.1 i.succ) : ℚ)) *
        (|(R.num : ℚ)| ^ (ρ.1.val * (selection σ).1 0) *
          (R.den : ℚ) ^ ((K - 1 - ρ.1.val) * (selection σ).1 0) * 2 ^ ((selection σ).1 0) *
          ∏ i : Fin m, ((ρ.1.val : ℚ) * |(p i : ℚ)| + (q i : ℚ) * (T i : ℚ)) ^
            ((selection σ).1 i.succ - ρ.2.1 i.succ)) := by
  rw [clearedMinor_eq K w0 v0 θ H w T R p q selection hq ρ σ hle, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _), ← clearedDom_eval]
  gcongr
  exact (dom_clearedPoly _ _ _ _ _ _ _ _).abs_coeff_le _

end

end RidoutPadic.Mprime
