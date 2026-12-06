-- Adapted from r52367950-max/rational-log-irrationality (Apache-2.0), files
-- OAI/NumberTheory/PiExponent/Approximation/InterpolationMatrix.lean (the expansion `hexp` in
-- `exists_full_row_minor_of_surjective`); modified.
import RidoutPadic.Analytic.Basic
import OAI.NumberTheory.PiExponent.Analysis.CollisionCombinatorics
import OAI.NumberTheory.PiExponent.Analysis.CollisionOccupancy

/-!
# Steps 3–4 of Proposition 2.1: collisions and the ultrametric dichotomy

* `det_mul_expansion`: `det(Λ C) = Σ_{p : n → I} det(Cᵀ|_p) ∏ᵢ Λ(i, p i)` (multilinear expansion);
* `norm_det_mul_le`: in `ℚ_ℓ`, only injective `p` survive (two equal rows of `C` give `det = 0`: the collision of
  paper, Proposition 4.1, step 3.3), and the ultrametric inequality bounds `‖det(Λ C)‖` by the max over injective `p` — no counting
  factor (Step 4);
* `collision_dichotomy`: the real inequality of Step 4 (Case 1 via Cauchy–Schwarz on `Σ_a binom(n_a, 2)`, Case 2 via
  the weight of high rows), using the base library's `OAI.PiExponent.Collision` combinatorics.
-/

namespace RidoutPadic.Analytic

open OAI.PiExponent

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem det_mul_expansion {n I K : Type*} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [CommRing K] (Λ : Matrix n I K) (C : Matrix I n K) :
    (Λ * C).det = ∑ p : n → I, (C.transpose.submatrix id p).det * ∏ i, Λ i (p i) := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul]
  set A := C.transpose
  set B := Λ.transpose
  calc
    (A * B).det = ∑ p : n → I, ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) (p i) * B (p i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
        Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = ∑ p : n → I, (A.submatrix id p).det * ∏ i, B (p i) i := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq,
        Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_mul]
    _ = _ := rfl

theorem norm_det_mul_le {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    (Λ : Matrix n I ℚ_[ℓ]) (C : Matrix I n ℚ_[ℓ]) (b : I → ℝ) (hb : ∀ x σ, ‖C x σ‖ ≤ b x)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p : n → I, Function.Injective p → ∏ i, (b (p i) * ‖Λ i (p i)‖) ≤ B) :
    ‖(Λ * C).det‖ ≤ B := by
  rw [det_mul_expansion]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0
  intro p _
  by_cases hp : Function.Injective p
  · rw [norm_mul, norm_prod]
    have hdet : ‖(C.transpose.submatrix id p).det‖ ≤ ∏ i, b (p i) :=
      norm_det_le_prod _ (fun j => b (p j)) (fun π j => hb (p j) π)
    calc ‖(C.transpose.submatrix id p).det‖ * ∏ i, ‖Λ i (p i)‖ ≤
          (∏ i, b (p i)) * ∏ i, ‖Λ i (p i)‖ :=
          mul_le_mul_of_nonneg_right hdet (Finset.prod_nonneg (fun i _ => norm_nonneg _))
      _ = ∏ i, (b (p i) * ‖Λ i (p i)‖) := (Finset.prod_mul_distrib).symm
      _ ≤ B := hB p hp
  · rw [Function.Injective] at hp
    push Not at hp
    obtain ⟨i, j, hij, hne⟩ := hp
    have : (C.transpose.submatrix id p).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
    rw [this, zero_mul, norm_zero]
    exact hB0

/-- paper, Proposition 4.1, step 4, the real inequality behind (2.2). -/
theorem collision_dichotomy {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (deg : ι → ℕ) (hinj : Function.Injective (fun i => (grp i, deg i)))
    (wa : G → ℝ) (wb cost : ι → ℝ) {c t H A η E : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hH : 0 < H) (hA : 0 < A) (hη : 0 < η)
    (hwa : ∀ g, 0 ≤ wa g) (hab : ∀ i, wb i ≤ wa (grp i)) (hcost : ∀ i, cost i ≤ H * E)
    (hN : (Finset.univ.filter fun g => wa g ≤ A * H).card ≤ N)
    (hM : 0 < Fintype.card ι) :
    ∑ i, (-(2 * c) * deg i - t * (wa (grp i) - wb i) + cost i) ≤
      (Fintype.card ι : ℝ) * H * (E + max (-c * η ^ 2 * (Fintype.card ι : ℝ) / (H * N) + c / H)
        (-(t * (A * (1 - η) - (∑ i, wb i) / ((Fintype.card ι : ℝ) * H))))) := by
  classical
  set M : ℝ := (Fintype.card ι : ℝ) with hMdef
  have hM' : 0 < M := by rw [hMdef]; exact_mod_cast hM
  have hMH : 0 < M * H := mul_pos hM' hH
  have hcostsum : ∑ i, cost i ≤ M * H * E := by
    calc ∑ i, cost i ≤ ∑ _i : ι, H * E := Finset.sum_le_sum (fun i _ => hcost i)
      _ = M * H * E := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hMdef]; ring
  have hsplit : ∑ i, (-(2 * c) * deg i - t * (wa (grp i) - wb i) + cost i) =
      -(2 * c) * ∑ i, (deg i : ℝ) - t * (∑ i, wa (grp i) - ∑ i, wb i) + ∑ i, cost i := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  rw [hsplit]
  set X : ℕ := (Finset.univ.filter fun i => wa (grp i) ≤ A * H).card with hXdef
  by_cases hcase : η * M ≤ X
  · -- Case 1: at least `ηM` rows have `w·a ≤ AH`
    set S := Finset.univ.filter fun g => wa g ≤ A * H with hSdef
    have hXS : ∑ g ∈ S, (Collision.multiplicity Finset.univ grp g : ℝ) = X := by
      have h := Collision.sum_multiplicity_eq_card_filter Finset.univ S grp
      have hf : (Finset.univ.filter fun i => grp i ∈ S) =
          Finset.univ.filter fun i => wa (grp i) ≤ A * H := by
        ext i; simp [hSdef]
      rw [hf] at h
      exact_mod_cast h
    have hXpos : 0 < X := by
      have hX : (0 : ℝ) < X := lt_of_lt_of_le (mul_pos hη hM') hcase
      exact_mod_cast hX
    have hSpos : 0 < S.card := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hXpos
      refine Finset.card_pos.mpr ⟨grp i, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hSdef, hi]
    have hocc := Collision.nat_occupancy_square_lower_bound S
      (Collision.multiplicity Finset.univ grp) hη.le (M := Fintype.card ι)
      (by rw [hXS]; exact hcase) hSpos
    have hcoll := Collision.sum_sq_multiplicity_sub_card_le_twice_sum_degree_univ grp deg hinj
    have hSN : (S.card : ℝ) ≤ N := by exact_mod_cast hN
    have hSpos' : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hSpos' hSN
    have hdiv : η ^ 2 * M ^ 2 / N ≤ η ^ 2 * M ^ 2 / S.card :=
      div_le_div_of_nonneg_left (by positivity) hSpos' hSN
    have hdeg : η ^ 2 * M ^ 2 / N - M ≤ 2 * ∑ i, (deg i : ℝ) := by
      rw [← hMdef] at hocc hcoll
      linarith
    have hwab : 0 ≤ ∑ i, wa (grp i) - ∑ i, wb i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg (fun i _ => by linarith [hab i])
    have h1 : -(2 * c) * ∑ i, (deg i : ℝ) ≤ -c * (η ^ 2 * M ^ 2 / N - M) := by nlinarith
    have h2 : 0 ≤ t * (∑ i, wa (grp i) - ∑ i, wb i) := mul_nonneg ht hwab
    have heq : -c * (η ^ 2 * M ^ 2 / N - M) + M * H * E =
        M * H * (E + (-c * η ^ 2 * M / (H * N) + c / H)) := by
      field_simp
      ring
    have hmax := le_max_left (-c * η ^ 2 * M / (H * N) + c / H)
      (-(t * (A * (1 - η) - (∑ i, wb i) / (M * H))))
    calc _ ≤ -c * (η ^ 2 * M ^ 2 / N - M) + M * H * E := by linarith
      _ = M * H * (E + (-c * η ^ 2 * M / (H * N) + c / H)) := heq
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hMH.le
  · -- Case 2: more than `(1 − η)M` rows have `w·a > AH`
    push Not at hcase
    have hw := Collision.sum_weight_ge_of_low_count_le Finset.univ (fun i => wa (grp i))
      (cutoff := A * H) (η := η) (mul_pos hA hH).le (fun i _ => hwa _)
      (by rw [Finset.card_univ]; exact hcase.le)
    rw [Finset.card_univ, ← hMdef] at hw
    have hdeg : 0 ≤ ∑ i, (deg i : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    have h1 : -(2 * c) * ∑ i, (deg i : ℝ) ≤ 0 := by nlinarith
    have h2 : t * (A * H * (1 - η) * M - ∑ i, wb i) ≤ t * (∑ i, wa (grp i) - ∑ i, wb i) :=
      mul_le_mul_of_nonneg_left (by linarith) ht
    have heq : -(t * (A * H * (1 - η) * M - ∑ i, wb i)) + M * H * E =
        M * H * (E + -(t * (A * (1 - η) - (∑ i, wb i) / (M * H)))) := by
      field_simp
      ring
    have hmax := le_max_right (-c * η ^ 2 * M / (H * N) + c / H)
      (-(t * (A * (1 - η) - (∑ i, wb i) / (M * H))))
    calc _ ≤ -(t * (A * H * (1 - η) * M - ∑ i, wb i)) + M * H * E := by linarith
      _ = _ := heq
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hMH.le

end RidoutPadic.Analytic
