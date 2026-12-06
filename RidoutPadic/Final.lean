import RidoutPadic.Interface
import RidoutPadic.Basics.Main
import RidoutPadic.Analytic.Main
import RidoutPadic.Mprime.Main
import RidoutPadic.Assembly.Main

/-!
# Final assembly

* W1 `RidoutPadic.Basics`: `padicBasics`, `ratMinor_bridge`, `sharp_of_irrational`.
* W2 `RidoutPadic.Analytic`: `padicAnalytic` (paper, Proposition 4.1).
* W3 `RidoutPadic.Mprime`: `clearedIntegrality`, `mprimeCore_of` (paper, §5, Lemma 4.4).
* W4 `RidoutPadic.Assembly`: `mixedCore_of` (paper, §6), `all_of_cores` (paper, §§5–7).
-/

namespace RidoutPadic

theorem mprimeCore : MprimeCoreStatement :=
  Mprime.mprimeCore_of Analytic.padicAnalytic Basics.ratMinor_bridge Mprime.clearedIntegrality

theorem mixedCore : MixedCoreStatement :=
  Assembly.mixedCore_of Analytic.padicAnalytic Basics.ratMinor_bridge Mprime.clearedIntegrality mprimeCore

/-- Everything except sharpness. -/
theorem main : StatementMprime ∧ StatementM ∧ StatementM3 ∧ StatementIrrational :=
  Assembly.all_of_cores Basics.padicBasics mprimeCore mixedCore

theorem theoremMprime : StatementMprime := main.1

theorem theoremM : StatementM := main.2.1

theorem corollaryM3 : StatementM3 := main.2.2.1

theorem irrational : StatementIrrational := main.2.2.2

theorem sharp : StatementSharp := Basics.sharp_of_irrational irrational

/-- `μ_ℓ(log_ℓ r) = 2`: the upper bound (Theorem M′) and its sharpness. -/
theorem mu_eq_two : StatementMprime ∧ StatementSharp := ⟨theoremMprime, sharp⟩

end RidoutPadic
