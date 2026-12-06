import RidoutPadic.Assembly.Cores

/-!
# W4 Assembly: targets

* `mixedCore_of` (paper, §6, `D = ∅`, `P = {ℓ}`): `RidoutPadic/Assembly/Mixed.lean` (window wrinkle via
  `MprimeCoreStatement`, profile levels, `ν + t = s`), `Machine.lean` (parameters, archimedean and `ℓ`-adic analytic
  bounds, three-case contradiction), `Arith.lean` (arithmetic lower bound with the `ℓ`-adic correction).
* `all_of_cores` (paper, §§5–7): `RidoutPadic/Assembly/Cores.lean`.
-/

namespace RidoutPadic.Assembly

theorem mixedCore_of (analytic : RidoutPadic.PadicAnalyticStatement)
    (bridge : RidoutPadic.RatMinorBridgeStatement) (cleared : RidoutPadic.ClearedIntegralityStatement)
    (mprime : RidoutPadic.MprimeCoreStatement) : RidoutPadic.MixedCoreStatement :=
  mixedCore_of_aux analytic bridge cleared mprime

theorem all_of_cores (basics : RidoutPadic.PadicBasicsStatement) (mprime : RidoutPadic.MprimeCoreStatement)
    (mixed : RidoutPadic.MixedCoreStatement) :
    RidoutPadic.StatementMprime ∧ RidoutPadic.StatementM ∧ RidoutPadic.StatementM3 ∧
      RidoutPadic.StatementIrrational :=
  have hMprime := statementMprime_of basics mprime
  have hM := statementM_of basics mixed
  ⟨hMprime, hM, statementM3_of hMprime hM, statementIrrational_of basics mprime⟩

end RidoutPadic.Assembly
