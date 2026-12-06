import RidoutPadic.Basics.Sharp
import RidoutPadic.Basics.Bridge

/-!
# W1 Basics: `padicBasics`, `ratMinor_bridge`, `sharp_of_irrational`

paper, §2 (log series, isometry, exponential identity, `r^N ≡ 1`), the `ℚ → ℂ` bridge for `ratMinor`, and
paper, Proposition 7.1(b) (sharpness from irrationality).
-/

namespace RidoutPadic.Basics

theorem padicBasics : RidoutPadic.PadicBasicsStatement := by
  refine ⟨fun ℓ _ x hx => logSeries_hasSum x hx, fun ℓ _ x v hv hx => ?_,
    fun ℓ _ r hnum hden => ?_⟩
  · have hq := theta_mul_lt_one x v hv hx
    exact ⟨norm_padicLogOne x hq, exp_padicLogOne x hq⟩
  · exact pow_logIndex_sub_one r hnum hden

theorem ratMinor_bridge : RidoutPadic.RatMinorBridgeStatement := ratMinor_bridge'

theorem sharp_of_irrational : RidoutPadic.SharpReductionStatement := sharp_of_irrational'

end RidoutPadic.Basics
