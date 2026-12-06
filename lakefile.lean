import Lake
open Lake DSL

package RidoutPadic where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

-- Ridout's theorem (denominator form) for logarithms; it depends on the mu_b(log r) = 1 proof,
-- which vendors r52367950-max/rational-log-irrationality.
require RidoutLog from git
  "https://github.com/telaviv/log-ridout-theorem.git" @ "72f4253e2484a63e411a939718ce722df7d3d93f"

@[default_target]
lean_lib RidoutPadic where
  globs := #[`RidoutPadic.+]
