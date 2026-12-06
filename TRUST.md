# What you have to trust

1. **The Lean kernel and Mathlib** (`d13f23b7`), with the axioms `propext`, `Classical.choice`, `Quot.sound`
   (`Axioms.lean`). No `sorry`, `admit`, `axiom` or `native_decide` occurs in `RidoutPadic/` (nor in the dependencies;
   see their own `TRUST.md`).
2. **The statements** in `RidoutPadic/Statements.lean`. They use only Mathlib definitions plus the series definition of
   the ℓ-adic logarithm, all in that file. Convergence of the series is proved (`RidoutPadic.Basics`), and
   `StatementIrrational` rules out a degenerate value. An independent fidelity referee compared the statements with the
   accompanying paper (`FIDELITY_REFEREE.md`: PASS with notes; the scope limits it found are stated in the paper and in
   `README.md`).

You do **not** have to trust:

* the dependencies (telaviv/log-ridout-theorem, telaviv/log-base-b-irrationality-exponent, the vendored rational-log
  library) or any code ported from them (all AI-written and not reviewed by humans): every theorem used is re-checked by
  the kernel in this build, and none of their statements enters ours as a hypothesis;
* the accompanying paper, the Liu–Jiang–Zhang interpolation theorem, or the papers of OpenAI and Yu: the Lean proof
  replaces them; the interpolation theorem is proved in the vendored library, not assumed;
* the internal interface `RidoutPadic/Interface.lean`: every Prop there is proved, not assumed.

Not done: a replay in an independent checker, and human review of the statements.
