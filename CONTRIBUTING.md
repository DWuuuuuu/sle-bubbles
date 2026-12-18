# Contributing to SLE bubbles in Lean

Contributions are welcome under the [MIT License](LICENSE). An issue with a precise mathematical question, a minimal counterexample or a usability report is also helpful.

## Start small

Use the [import graph](docs/imports.html) to find a layer that has the dependencies you need. Try the independent [triangle](examples/consumer/Profile/Polygon.lean) or [enclosure profile](examples/consumer/Profile.lean). Read the [review sheet](docs/Review.md) before changing a mathematical convention.

* Keep the `module` header and explicit imports. Keep new interfaces in `SLE`. The `Thesis` namespace and source markers support comparison with the frozen originals.
* For a theorem change, give the mathematical statement, a positive calculation and a boundary case. Include the parameter range, sample space, normalization and quantifier order. Show where hypotheses are used.
* Add a minimal import test. Keep generic geometry and measure theory free of imports through `SLE.Internal`. If a new module goes into the umbrella, add the import to `SLE.lean` or `Tests.lean`. Include important new names in `scripts/audit.py` and document the result.
* Run `scripts/verify`. Inspect the axiom reports and rendered theorem statements. Do not edit generated results by hand. The external comparisons are separate and require their own pinned inputs.

## Three possible first contributions

1. **Quantify the pause approximation.** Give an explicit sup-distance bound on the convex clock approximation for a Lipschitz path, then specialize to the terminal pause on the triangle. Use only the path layer.
2. **Another homogeneous cut.** Use the horizontal span of a trace. Prove the Lipschitz estimate and scaling before applying `Ordinary.gauge_endpoint`. Distinguish weak convergence from positivity of the resulting mass.
3. **Allow empty sections.** Extend the common-law product argument to permit ν-null fibers, with the conditional-law hypothesis imposed only on positive sections. Test a window with two atoms, one having an empty allowed fiber. Preserve the positive finite total mass hypothesis when claiming a probability.

Record the contributor’s chosen name, mathematical and code contributions, use of AI tools, and source credits. Acknowledge reviewers only with permission. The in-house consumer and review tests are examples of reproducibility and do not count as independent reviews.
