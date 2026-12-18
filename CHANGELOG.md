# Changes

## 1.0.0 · 18 December 2026

First public version of the ordinary SLE bubble formalization for 0 < κ < 4 and ρ = 0.

- Extract the Brownian bubble construction through Stage 12 into a standalone Lean project with pinned dependencies.
- Prove invariance under monotone pauses and exact clock recovery for paths without constant intervals.
- Transfer weak limits to tests on representatives and to homogeneous size cutoffs, including diameter.
- Identify the extremal radius with the derivative of a supplied pointed disk chart.
- Transport the full normalized radius law to any fixed mark in the upper half-plane. Factor the marked law and interpret it geometrically on representatives.
- Identify the radius law using independent exponentials and extend the ordered probability result to Borel windows of finite positive weighted mass.
- Prove interpolation and integrated sign inequalities for finite sets of distinct positive rates, using only Mathlib.
- Provide a separate consumer package, tests, an offline guide, an axiom audit and kernel replay.
