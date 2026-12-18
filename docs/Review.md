# Statement review sheet

**1.0.0 · 18 December 2026 · independent review pending**

Use [theorem types and predicate bodies](Statements.txt), [the result map](theorems.html) and the [mathematical guide](Mathematics.md) together. The two sets of page numbers below are printed page numbers in the local revised sources for [Wu, thesis v1](https://arxiv.org/abs/2612.21438v1) and [Wu, paper v5](https://arxiv.org/abs/2302.13992v5). Compare those versions when reviewing. The [source hashes](Verification.txt) and [input list](thesis.sha256) record the original library inputs. The [supplement report](Supplement.txt) contains the additional proof checks.

## Read the definitions first

| Topic and source | Predicate or proof to inspect | Check and scope |
| --- | --- | --- |
| 1. Driver and orientation · thesis Thm. 3.3.4 p. 42 · paper Thm. 2.1 p. 8 | [LoewnerFlow](../SLE/Internal/LoewnerFlow.lean) lines 279 and 1318, [SimpleTrace](../SLE/Internal/SimpleTrace.lean) `chord`, [Endpoint](../SLE/Internal/Endpoint.lean) lines 594 and 637 | Standard Brownian input, driver √κ B, capacity coefficient 2. Follow the map from the infinite chord back to the finite chord starting at ε and ending at 0. Check all almost-sure qualifications. The code takes ρ = 0. |
| 2. Mark and endpoint · same references | [Root](../SLE/Internal/Endpoint.lean) lines 116–121, [Bubble and WeakEndpoint](../SLE/Internal/Endpoint.lean) lines 2498 and 2754, [avoids and regular_limit](../SLE/Internal/Construction.lean) lines 1402 and 1419 | Arcs avoid i by type. Independently trace the probability bound excluding i in the planar limit, simplicity on [0,1), σ-finiteness, strict L > s for every s > 0, and ε raised to −(8/κ − 1). |
| 3. Clock and uniqueness · thesis (3.5) p. 36 · paper (2.2) p. 8 | [Clock, distance and completion](../SLE/Curve/Core.lean) lines 25, 46 and 100, [same_curve_iff_clock](../SLE/Alignment.lean) line 51, [unique_ordered](../SLE/Internal/Construction.lean) line 2517 | Finite planar paths with endpoints included. On paths without constant intervals verify exact clock equivalence. On the larger space pauses disappear. Uniqueness concerns ordered pushforwards for this construction. No spherical-path claim. |
| 4. Pinned radius · thesis (1.9) and Prop. 1.1.5 p. 7 · paper (1.9) and Prop. 1.5 p. 5 | [encloses, domain, planarRadius and Formula](../SLE/Internal/Endpoint.lean) lines 674–678 and 794, [construction](../SLE/Internal/Construction.lean) line 2506, [chart comparison](../SLE/Chart.lean) | Check the component at i, radius divided by 2, finite positive conditioning mass, real powers and extended nonnegative integral. Verify divergence at both poles. The external chart comparison assumes a pointed bijection. |
| 5. Enclosure and recovery · thesis Lemma 4.3.1 and (4.19) p. 86 · paper Lemma 5.1 and (5.1) p. 38 | [E and lemma_4_3_1](../SLE/Internal/Enclosure.lean) lines 658 and 1497, [enclosure_mass and integrate](../SLE/Bubble.lean) | Inspect winding on representatives, translation, exceptional real pole, c★ and the kernel exponent. Erasure divides by Euclidean area. This is separate from the quantum-area argument in the thesis. |

## Stress tests for the extensions

* **Test functions.** Read [RelativeTestAt](../SLE/Measure.lean). At each good limiting representative the comparison ranges over every representative. A test reading the midpoint can distinguish two clocks on the same segment. Compare the [triangle with a pause](../examples/consumer/Profile/Polygon.lean) and the [inadmissible limit of arcs](../Tests/Endpoint.lean).
* **Diameter.** [Cutoff](../SLE/Cutoff.lean) proves boundary nullity through scaling before restricting. Check the example of masses approaching zero from above and the threshold ratio at κ = 2. The theorem changes the cut on both sides. It never identifies the two tail constants.
* **Moving the mark.** In [MovingMark](../SLE/MovingMark.lean), fix each point before discarding the pole-hitting paths. Check the derivative at q and the normalization by 2 Im q. Compare the off-axis example with the pinned experiment.
* **Sampling and geometry.** [RandomMark](../SLE/RandomMark.lean) keeps the area-biased loop marginal. Verify positivity and finiteness before independence. In [RandomMarkGeometry](../SLE/RandomMarkGeometry.lean), check the almost-sure identification of the bounded planar component. No common exceptional set for every possible mark is assumed.
* **Separate statement.** Read [Challenge](../review/Challenge.lean) without opening the [solution](../review/Solution.lean). Check that the measure, retained coordinate, conditional observable, positive sections, density and product are fully specified. This isolates the measure argument. The SLE geometry is proved in the library.

* **Holding times and signs.** Check the law identification for the pinned lift and the use of positive finite mark mass in [BubbleClock](../supplement/BubbleClock.lean). Compare the parity in [Brackets](../supplement/Brackets.lean) with the number of rates. The integrated estimate is separate from an explicit SLE distribution expansion.

## Independent review record

| Review | Reviewer | Date | Status | Discrepancy and resolution |
| --- | --- | --- | --- | --- |
| 1. Brownian chord conventions | — | — | Unreviewed | — |
| 2. Support and endpoint | — | — | Unreviewed | — |
| 3. Curves and uniqueness | — | — | Unreviewed | — |
| 4. Radius and moments | — | — | Unreviewed | — |
| 5. Enclosure and recovery | — | — | Unreviewed | — |
| Extensions and Lean interfaces | — | — | Unreviewed | — |

For a discrepancy record the source version and page, the printed type, the concrete failing case and the disposition. Rerun the checks on any revised candidate. Obtain permission before making a reviewer’s name or comments public.
