# Source record

The standalone project was assembled on 18 December 2026 from Da Wu's Lean formalization accompanying *Topics in Random Conformal Geometry*. The source comparison uses the LeanCheck tree at parent revision `732afcd2d1ad1b8d26a561fd6431450e55d2159c`. The [hash list](thesis.sha256) identifies the actual inputs. Work elsewhere in the parent checkout is outside this snapshot.

## What changed

* Starting at `Stage12.lean`, the transitive closure of the local imports contains 333 files. Ten import-only entry points have a module comment and no declarations.
* Five blocks of definitions and proofs from Stage 8 now live in [Curve/Core.lean](../SLE/Curve/Core.lean). They are the time interval, path type, clock and distance development, completion, and extent. All declarations of the old Distance file moved here.
* The remaining 322 proof sections are grouped by topic into twelve files. Search for a marker such as `-- Source: Stage11/Proposition.lean` to locate an original file. The groups combine Mathlib imports and close the two anonymous sections from each source file explicitly. One formerly unqualified reference in Stage2/Weak.lean is spelled `Thesis.Radius.moment` to resolve a collision with the probability namespace.
* [check_origin.py](../scripts/check_origin.py) checks the source hashes, their transitive closure and these text transformations, including the allowed name change. It does not treat different imports as automatically semantics-preserving. The package therefore rebuilds the regrouped proofs and checks the resulting declarations. The [statement comparison](Comparison.txt) matches 42 selected definitions and theorem types against output obtained by loading the compiled original Stage12 separately. The [comparison script](../scripts/compare_statements.py) requires that optional original build and the local audit output.
* [Curve](../SLE/Curve.lean), [Radius](../SLE/Radius.lean), [Measure](../SLE/Measure.lean), [Transfer](../SLE/Transfer.lean), [Endpoint](../SLE/Endpoint.lean), [Conditioning](../SLE/Conditioning.lean), [Bubble](../SLE/Bubble.lean) and [Mark](../SLE/Mark.lean) provide the extracted interfaces, generalizations and applications. The original special-purpose path-test proof remains in the archived development. The new route via `SLE.test_limit` is independently usable.
* `SLE.Radius` adapts the local planning pilot and Stage 4. The tests draw on the thesis checks and vertical-profile pilot. The audit script adapts LeanCheck's verification approach. The project uses its own pinned toolchain and Mathlib dependency cache locally. Neither the compiler nor cached build products belong in source distribution.

## Moving-mark extension

[DomainRadius](../SLE/DomainRadius.lean), [OrderedRadius](../SLE/OrderedRadius.lean), [RadiusTransport](../SLE/RadiusTransport.lean) and [MovingMark](../SLE/MovingMark.lean) are additional AI-assisted formalizations in this project. They use the existing thesis geometry, pole-avoidance and covariance proofs, along with the extracted conditioning and radius lemmas. The 42-declaration comparison concerns the original thesis results and definitions. The additional statements are separately included in the Lean build, axiom audit and kernel replay. See [the proof note](MovingMark.md) for the mathematical scope and [the external package](../examples/consumer/Profile/Moving.lean) for a check against unnormalized thresholds.

## Random-mark extension

[MarkedProduct](../SLE/MarkedProduct.lean) proves two general measure identities for a restricted product. [RandomMark](../SLE/RandomMark.lean) applies them to the extracted enclosure mass and the fixed-mark distribution. [RandomMarkGeometry](../SLE/RandomMarkGeometry.lean) verifies the result on parametrized paths. These are new AI-assisted proofs in this package. The independent Lake package checks a [joint threshold event](../examples/consumer/Profile/Random.lean) against the original radius observable. See the [sampling rule and proof](RandomMark.md) for the scope of the extension.

## Curve, cutoff and chart extensions

[Pause](../SLE/Pause.lean) and [Alignment](../SLE/Alignment.lean) compare zero distance, continuous monotone time changes and exact clocks. [Measure](../SLE/Measure.lean) includes the limit-almost-everywhere version of the test theorem. [Restriction](../SLE/Restriction.lean) and [Cutoff](../SLE/Cutoff.lean) change the endpoint cutoff using dilation and a boundary argument. [Chart](../SLE/Chart.lean) derives an inverse theorem for disk charts. These additions and the [triangle](../examples/consumer/Profile/Polygon.lean), [endpoint](../Tests/Endpoint.lean) and [separate claim](../review/Challenge.lean) checks are AI-assisted. None of these extensions is counted among the 42 comparisons.

The optional [external comparison](External.txt) uses the original [IsConformalRadius file](https://github.com/leobon12/lean-formalizations/blob/7a6e17afaabfc0d2c2a44ae4d507ce009b0117e3/InteractingSLE/Frozen/Spec/IsConformalRadius.lean) from `leobon12/lean-formalizations`. The [script](../scripts/check_chart.py) checks its Git blob and compiles the definition locally with the library import and two comparison lemmas. Its contents are omitted from this archive. There is no dependency on that repository in the Lean project.

## Attribution and review

The thesis credits Zhan for the general endpoint-limit theorem and covariance results. The ordinary radius proposition and the thesis applications should be identified with the revised thesis text. The code includes an ordinary Brownian construction and a route to the required covariance rather than a formalization of every force-point result.

OpenAI Codex assisted with extraction, regrouping, proof design, Lean code, tests, documentation and automated verification. Codex also generated the [clock](../supplement/BubbleClock.lean) and [interpolation](../supplement/Brackets.lean) supplements. Their [verification report](Supplement.txt) is independent of the historical comparison. The checks establish statements about the given definitions. Independent review of mathematical correspondence and priority remains open.

The [MIT License](../LICENSE) applies to the software and associated documentation here. Dependency code, external chart source, manuscripts and the rest of the thesis project are excluded.

The package retains `Thesis.*` names in its implementation. Import it independently. Importing an original Stage module in the same environment can create duplicate declaration names. If simultaneous use becomes important, move the common definitions into one dependency before doing so.
