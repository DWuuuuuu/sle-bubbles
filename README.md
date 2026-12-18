# SLE bubbles in Lean

**Lean 4.37.0 · Mathlib v4.37.0 · MIT · ordinary SLE for $0<\kappa<4$ and $\rho=0$**

What does the conformal radius of a random SLE bubble tell us about an interior point? For the area-marked law below, the radius divided by twice the height of the mark is independent of its location.

This standalone Lean 4 library builds on Da Wu's [revised thesis](https://arxiv.org/abs/2612.21438v1) and [SLE bubble paper](https://arxiv.org/abs/2302.13992v5). It includes the ordinary Brownian construction, weak convergence of ordered curves and reusable tools for conformal radius and conditional distributions. The project builds without the thesis checkout.

| Start here | What to look for |
| --- | --- |
| [Mathematical guide](docs/Mathematics.md) | How the SLE law, curve space and normalization are defined |
| [Moving a fixed mark](docs/MovingMark.md) and [sampling a random mark](docs/RandomMark.md) | Two probability statements and their proofs |
| [Exponential clocks](docs/Clocks.md) | The radius law, noncompact windows and a separate sign inequality |
| [Polygon example](examples/consumer/Profile/Polygon.lean) | Distinguish a pause from a reversal without importing SLE dynamics |
| [Audit](docs/Verification.txt), [supplement](docs/Supplement.txt) and [statement review](docs/Review.md) | Check the code against the mathematics |

```sh
git clone https://github.com/DWuuuuuu/sle-bubbles.git
cd sle-bubbles
lake exe cache get
lake build SLE BubbleClock Brackets
```

To read the offline guide, open `docs/index.html` in a browser after cloning. The [compiled statements](docs/Statements.txt) and [source record](docs/Provenance.md) can be read directly on GitHub. The project includes AI-assisted formalization and documentation. Independent mathematical review is welcome.

## A random interior mark

Choose a compact window $K$ of positive area in the upper half-plane. Restrict planar area on $K$ times bubble measure at a real root $r$ to pairs $(q,\eta)$ where the loop encloses $q$. Normalize this joint measure. Then the mark $q$ and the conformal radius at $q$ divided by $2\operatorname{Im}q$ are **independent**.

The mark density on $K$ is proportional to $(\operatorname{Im}q/|q-r|^2)^{8/\kappa-1}$. The loop marginal weights each loop by the area it encloses in $K$. Selecting any positive-area Borel part of the window leaves the radius distribution unchanged.

Read [the proof note](docs/RandomMark.md), [the factorization and independence proof](SLE/RandomMark.lean) and [the geometric statement on representative paths](SLE/RandomMarkGeometry.lean). The [consumer example](examples/consumer/Profile/Random.lean) checks the scaling of an actual radius threshold when the point is random.

```lean
import SLE.RandomMarkGeometry
open SLE

#check random_mark
#check Ordinary.randomMarked_indep
#check Ordinary.randomMarked_radius_cond
#check Ordinary.interiorRatio_indep
```

## Moving the interior mark

For the ordinary bubble measure at any real root r, condition on enclosing a fixed point q in the upper half-plane. The conformal radius at q divided by twice the height of q has the same probability law as the normalized radius at i for root zero. This includes the same Gamma moment formula and divergence interval.

Start with [the proof note](docs/MovingMark.md) and [the main declarations](SLE/MovingMark.lean). The [consumer example](examples/consumer/Profile/Moving.lean) checks the distribution function and the unnormalized thresholds at different heights.

```lean
import SLE.MovingMark
open SLE

#check moving_mark
#check Ordinary.normalizedRadius_law
#check Ordinary.marked_moment
```

## A change of cutoff

At root zero let D denote the Euclidean diameter and h = 8/κ − 1. Restrict both sides of the endpoint limit to D > s with s > 0. The ε⁻ʰ scaling stays unchanged. The limiting mass is finite, strictly positive and equal to s⁻ʰ times the mass at threshold one. Dilation rules out positive atoms. The [general theorem](SLE/Cutoff.lean) applies to continuous degree-one functions bounded above by a positive constant times outer radius.

The [path comparison](SLE/Alignment.lean) proves that for two representatives with no pauses, equality of ordered curves means exact alignment by a clock. The [triangle example](examples/consumer/Profile/Polygon.lean) shows what happens when pauses are allowed or order is forgotten.

## Try one calculation

For κ = 8/3 the law at any real root r gives mass 1/(4y²) to the event of enclosing r + iy, for y > 0. For example, at height two this gives 1/16. The [example package](examples/consumer) constructs a realization and proves the entire profile with one import.

```lean
import SLE.Bubble
open SLE

#check exists_ordinary
#check Ordinary.weakEndpoint
#check Ordinary.moment
#check Ordinary.enclosure_mass
#check Ordinary.integrate
```

Use `B : Ordinary κ` to keep the realization fixed. `B.lift` is a measure on parametrized paths at zero, while `B.law r` is the ordered measure at r. `B.law_unique D r` compares the latter for two realizations at the same κ. The constructor `ordinary hk hk'` takes proofs of the two strict parameter bounds.

## Choose an import

| Import | Starting point | Scope |
| --- | --- | --- |
| [SLE.Curve](SLE/Curve.lean) | `reparametrize`, `diameter_lipschitz` | Finite planar paths and their completion |
| [SLE.Pause](SLE/Pause.lean) and [SLE.Alignment](SLE/Alignment.lean) | `reparametrize_monotone`, `same_curve_iff_clock` | Monotone clocks, pauses and exact alignment |
| [SLE.Chart](SLE/Chart.lean) | `radius_of_bijOn` | A pointed holomorphic bijection suffices |
| [SLE.Restriction](SLE/Restriction.lean) | `tendsto_restrict_of_null_frontier` | Weak convergence across a null boundary |
| [SLE.Radius](SLE/Radius.lean) | `extremalRadius`, `radius_of_chart` | Holomorphic disks and a specified inverse chart |
| [SLE.Measure](SLE/Measure.lean) | `RelativeTest.integral_tendsto_ae` | Weak convergence under a measurable observation |
| [SLE.Transfer](SLE/Transfer.lean) | `integral_tendsto_of_invariant` | Continuous, bounded tests unchanged by a clock |
| [SLE.Conditioning](SLE/Conditioning.lean) | `map_condition`, `condition_scale` | Pushforward and positive finite rescaling |
| [SLE.DomainRadius](SLE/DomainRadius.lean) | `extremalRadius_lsc` | Lower semicontinuity under simultaneous variation of domain and center |
| [SLE.MarkedProduct](SLE/MarkedProduct.lean) | `map_restrict_prod_of_cond` | A common conditional law gives a product after retaining the mark |
| [SLE.Endpoint](SLE/Endpoint.lean) | `test_limit` | A second derivation of convergence for arc tests |
| [SLE.Bubble](SLE/Bubble.lean) | `Ordinary` | Brownian construction, moments, enclosure and recovery |
| [SLE.Cutoff](SLE/Cutoff.lean) | `Ordinary.diameter_endpoint`, `Ordinary.gauge_endpoint` | Homogeneous cutoffs and positive-level nullity |
| [SLE.Mark](SLE/Mark.lean) | `Ordinary.marked_pin` | Conditioned ordered law under a fixed change of mark |
| [SLE.OrderedRadius](SLE/OrderedRadius.lean) | `normalizedRadius_joint` | Measurable radius on the ordered curve space |
| [SLE.RadiusTransport](SLE/RadiusTransport.lean) | `twist_component_image`, `twist_radius` | Möbius transport on genuine paths |
| [SLE.MovingMark](SLE/MovingMark.lean) | `moving_mark`, `Ordinary.radius_at_two_marks` | Equality in law, almost-sure geometric interpretation and moments |
| [SLE.RandomMark](SLE/RandomMark.lean) | `random_mark`, `Ordinary.randomMarked_map` | Area-marked probability, product law, independence, conditional laws and moments |
| [SLE.RandomMarkGeometry](SLE/RandomMarkGeometry.lean) | `Ordinary.interiorRatio_indep` | Independence for the bounded planar component on representatives |

The imports through `SLE.MarkedProduct` have no stochastic Loewner dependencies. The umbrella import `SLE` includes the main library. Import `BubbleClock` or `Brackets` separately for the two supplements. Use the `SLE` namespace for the library API. The names inherited from the thesis can collide if the original LeanCheck stages are also imported. Use a separate environment for those stages. The source markers in [SLE/Internal](SLE/Internal) identify the thesis proofs.

## Holding times and finite weighted windows

For any Borel $K\subset\mathbb H$ of strictly positive finite weighted mass, [`BubbleClock.finite_window`](supplement/BubbleClock.lean#L69) gives independence on ordered curves. [`BubbleClock.product_law`](supplement/BubbleClock.lean#L93) identifies the second marginal via independent exponential holding times. The bounded-component theorem for parametrized representatives uses compact windows.

```lean
import BubbleClock
import Brackets

#check BubbleClock.finite_window
#check BubbleClock.product_law
#check Brackets.mixture_sign
```

See [Clocks](docs/Clocks.md) for the formalized estimates and their analytic scope.

## Build and verify

Use Lean 4.37.0 (see `lean-toolchain`), a POSIX shell, Git and Python 3.9+. The launcher uses a project-local toolchain when present and otherwise uses the compiler on your path. On a new checkout with elan, obtain the pinned Mathlib cache once. From the project root run

```sh
lake exe cache get
scripts/verify
```

The second command can run offline with the dependencies and toolchain installed. Proof replay defaults to one worker to limit memory pressure. See the [fresh local rebuild](docs/Reproduction.txt) for evidence and the exact scope. It rebuilds the library and tests with warnings as errors, verifies dependency pins, audits transitive axioms, exports the main types, replays local modules with `leanchecker`, checks two further uses and regenerates the [guide](docs/index.html) and [import inventory](docs/Inventory.txt). The guide uses only local assets and needs no web server.

* The [consumer](examples/consumer) builds five modules with a separate manifest and a path dependency on this library. It shares the pinned dependency cache. See the [consumer report](docs/Downstream.txt).
* The standalone [claim](review/Challenge.lean) states the abstract independence argument with only Mathlib. The [solution](review/Solution.lean) uses `SLE.MarkedProduct`. The [review check](docs/Claim.txt) compiles the statement with project imports removed from the search path, then compiles and replays both files. This is a local check.
* For a quick example try `./run lake --no-cache --wfail build Tests.Paths`. The [path tests](Tests/Paths.lean) and [endpoint tests](Tests/Endpoint.lean) distinguish clocks, admissible limits and boundary effects. The [bubble](Tests/Bubble.lean), [moving-mark](Tests/MovingMark.lean) and [random-mark](Tests/RandomMark.lean) tests cover the pole cases, zero powers, a quarter moment, area weights and the singleton-window failure.

### Optional comparisons

```sh
python3 scripts/check_origin.py /path/to/LeanCheck
python3 scripts/compare_statements.py /path/to/LeanCheck
python3 scripts/check_chart.py /path/to/IsConformalRadius.lean
```

The first two commands check the [frozen source inputs](docs/thesis.sha256) and [selected statements](docs/Comparison.txt). The latter comparison requires a completed project audit and the compiled original Stage 12. The third command needs the [exact external file](docs/External.txt). The ordinary build needs neither original package. See [contribution instructions](CONTRIBUTING.md) and [changes](CHANGELOG.md).

## Citation and license

See [CITATION.cff](CITATION.cff) for the software citation. The code and associated documentation are available under the [MIT License](LICENSE). The thesis, papers and dependencies keep their own terms. For the general bubble measures see [Zhan](https://arxiv.org/abs/2206.04481v2). The [provenance record](docs/Provenance.md) distinguishes the extracted proofs from extensions.
