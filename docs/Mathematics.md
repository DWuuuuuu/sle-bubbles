# How to audit the bubble statements

**Scope** · Ordinary SLE with $\rho=0$ and $0<\kappa<4$, using the endpoint-separation normalization in the revised thesis. The proof constructs a Brownian realization for each such $\kappa$. A separate construction for nonzero force weights or the later quantum welding statements is outside this package.

Use the [printed Lean definitions and theorem types](Statements.txt) alongside the source. The comparison below is with the local revised thesis text. It records an AI-assisted reading, with independent mathematical review still open.

## 1. What counts as a curve?

For finite planar paths $f,g$ on $[0,1]$ put

$$d(f,g)=\inf_{\sigma}\sup_t |f(t)-g(\sigma(t))|.$$

Here $\sigma$ is a homeomorphism fixing both endpoints. [Core](../SLE/Curve/Core.lean) proves in `clock_order` that this condition is equivalent to strict increase. The distance is a pseudometric on maps. The metric completion identifies distance-zero representatives. [Endpoint](../SLE/Internal/Endpoint.lean) proves `moving_dense` for paths without a constant interval. [Alignment](../SLE/Alignment.lean) proves the converse to clock invariance for two paths with no constant subintervals, including simple loops. Take limits along a common ultrafilter of clocks and their inverses that nearly attain zero distance. The absence of pauses forces both limiting maps to be strictly increasing. Their order relations rule out jumps and give an actual clock. [Pause](../SLE/Pause.lean) proves invariance under continuous nondecreasing reparametrizations fixing both endpoints by approximating them with clocks. A pause can prevent exact alignment. Spherical paths through infinity would require a different metric. Compare `thesis/curves-and-welding.tex`, lines 245–261.

[Path tests](../Tests/Paths.lean) use $f(t)=t$, $g(t)=t^2$, and the reversed segment. In the first pair, clock invariance identifies the curves but the real midpoint is $1/2$ versus $1/4$. The reversed segment has the same image as the original and distance at least one. These examples explain the choice of ordered curves.

The [size lemmas](../SLE/Curve.lean) prove that outer radius $L$ is 1-Lipschitz and diameter $D$ is 2-Lipschitz. On the completion $D\le 2L$. The bound $L\le D$ uses a representative whose image contains zero. A constant path at one disproves the unconditional lower bound. `Ordinary.finite_diameter` uses $\{D>s\}\subseteq\{L>s/2\}$ at root zero. Section 2 gives the stronger endpoint result.

The [triangle example](../examples/consumer/Profile/Polygon.lean) separates two *closed* loops with identical trace and endpoints by at least $1/2$. Traversing the triangle with a terminal pause gives the same ordered curve but admits no exact clock from the unpaused triangle to that representative in the equation `triangle.comp pause = triangle.comp σ`. For slightly dilated, paused triangles the timed distance stays at least one, yet their point masses converge weakly after forgetting speed.

## 2. Which law converges?

Write $\gamma=\sqrt{\kappa}$, $h=8/\kappa-1$. Substitution of $\rho=0$ in $(\rho+2)(2\rho+8-\kappa)/(2\kappa)$ gives exactly $h$. For $0<\varepsilon\le1$ let $P_\varepsilon$ be the law of an oriented chord from $\varepsilon$ to zero, with speed forgotten. The statement in `shared/endpoint-theorem.tex` specializes to

$$\varepsilon^{-h}\,P_\varepsilon|_{\{L>s\}}
\ \Longrightarrow\ m_0|_{\{L>s\}},\qquad s>0,\quad\varepsilon\downarrow0.$$

* [LoewnerFlow](../SLE/Internal/LoewnerFlow.lean) uses the driver $\gamma B_t$ in `drive` and the coefficient $2/(G_t(z)-\gamma B_t)$ in `Safe.time` on the surviving interval. [SimpleTrace](../SLE/Internal/SimpleTrace.lean) defines `pinned`, `pin_start`, `toTime`, `joinPath` and `chord`. [Endpoint](../SLE/Internal/Endpoint.lean) maps back to the upper half-plane. `PlanarChord` requires measurability, starting point, simplicity, an almost-everywhere path identity and a closed-arc sample. Its endpoint zero is part of the type `Arc`.
* The marked space `Root` has both endpoints zero. Its paths stay in the closed upper half-plane and avoid $i$. `SimpleRoot` requires injectivity on $[0,1)$. A type restriction on the mark is insufficient evidence about passage to the limit. [Construction](../SLE/Internal/Construction.lean) proves `avoids` for a cluster law on unrestricted planar paths using small-disk probabilities. `regular_limit` combines this with `simple_limit` before the final construction.
* `experiments` scales finite measures, with a strict cut $s<L$, and `WeakEndpoint` uses weak convergence at every positive threshold. `Ordinary.infinite` checks infinite total mass at zero. `Ordinary.finite_cutoff` checks finite restrictions. `Ordinary.sigmaFinite` covers every translated root.
* `Thesis.Bridge.proposition_1_1_5` constructs the objects from the two bounds on $\kappa$. `Thesis.Bridge.unique_ordered` and `Ordinary.law_unique` assert uniqueness after forgetting speed. `Thesis.Bridge.universal` compares a Brownian realization with the canonical one. A unique clock, a canonical inverse on the completion and additional boundary or Markov characterizations do not follow from the API.

### Replacing outer radius by diameter

[Cutoff](../SLE/Cutoff.lean) works at root zero with a continuous function $G$ on ordered curves. Assume $G(a\eta)=aG(\eta)$ for every parametrized path and $a>0$, and $G\le C L$ on the completion for some $C>0$. Dilation covariance implies $m_0(G>s)=s^{-h}m_0(G>1)$ for $s>0$. A positive atom would force an uncountable family of disjoint positive-mass levels in a σ-finite space. Hence the boundary of $\{G>s\}$ is null. Restrict the finite endpoint limit for $L>s/C$ using [Restriction](../SLE/Restriction.lean). This gives the same limit with both restrictions replaced by $G>s$, keeping the factor $\varepsilon^{-h}$.

For $G=D$, take $C=2$. Positivity uses $L\le D$ on actual arcs ending at zero. Thus $0<m_0(D>s)<\infty$ and `Ordinary.diameter_endpoint` proves weak convergence. There is no identification of the tail constants for different choices of $G$. The [boundary test](../Tests/Endpoint.lean) shows why ordinary weak convergence alone does not suffice for restriction. Unit masses at $1/(n+1)$ tend to the unit mass at zero, but restricting to $(0,\infty)$ retains the whole sequence and removes the limit.

## 3. Why the test theorem needs a represented limit

In [Measure](../SLE/Measure.lean), $\pi:X\to Y$ is measurable and $Y$ is metric with its Borel structure. The finite pushforwards converge weakly to $\pi_*\nu$ for an actual finite measure $\nu$ on $X$. A bounded measurable real test $f$ must be continuous with respect to $d(\pi x,\pi z)$ at $\nu$-almost every $x$ in `RelativeTest.integral_tendsto_ae`. At such a point the continuity estimate must hold against **all** representatives $z$, including points outside the support of $\nu$. This forces equal values throughout any fiber containing such an $x$. The everywhere-continuous version follows immediately. If $|f|\le C$, use the bounded Lipschitz approximations

$$g_n(y)=\min\bigl(C,\inf_{x\in X}(f(x)+n\,d(y,\pi x))\bigr).$$

Their pullbacks converge to $f$ at every good representative. Dominated convergence on $\nu$ and weak convergence against each $g_n$ give a lower bound. Apply the lower bound to $-f$ for the reverse inequality. The empty-space case is separate. The theorem makes no choice of values of $f$ at points lacking representatives.

[Transfer](../SLE/Transfer.lean) proves relative continuity by time alignment. [Endpoint](../SLE/Endpoint.lean) gives the analogous argument on the admissible arc subtype. `map_chords` checks the scaling and restriction under pushforward, and `test_limit` recovers `AtCut` from `WeakEndpoint`. The [bubble API](../SLE/Bubble.lean) applies it in `Ordinary.invariant_tests`. This is a separate derivation alongside the historical Stage 8 proof.

### Comparison with a standard portmanteau argument

Here is a second, informal derivation to locate the mathematical content. The checked Lean proof above uses envelopes. For a closed $F\subseteq\mathbb R$ set
$H_F=\overline{\pi(f^{-1}(F))}\subseteq Y$. Then $f^{-1}(F)\subseteq\pi^{-1}(H_F)$. At a good representative $x$ with $f(x)\notin F$, the positive separation from $F$ and relative continuity give a ball around $\pi(x)$ disjoint from $\pi(f^{-1}(F))$. Hence the reverse inclusion holds up to a $\nu$-null set. Portmanteau applied on $Y$ now gives

$$\limsup_i \mu_i(f^{-1}(F))\le(\pi_*\nu)(H_F)=\nu(f^{-1}(F)).$$

Total masses converge by the constant test one. Consequently the masses of intervals whose endpoints are not atoms of $f_*\nu$ converge, by the closed-set bound and its open-set counterpart. Partition a bounded interval containing the full range of $f$ in its interior into arbitrarily short intervals with non-atomic endpoints. This is possible because a finite measure has only countably many atoms. Integrating the step approximation to the identity on each partition costs at most its mesh times the mass, and the masses are eventually bounded. This proves the desired integral convergence. The empty source case is immediate.

In the pinned [Mathlib Portmanteau file](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Portmanteau.lean), `FiniteMeasure.limsup_measure_closed_le_of_tendsto` supplies the closed-set direction. The converse `tendsto_of_forall_isClosed_limsup_le` there uses probabilities and a countably generated filter. The envelope proof directly treats finite measures and arbitrary filters. The useful interface takes a test on representatives without requiring an ambient continuous extension. These comparisons do not establish a new portmanteau theorem.

## 4. What the moment computes

For the component of $\mathbb H\setminus\eta$ containing $i$, let $R=\mathrm{Rad}(D,i)/2$, $Q=2/\gamma+\gamma/2$ and $\Delta_\alpha=\alpha(Q-\alpha/2)/2$. In `shared/radius-intro.tex`, Proposition 1.1.5 concerns the law conditioned to enclose $i$. Its moment for real $\alpha$ is

$$
\mathbb E[R^{2\Delta_\alpha-2}]=
\begin{cases}
\displaystyle\frac{\Gamma(2\alpha/\gamma-1)\Gamma(8/\kappa+1-2\alpha/\gamma)}
{\Gamma(8/\kappa-1)},&\gamma/2<\alpha<Q+2/\gamma,\\
+\infty,&\text{otherwise}.
\end{cases}
$$

The representative event `encloses` is defined via the bounded complementary component of the planar path. `Ordinary.mass_lift` proves strictly positive finite mass and `Ordinary.conditioned` gives a probability. `Ordinary.moment` takes the extended nonnegative integral, so divergence remains visible.

The definition `planarRadius` is exactly the supremum of derivative norms of centered holomorphic disks into the indicated component. [Radius](../SLE/Radius.lean) proves equality with the derivative norm of a uniformizing chart given a holomorphic inverse and the two inverse equations. [Chart](../SLE/Chart.lean) derives holomorphicity of the inverse from a pointed holomorphic bijection of the unit disk. Thus `radius_of_bijOn` only needs the forward chart. The converse in `radius_chart_iff` assumes existence of a pointed chart. Existence of a uniformization on every random component is not a conclusion here. See the [external predicate comparison](External.txt). The disk test gives one and the Cayley-chart test gives two at $i$ in $\mathbb H$. The extracted `radius_exact` and `factor_two` identify $R$ with the disk extremal radius. `radius_pos` and `cr_unit` give $0<R\le1$, which matters for negative powers.

The [parameter checks](../Tests/Bubble.lean) include the two poles, the two zero exponents at $\gamma,4/\gamma$, and $\kappa=2$ with $\alpha=3\gamma/2$. In the last case the exponent is $1/4$, the Gamma arguments are $2,2,3$ and the expectation is $1/2$.

## 5. Enclosure, area and a fixed change of mark

For real $r$ and $q\in\mathbb H$, put $k_r(q)=\operatorname{Im}(q)/|q-r|^2$ and
$c_*=\Gamma((h+1)/2)/(h\sqrt{\pi}\,\Gamma(h/2))$. Then

$$m_r(E(q))=c_* k_r(q)^h.$$

[Enclosure](../SLE/Internal/Enclosure.lean) defines `E` using an open extension of winding. `E_iff` identifies it for closed representatives and `shifted_inside` supplies the bounded-component interpretation for simple rooted representatives. `area` integrates against planar Lebesgue measure restricted to the upper half-plane. `area_ae` gives finite positive area. `conditioned_meas` gives the measurable family needed for the mixture. For every nonnegative measurable $F$, `Ordinary.integrate` states

$$\int F\,dm_r =
\int_{\mathbb H} c_* k_r(q)^h
\left[\int \frac{F(\eta)}{A(\eta)}\,m_r(d\eta\mid E(q))\right]d^2q .$$

Here $A$ is Euclidean area. Integrating the enclosure indicator over the point first gives $A(\eta)$, explaining the inverse-area weight. See `shared/uniform.tex`, Lemma 4.3.1, lines 12–30. For $\kappa=8/3$, $h=2$ and $c_*=1/4$. At $q=r+3+4i$ the weight is $4/25$, so the mass is $(1/4)(4/25)^2=4/625$.

[Mark](../SLE/Mark.lean) gives two pushforward identities for one conditioned **representative** probability. For fixed $r,q$ write $z=q-r$, $a=\operatorname{Im}(z)/|z|^2$ and $b=-\operatorname{Re}(z)/|z|^2$. Translation yields $m_r(\cdot\mid E(q))$. Applying $T(w)=aw/(1+bw)$ in coordinates based at zero yields $m_0(\cdot\mid E(i))$. Indeed $T(z)=i$, `clear_ae` handles the pole for this fixed choice of $b$, and [condition_scale](../SLE/Conditioning.lean) cancels the finite positive covariance factor $a^h$.

The [consumer checks](../examples/consumer/Profile/Checks.lean) prove that pushing the conditioned representative measure for the moment formula through `forgetSpeed` gives exactly the ordered probability at $i$. For any measurable ordered observable, `Profile.observable_law` then identifies its distribution in both pinned experiments.

## 6. Normalized conformal radius at arbitrary fixed marks

The [moving-mark theorem](../SLE/MovingMark.lean) proves equality of the full probability laws

$$
(R_q)_* m_r(\cdot\mid E(q))=(R_i)_* m_0(\cdot\mid E(i)),\qquad
R_q(\eta)=\frac{\operatorname{Rad}(D_\eta(q),q)}{2\operatorname{Im}q}.
$$

The [proof note](MovingMark.md) details the geometric identification, the measurable extension on the completion, and the cancellation of the derivative after normalization. The equality transfers the Gamma formula in Section 4 to every fixed interior mark. The proof permits the exceptional set to depend on the mark.

## 7. Independence for an area mark in a window

Let $K\subset\mathbb H$ be compact with positive area, $Z_r(K)=\int_K k_r(q)^h\,d^2q$ and $\nu_\kappa$ the common radius law in Section 6. The [random-mark theorem](../SLE/RandomMark.lean) proves

$$
\begin{aligned}
P_{r,K}(dq,d\eta)&=\frac{\mathbf 1_K(q)\mathbf 1_{E(q)}(\eta)}{c_* Z_r(K)}
                     \,d^2q\,m_r(d\eta),\\
\mathcal L_{P_{r,K}}(q,R_q)&=
 \frac{\mathbf 1_K(q) k_r(q)^h}{Z_r(K)}\,d^2q\otimes\nu_\kappa .
\end{aligned}
$$

Lean proves the first measure has mass one and verifies independence using `ProbabilityTheory.IndepFun`. Tonelli applies the fixed-mark result separately in each section. The [geometric version](../SLE/RandomMarkGeometry.lean) uses the bounded component of the complement of the translated trace on actual representatives. The [proof note](RandomMark.md) explains the area weighting, positive finite normalization and conditioning on Borel subregions of the window.

## Human review still needed

The highest-value independent checks are the chord orientation and capacity convention, the relation of this completion to the thesis curve space, and the identification of the extremal radius with the chart convention used in the paper. The [machine audit](Verification.txt) records proof dependencies. It cannot settle those reading questions or establish a priority claim.
