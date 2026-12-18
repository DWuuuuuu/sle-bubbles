# Independence of the normalized radius and an area mark

## The sampling rule

Take ordinary SLE with $0<\kappa<4$ and $\rho=0$, a real boundary root $r$ and a compact set $K\subset\mathbb H$ with positive planar Lebesgue area. Write $m_r$ for the ordered bubble measure, $E(q)$ for enclosure of $q$, and $D_\eta(q)$ for the bounded component containing $q$. Put

$$
h=8/\kappa-1,\qquad k_r(q)=\frac{\operatorname{Im}q}{|q-r|^2},
\qquad Z_r(K)=\int_K k_r(q)^h\,d^2q .
$$

The sampling space consists of pairs $(q,\eta)$. The probability measure is

$$
P_{r,K}(dq,d\eta)=\frac{\mathbf 1_K(q)\mathbf 1_{E(q)}(\eta)}
  {c_* Z_r(K)}\,d^2q\,m_r(d\eta),
\qquad c_*=m_0(E(i)).
$$

[RandomMark.lean](../SLE/RandomMark.lean) defines `Ordinary.areaMarked` by restricting the product measure. `Ordinary.randomMarked` divides that measure by its own total mass. The normalizing constant, the marginals and independence are conclusions of the proof.

Define the mark $Q(q,\eta)=q$ and
$$
U(q,\eta)=\frac{\operatorname{Rad}(D_\eta(q),q)}{2\operatorname{Im}q}.
$$
Then **$Q$ and $U$ are independent**, with joint law

$$
(Q,U)_*P_{r,K}=\underbrace{\frac{\mathbf1_K(q)k_r(q)^h}{Z_r(K)}\,d^2q}_{\text{mark law}}
  \otimes \underbrace{(U(i,\cdot))_*m_0(\cdot\mid E(i))}_{\nu_\kappa}.
$$

Here $Q$ denotes the projection onto the mark. The background charge in the Gamma identity is a separate quantity, `SLE.Q`.

```lean
import SLE.RandomMarkGeometry
open SLE

#check random_mark
#check Ordinary.randomMarked_indep
#check Ordinary.randomMarked_map
#check Ordinary.randomMarked_radius_cond
#check Ordinary.randomMarkedLift_geometry
#check Ordinary.interiorRatio_indep
```

`random_mark` constructs one realization for all roots and windows from the two strict bounds on $\kappa$. The methods on `Ordinary` work for any realization. [Printed statements](Statements.txt) and [verification results](Verification.txt) accompany the sources.

## Why the sampling rule matters

The projection onto loops has density
$$
\frac{\operatorname{area}(K\cap D_\eta)}{c_* Z_r(K)}
$$
with respect to $m_r$, where $D_\eta$ is the interior on a simple loop. The density follows by integrating the enclosure indicator over $q$ first. See `areaMarked_curve` and `randomMarked_curve`. Thus loops enclosing more of $K$ receive more weight. Picking a loop using a separate probability distribution and then a uniform point inside that loop defines a different experiment in general. In [Section 5](Mathematics.md) an inverse-area factor recovers the original bubble measure. Here we keep the area weighting.

The mark marginal has no atoms by `randomMarked_no_mark_atoms`. In particular, the event that an area mark equals $i$ has probability zero. The reference probability $\nu_\kappa$ comes from conditioning the **bubble** to enclose the fixed mark $i$.

## Proof and checks

1. **Joint measurability.** The enclosure relation is open in curve-first coordinates. `enclosedPairs_meas` uses the coordinate swap. `randomRadius_meas` uses the jointly measurable radius from [OrderedRadius.lean](../SLE/OrderedRadius.lean). Measurability separately for fixed marks would be insufficient for this argument.
2. **Section laws.** For each $q\in K$, $m_r(E(q))=c_*k_r(q)^h$ is positive and finite. By the [moving-mark result](MovingMark.md), $U(q,\cdot)$ under $m_r(\cdot\mid E(q))$ has law $\nu_\kappa$. The exceptional set in the pole-avoidance proof can depend on $q$.
3. **Tonelli.** For any Borel $T\subset\mathbb C\times\mathbb R$, put $T_q=\{u:(q,u)\in T\}$. The unnormalized mass of $(Q,U)\in T$ is
   $$
   \int_K m_r\big(E(q)\cap\{U(q,\cdot)\in T_q\}\big)\,d^2q
      =c_*\int_K k_r(q)^h\,\nu_\kappa(T_q)\,d^2q .
   $$
   The [general lemma](../SLE/MarkedProduct.lean) `map_restrict_prod_of_cond` proves this for a measurable relation and a measurable observable on abstract spaces. It requires the section conditions only almost everywhere in the first coordinate. No common full-measure set of curves across all marks is used.
4. **Normalization.** Taking $T$ to be the whole space gives total mass $c_*Z_r(K)$. Continuity and positivity of $k_r^h$ on the compact window, finite area and positive area give $0<Z_r(K)<\infty$. The factor $c_*$ cancels. `randomMarked_map` gives the product identity, `randomMarked_mark` and `randomMarked_radius` identify its projections, and `randomMarked_indep` applies Mathlib's characterization of `IndepFun`. The algebraic measure identities also make sense on general Borel windows. The probability claims here require the stated bounds.
5. **Geometry on representatives.** [RandomMarkGeometry.lean](../SLE/RandomMarkGeometry.lean) starts with area times the representative measure and conditions on enclosure after translation. `randomMarkedLift_map` recovers the ordered probability. Almost surely the path is simple, the point misses its trace and the component of the complement containing it is bounded. `interiorRatio` uses this planar component directly. The proof identifies it almost surely with the measurable ordered observable, derives almost-everywhere measurability and transfers independence. [The chart comparison](../SLE/Chart.lean) proves agreement with any supplied pointed holomorphic bijection from the unit disk and derives holomorphicity of its inverse. Existence of the chart is a separate hypothesis in the converse.
6. **Consequences.** Restricting to $Q\in A$ for any Borel $A$ with $\operatorname{area}(A\cap K)>0$ preserves the entire radius distribution. The normalized radius lies in $(0,1]$ almost surely and has the [same Gamma formula](Mathematics.md) with both divergent endpoints. In `randomMarked_radius_nonconstant`, divergence at the lower endpoint rules out an almost surely constant radius. Any constant would give a finite integral on a probability space.

## Worked tests

The [Lean tests](../Tests/RandomMark.lean) include a closed unit disk centered at $5+4i$ with root $2$. Its height ranges from $3$ to $5$ and its area is positive.

| Test | Verified consequence |
| --- | --- |
| $\kappa=2$ | Both the ordered and representative laws are probabilities, each with the claimed independence. |
| Select the concentric open disk of radius $1/2$ | For $\kappa=2$, the conditional expectation of $U^{1/4}$ is still $1/2$. |
| $\kappa=8/3$ at the center | $k_2(5+4i)^2=16/625$ while $m_2(E(5+4i))=4/625$. |
| Singleton window | Its area-marked measure is zero. Normalization cannot give a probability. |
| Both moment endpoints | For every admissible $\kappa$, each endpoint gives $+\infty$. |

A [separate package](../examples/consumer/Profile/Random.lean) proves for every real $t$ and Borel $A$, including null events,

$$
P_{r,K}\{Q\in A,\ \operatorname{Rad}(D_\eta(Q),Q)\le 2\operatorname{Im}(Q)t\}
=\frac{Z_r(A\cap K)}{Z_r(K)}
  m_0\{\operatorname{Rad}(D_\eta(i),i)\le 2t\mid E(i)\}.
$$

The threshold on the left varies with the height of the mark. No independence of the raw radius or of the full loop from the mark is asserted.

The [source comparison](Comparison.txt) covers 42 selected outputs from the thesis. The additional theorems are checked by the [project audit](Verification.txt) and the [consumer build](Downstream.txt).

This local formalization is a consequence of the fixed-mark law and the enclosure formula. Mathematical priority and independent review of the underlying SLE model remain open.
