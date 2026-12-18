# The normalized radius at a moving mark

**Local proof note · ordinary SLE · $0<\kappa<4$, $\rho=0$**

[Main theorem](../SLE/MovingMark.lean) · [Geometric definitions](../SLE/OrderedRadius.lean) · [Printed theorem types](Statements.txt) · [Downstream example](../examples/consumer/Profile/Moving.lean)

## Statement

Write $m_r$ for the ordered bubble measure rooted at $r\in\mathbb R$. For a fixed $q\in\mathbb H$, let $P_{r,q}=m_r(\cdot\mid E(q))$ be its restriction to loops enclosing $q$, divided by the enclosure mass. Write $D_\eta(q)$ for the component of $\mathbb H\setminus\operatorname{tr}(\eta)$ containing $q$. Define

$$
R_q(\eta)=\frac{\operatorname{Rad}(D_\eta(q),q)}
                 {\operatorname{Rad}(\mathbb H,q)}
         =\frac{\operatorname{Rad}(D_\eta(q),q)}{2\,\operatorname{Im}q}.
$$

For every such $r,q$ the following is an equality of probability measures on the real line.

$$
(R_q)_*P_{r,q}=(R_i)_*P_{0,i}.
$$

In particular, every Borel test on the radius has the same distribution. The fixed-mark statement allows the exceptional set of loops to vary with $q$.

```lean
import SLE.MovingMark
open SLE

#check moving_mark
#check Ordinary.normalizedRadius_law
#check Ordinary.normalizedRadius_law_lift
#check Ordinary.radius_at_two_marks
#check Ordinary.marked_moment
```

`moving_mark` constructs a single realization from the two strict inequalities on $\kappa$. For an existing `B : Ordinary κ`, use `B.normalizedRadius_law r hq`. The variant `radius_at_two_marks` allows different realizations at the same $\kappa$, different real roots and two arbitrary interior points. `radius_distribution_probability` verifies total mass one for the pushed-forward measure.

## Proof

**1. Define the observable on ordered curves.** [OrderedRadius](../SLE/OrderedRadius.lean) closes the incidence relation of genuine paths in the product of the completed curve space and the complex plane. For a point off a given compact path, the clearance is positive. A path close enough in the oriented Fréchet distance misses a neighborhood of that point, by aligning its clock. Thus `curveTrace_eq` recovers the exact path image on representatives. The graph of the complement in the upper half-plane is open.

**2. Prove joint measurability.** [DomainRadius](../SLE/DomainRadius.lean) uses the supremum of $|f'(0)|$ over holomorphic disks $f$ centered at the mark. The disk image is connected, so selecting the marked component leaves the supremum unchanged. To preserve a strict lower bound $t<|f'(0)|$, choose $0<s<1$ close enough to one to retain $t<s|f'(0)|$. The image of the closed disk of radius $s$ is compact. The tube lemma for the open graph permits the same shrunken disk translated by $q'-q$ at nearby curves and nearby centers $q'$. This proves lower semicontinuity of the raw radius. The normalized radius is jointly measurable.

The Cayley transform and Schwarz lemma give the upper bound $2\operatorname{Im}q$. An explicit affine change of the inverse Cayley chart attains the bound in $\mathbb H$. A small disk around any admissible center gives positivity. On the conditioned law $0<R_q\le1$ almost surely. The extension at points on the trace or outside $\mathbb H$ is zero.

For an enclosing simple representative, every point of the bounded planar component has the same complementary component as $q$. Hence each such point is inside the loop. The existing winding argument puts all of them in $\mathbb H$. This proves equality with the planar bounded component in `enclosed_component`. The almost-sure radius ratio on the conditioned representatives is `geometric_lift_ae`.

**3. Transport both the domain and the radius.** In coordinates relative to the root put $z=q-r$, $a=\operatorname{Im}z/|z|^2$, $b=-\operatorname{Re}z/|z|^2$ and $T(v)=av/(1+bv)$. The absolute-coordinate chart is $w\mapsto T(w-r)$. It takes $r$ to zero and $q$ to $i$. [RadiusTransport](../SLE/RadiusTransport.lean) proves

$$
T'(v)=\frac{a}{(1+bv)^2},\qquad
|T'(v)|\operatorname{Im}v=\operatorname{Im}T(v),\qquad
T^{-1}(w)=\frac{(1/a)w}{1-(b/a)w}.
$$

In particular $|T'(z)|=1/\operatorname{Im}q$. Away from the real pole the two maps carry the slit domains and marked components onto each other. Composition of each admissible disk with $T$ gives one radius inequality. The inverse gives the other one. The height identity cancels the derivative after normalization. Translation of the real root preserves height. `normalizedRadius_pin` combines the two calculations on a representative missing the pole.

**4. Pass to probability laws.** [Mark](../SLE/Mark.lean) supplies a common probability on rooted representatives. Translation pushes it to $P_{r,q}$. Pinning pushes it to $P_{0,i}$ by covariance and cancellation of the finite positive mass factor. For each fixed mark, the thesis pole-avoidance theorem holds under the original lift and persists under conditioning by absolute continuity. The two radius observations therefore agree almost surely on this common space. Composing pushforwards proves the identity in law directly. No moment-determinacy argument is needed.

**5. Recover the original formula.** [MovingMark](../SLE/MovingMark.lean) identifies the conditioned pushforward under forgetting speed and proves that the observable at $i$ is exactly `planarRadius / 2` on every rooted representative. Thus the [Gamma identity](Mathematics.md) holds at every fixed $q$ with the original open interval and the same two divergent endpoints. The proof transfers all real exponents at once through equality in law.

## Checks that can catch normalization errors

| Check | Expected result |
| --- | --- |
| Interior center with only the boundary root removed | $R_q=1$ |
| Mark on the trace | The extension gives $0$ |
| Vertical point $q=r+iy$ | The absolute chart is $(w-r)/y$ |
| Root $2$ and $q=5+4i$ | The derivative norm at the mark is $1/4$ and the uncut radius is $8$ |
| Relative point $3+4i$ | The real pole $25/3$ violates the pointwise clearance hypothesis |
| $\kappa=2$ at an arbitrary interior point | $\mathbb E[R_q^{1/4}]=1/2$ |

The [regression suite](../Tests/MovingMark.lean) checks these statements and both divergence endpoints. In a [separate Lake package](../examples/consumer/Profile/Moving.lean), `original_threshold` compares the probability of an unnormalized radius at most $8t$ at $5+4i$ with that of an unnormalized radius at most $2t$ at $i$, for every real $t$.

## Scope of the verification

The formal radius is defined through holomorphic disks. [The chart comparison](../SLE/Chart.lean) proves agreement with any supplied pointed holomorphic bijection from the unit disk and derives holomorphicity of its inverse. Existence of the chart is a separate hypothesis in the converse. The moving-mark proof itself requires no selection of a Riemann map. The [random-mark theorem](RandomMark.md) integrates the fixed-mark identity against area on a compact window and proves independence for the resulting joint probability. The kernel checks do not establish mathematical priority or replace a specialist's review of the underlying SLE model.
