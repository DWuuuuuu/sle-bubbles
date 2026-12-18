# Exponential holding times and signed estimates

The two supplementary modules are separate Lake libraries in the same package. Use `lake build BubbleClock Brackets` after fetching the pinned dependencies. They do not add assumptions to `SLE.Ordinary`.

## A probability law from integer moments

Let $h=8/\kappa-1$ and $\lambda_n=(n+1)(n+h)/(h+1)$. For independent exponential variables $X_n$ of rates $\lambda_n$, put

$$
V=\inf_{N\ge0}\exp\left(-\sum_{n=0}^N X_n\right).
$$

[BubbleClock.pinned](../supplement/BubbleClock.lean#L22) recovers the probability, support and integer moment data at the pinned mark. [BubbleClock.clock_law](../supplement/BubbleClock.lean#L50) identifies the law of $V$ with that of the normalized radius. The exponential variables can live on an auxiliary probability space. Equality in law does not construct them from the curve.

[BubbleClock.joint](../supplement/BubbleClock.lean#L57) gives one such model for all roots and Borel windows before normalization. [BubbleClock.finite_window](../supplement/BubbleClock.lean#L69) proves independence on the ordered space under $0<Z_r(K)<\infty$. [BubbleClock.product_law](../supplement/BubbleClock.lean#L93) states the joint probability using any realization of these clocks. For the interpretation on parametrized loops with a bounded-component radius see [the compact-window theorem](../SLE/RandomMarkGeometry.lean) and the [sampling rule](RandomMark.md).

## A deterministic estimate with a measure parameter

[Brackets](../supplement/Brackets.lean) imports only Mathlib. For a finite set $A$ of distinct positive real numbers define

$$
w_A(r)=\prod_{k\in A\setminus\{r\}}\frac{k}{k-r},
\qquad R_A(v)=1-\sum_{r\in A}w_A(r)e^{rv}.
$$

For nonempty $A$, the Lagrange basis gives $R_A(0)=0$. Adding a rate $a>0$ outside $A$ gives
$\frac{d}{dv}(e^{-av}R_{A\cup\{a\}}(v))=-ae^{-av}R_A(v)$.
Induction gives $(-1)^{|A|}R_A(v)\ge0$ for $v\ge0$.

[Brackets.mixture_sign](../supplement/Brackets.lean#L107) integrates this inequality against any finite measure with finite exponential moments at the stated rates. The file proves the sign estimate and its integrated form. Identifying a convolution density, taking an infinite holding-time limit and simplifying the resulting coefficients are additional analytic steps.

## Try it

```lean
import BubbleClock
import Brackets

#check BubbleClock.product_law
#check BubbleClock.rate_conversion
#check Brackets.residual_sign
#check Brackets.mixture_sign
```

[Supplementary proof audit](Supplement.txt) · [Full construction and normalization conventions](Mathematics.md)
