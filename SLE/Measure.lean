module
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Tests on representatives of a metric quotient

Adapted from the path-test approximation in Stage 8. One needs continuity only
along points in the image, not an extension to the ambient completion. The
argument works with any measurable observation, even if it is not injective.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

namespace SLE

variable {X Y : Type*} [MetricSpace Y] {π : X → Y} {f : X → ℝ} {C : ℝ}

/-- Relative continuity at a represented point, tested against all representatives. -/
def RelativeTestAt (π : X → Y) (f : X → ℝ) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z, dist (π x) (π z) < δ → dist (f x) (f z) < ε

theorem RelativeTestAt.neg {x : X} (h : RelativeTestAt π f x) :
    RelativeTestAt π (fun t => -f t) x := by
  intro ε hε
  obtain ⟨δ,hd,hh⟩ := h ε hε
  exact ⟨δ,hd,fun z hz => by simpa only [dist_neg_neg] using hh z hz⟩

/-- Continuity of a test in the distance seen by the observation map.
In particular, two representatives with the same observation give the same value. -/
def RelativeTest (π : X → Y) (f : X → ℝ) : Prop :=
  ∀ x, RelativeTestAt π f x

theorem RelativeTest.eq_of_eq (h : RelativeTest π f) {x z : X} (e : π x = π z) :
    f x = f z := by
  by_contra hn
  obtain ⟨δ,hδ,hz⟩ := h x _ (dist_pos.mpr hn)
  exact (lt_irrefl _) (hz z (by simpa [e] using hδ))

theorem RelativeTest.neg (h : RelativeTest π f) : RelativeTest π (fun x => -f x) := by
  intro x ε hε
  obtain ⟨δ,hd,hh⟩ := h x ε hε
  exact ⟨δ,hd,fun z hz => by simpa only [dist_neg_neg] using hh z hz⟩

namespace RelativeTest

variable [Nonempty X]

private def envelope (π : X → Y) (f : X → ℝ) (n : ℕ) (y : Y) :=
  ⨅ x, f x + n * dist y (π x)

omit [Nonempty X] in
private theorem below (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (y : Y) (x : X) :
    -C ≤ f x + n * dist y (π x) :=
  (abs_le.mp (hC x)).1.trans (le_add_of_nonneg_right (by positivity))

omit [Nonempty X] in
private theorem upper (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (y : Y) (x : X) :
    envelope π f n y ≤ f x + n * dist y (π x) :=
  ciInf_le ⟨-C,by rintro _ ⟨w,rfl⟩; exact below hC _ _ w⟩ x

private theorem lip (π : X → Y) (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) :
    LipschitzWith (n:ℝ).toNNReal (envelope π f n) := by
  apply LipschitzWith.of_le_add_mul'
  intro y z
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro x
  linarith only [upper (π := π) hC n y x, mul_le_mul_of_nonneg_left
    (dist_triangle y z (π x)) (Nat.cast_nonneg (α := ℝ) n)]

private theorem bound (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (y : Y) :
    ‖min C (envelope π f n y)‖ ≤ C := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (neg_le_self ((norm_nonneg _).trans (hC x)))
    (le_ciInf (below hC n y)),min_le_left _ _⟩

private def approx (π : X → Y) (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) :
    BoundedContinuousFunction Y ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _
    (continuous_const.min (lip π hC n).continuous) C (bound hC n)

private theorem approx_le (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (x : X) :
    approx π hC n (π x) ≤ f x := by
  apply (min_le_right _ _).trans
  simpa only [dist_self,mul_zero,add_zero] using upper (π := π) hC n (π x) x

private theorem pointwise (hC : ∀ x, ‖f x‖ ≤ C) {x : X} (h : RelativeTestAt π f x) :
    Tendsto (fun n => approx π hC n (π x)) atTop (𝓝 (f x)) := by
  refine tendsto_order.mpr ⟨?_, fun _ hy => Eventually.of_forall fun n =>
    (approx_le hC n x).trans_lt hy⟩
  intro y hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  obtain ⟨δ,hd,near⟩ := h _ (sub_pos.mpr hz')
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually
    (eventually_ge_atTop (z+C))] with n hn
  apply hz.trans_le
  apply le_min (hz'.le.trans (abs_le.mp (hC x)).2)
  apply le_ciInf
  intro w
  by_cases hw : dist (π x) (π w) < δ
  · have ht := near w hw
    rw [Real.dist_eq, abs_lt] at ht
    exact (show z ≤ f w by linarith [ht.2]).trans (le_add_of_nonneg_right (by positivity))
  have hfar := hn.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hw) (Nat.cast_nonneg n))
  linarith only [hfar,(abs_le.mp (hC w)).1]

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
variable {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X}

private theorem lower (h : ∀ᵐ x ∂(ν : Measure X), RelativeTestAt π f x) (hm : Measurable π) (hf : Measurable f)
    (hC : ∀ x, ‖f x‖ ≤ C)
    (hw : Tendsto (fun i => (μ i).map π) l (𝓝 (ν.map π)))
    {b : ℝ} (hb : b < ∫ x, f x ∂(ν : Measure X)) :
    ∀ᶠ i in l, b < ∫ x, f x ∂(μ i : Measure X) := by
  have ht : Tendsto (fun n => ∫ x, approx π hC n (π x) ∂(ν : Measure X))
      atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((approx π hC n).continuous.measurable.comp hm).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => bound hC n (π x))
      (h.mono fun _ hx => pointwise hC hx)
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hb)).exists
  have ha := (approx π hC n).continuous.measurable
  have hh := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw (approx π hC n)
  simp only [FiniteMeasure.toMeasure_map, integral_map hm.aemeasurable ha.aestronglyMeasurable] at hh
  filter_upwards [hh.eventually (lt_mem_nhds hn)] with i hi
  exact hi.trans_le (integral_mono
    (Integrable.of_bound (ha.comp hm).aestronglyMeasurable C
      (Eventually.of_forall fun x => bound hC n (π x)))
    (Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC))
    (fun x => approx_le hC n x))

omit [Nonempty X] in
/-- Weak convergence of pushforwards to a represented limit tests against
every bounded measurable function continuous relative to the observation
at almost every point of the limit. No exceptional set is removed from
the approximating measures. -/
theorem integral_tendsto_ae (h : ∀ᵐ x ∂(ν : Measure X), RelativeTestAt π f x) (hm : Measurable π) (hf : Measurable f)
    (hC : ∀ x, ‖f x‖ ≤ C)
    (hw : Tendsto (fun i => (μ i).map π) l (𝓝 (ν.map π))) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  cases isEmpty_or_nonempty X with
  | inl hx =>
    have hz (m : Measure X) : ∫ x, f x ∂m = 0 := by rw [Subsingleton.elim m 0, integral_zero_measure]
    simp only [hz]
    exact tendsto_const_nhds
  | inr hx =>
    refine tendsto_order.mpr ⟨fun _ hb => lower h hm hf hC hw hb, fun b hb => ?_⟩
    have hn : -b < ∫ x, -f x ∂(ν : Measure X) := by rwa [integral_neg, neg_lt_neg_iff]
    filter_upwards [lower (h.mono fun _ hx => hx.neg) hm hf.neg (fun x => by simpa only [norm_neg] using hC x) hw hn]
      with i hi
    simpa only [integral_neg, neg_lt_neg_iff] using hi

omit [Nonempty X] in
/-- A bounded measurable test continuous relative to the observation everywhere. -/
theorem integral_tendsto (h : RelativeTest π f) (hm : Measurable π) (hf : Measurable f)
    (hC : ∀ x, ‖f x‖ ≤ C)
    (hw : Tendsto (fun i => (μ i).map π) l (𝓝 (ν.map π))) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
  integral_tendsto_ae (Eventually.of_forall h) hm hf hC hw

end RelativeTest
end SLE
