module
public import SLE.Curve
public import SLE.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Continuous tests that do not depend on the speed of traversal -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace SLE

/-- Align a nearby representative with the reference path by a clock.
The infimum defining the distance need not be attained. -/
theorem relative_of_invariant {f : Plane → ℝ} (hf : Continuous f)
    (hinv : ∀ p : Plane, ∀ σ : Clock, f (p.comp σ.val.toContinuousMap) = f p) :
    RelativeTest quotientPath f := by
  intro p ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuous_iff.mp hf p ε he
  refine ⟨δ,hd,fun q hq => ?_⟩
  rw [curve_distance] at hq
  obtain ⟨σ,hσ⟩ := exists_lt_of_ciInf_lt hq
  have hw := h (q.comp σ.val.toContinuousMap) (by rw [dist_comm]; exact hσ)
  rwa [hinv q σ,dist_comm] at hw

/-- A bounded continuous invariant path test can be used directly with a
weak limit on ordered curves, provided the limit has a representative law. -/
theorem integral_tendsto_of_invariant {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure Plane} {ν : FiniteMeasure Plane} {f : Plane → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C)
    (hinv : ∀ p : Plane, ∀ σ : Clock, f (p.comp σ.val.toContinuousMap) = f p)
    (hw : Tendsto (fun i => (μ i).map quotientPath) l (𝓝 (ν.map quotientPath))) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure Plane)) l
      (𝓝 (∫ x, f x ∂(ν : Measure Plane))) :=
  (relative_of_invariant hf hinv).integral_tendsto quotient_lipschitz.continuous.measurable
    hf.measurable hC hw

end SLE
