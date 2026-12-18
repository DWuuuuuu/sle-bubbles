module
public import SLE.Measure

/-! # Restrict weak convergence to a continuity set -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology

namespace SLE

/-- Finite weak convergence survives restriction if the limit gives no
mass to the boundary. No assumptions on the boundaries under the
approximating measures are needed. -/
theorem tendsto_restrict_of_null_frontier {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι}
    {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X}
    (hw : Tendsto μ l (𝓝 ν)) {s : Set X} (hs : MeasurableSet s)
    (hn : (ν : Measure X) (frontier s) = 0) :
    Tendsto (fun i => (μ i).restrict s) l (𝓝 (ν.restrict s)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hi : ∀ m : FiniteMeasure X, m.map id = m := by
    intro m
    apply Subtype.ext
    exact Measure.map_id
  have hw' : Tendsto (fun i => (μ i).map id) l (𝓝 (ν.map id)) := by
    simpa only [hi] using hw
  have hc : ∀ᵐ x ∂(ν : Measure X), RelativeTestAt id (s.indicator F) x := by
    have ha : ∀ᵐ x ∂(ν : Measure X), x ∉ frontier s := by simpa [ae_iff] using hn
    filter_upwards [ha] with x hx
    have ht : ContinuousAt (s.indicator F) x := F.continuous.continuousOn.continuousAt_indicator hx
    intro ε he
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp ht ε he
    exact ⟨δ,hδ,fun z hz => (dist_comm _ _).trans_lt (h ((dist_comm _ _).trans_lt hz))⟩
  have hb : ∀ x, ‖s.indicator F x‖ ≤ ‖F‖ := by
    intro x
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
      exact F.norm_coe_le_norm x
    rw [indicator_of_notMem h,norm_zero]
    exact norm_nonneg _
  simpa only [FiniteMeasure.restrict_measure_eq,integral_indicator hs] using
    RelativeTest.integral_tendsto_ae hc measurable_id (F.continuous.measurable.indicator hs) hb hw'

end SLE
