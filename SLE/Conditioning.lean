module
public import Mathlib.Probability.ConditionalProbability

/-! # Conditioning under a pushforward and a positive change of mass -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SLE

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_condition (μ : Measure X) {f : X → Y} (hf : Measurable f)
    {s : Set Y} (hs : MeasurableSet s) :
    (cond μ (f ⁻¹' s)).map f = cond (μ.map f) s := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_smul _ hf.aemeasurable,Measure.map_apply hf hs,Measure.restrict_map hf hs]

theorem condition_scale (μ : Measure X) (s : Set X) {c : ℝ≥0∞}
    (hp : 0 < c) (hf : c < ∞) : cond (c • μ) s = cond μ s := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,smul_apply,smul_eq_mul,Measure.restrict_smul,smul_smul,
    ENNReal.mul_inv (.inl hp.ne') (.inl hf.ne),mul_comm c⁻¹,
    ENNReal.inv_mul_cancel_right hp.ne' hf.ne]

theorem condition_congr (μ : Measure X) {s t : Set X} (he : s =ᵐ[μ] t) :
    cond μ s = cond μ t := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr he,Measure.restrict_congr_set he]

end SLE
