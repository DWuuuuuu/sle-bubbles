module
public import SLE.Bubble
public import SLE.Conditioning

/-!
# Transport of the conditioned ordered law for a fixed interior mark
Both ordered laws are observations of the same measure on representatives.
We use the thesis's measurable extension at the pole, then discharge the
exception separately for each fixed mark.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Thesis.Rooted Thesis.Enclosure
open scoped ENNReal

namespace SLE

/-- Shift a representative based at zero to a real root. -/
def translated (r : ℝ) : Root → Curve := shift r ∘ forgetSpeed

/-- Apply the real Möbius map on coordinates relative to the root. -/
def pinnedAt (r : ℝ) (q : ℂ) (x : Root) : Curve :=
  let z := q - (r:ℂ)
  observed (weight 0 z) (-z.re / ‖z‖^2) x.val.val

theorem translated_meas (r : ℝ) : Measurable (translated r) :=
  (shift_cont r).measurable.comp forget_cont.measurable

theorem pinnedAt_meas (r : ℝ) (q : ℂ) : Measurable (pinnedAt r q) := image_meas _ _

namespace Ordinary

variable {κ : ℝ} (B : Ordinary κ)

/-- Condition on enclosing q after translating to root r. -/
def marked (r : ℝ) (q : ℂ) := cond B.lift (translated r ⁻¹' E q)

theorem marked_translate (r : ℝ) (q : ℂ) :
    (B.marked r q).map (translated r) = cond (B.law r) (E q) := by
  rw [marked,map_condition B.lift (translated_meas r) (E_open _).measurableSet,law,law_map]
  rfl

theorem marked_probability (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    IsProbabilityMeasure (B.marked r q) := by
  have h := B.enclosure_probability r hq
  rw [← B.marked_translate] at h
  refine ⟨?_⟩
  have ht := h.measure_univ
  rwa [Measure.map_apply (translated_meas r) MeasurableSet.univ,preimage_univ] at ht

/-- Equality of events holds almost everywhere, without a uniform
exceptional set over all interior points. -/
theorem mark_event (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    translated r ⁻¹' E q =ᵐ[B.lift] pinnedAt r q ⁻¹' E Complex.I := by
  let z := q - (r:ℂ)
  have hz : 0 < z.im := by simpa [z] using hq
  let a := weight 0 z
  let b := -z.re / ‖z‖^2
  have ha : 0 < a := weight_pos _ hz
  filter_upwards [clear_ae B.driver_pos B.driver_lt B.source B.bubble b] with x hx
  have hc : transform a b x.val.val 0 = transform a b x.val.val 1 := by
    rw [transform_eval _ hx,transform_eval _ hx,closed_root x]
  change shift r (quotientPath x.val.val) ∈ E q ↔
    quotientPath (transform a b x.val.val) ∈ E Complex.I
  rw [shifted_event r (closed_root x), E_iff hc,E_iff (closed_root x)]
  have he := turn_transform ha hx (closed_root x) (fun t => (x.val.property.2.2 t).1) hz
  rw [show twist a b z = Complex.I from to_i hz] at he
  exact he.symm

/-- On the conditioned law the covariance factor cancels exactly. -/
theorem marked_pin (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    (B.marked r q).map (pinnedAt r q) = cond (B.law 0) (E Complex.I) := by
  let z := q - (r:ℂ)
  have hz : 0 < z.im := by simpa [z] using hq
  let a := weight 0 z
  let b := -z.re / ‖z‖^2
  have ha : 0 < a := weight_pos _ hz
  rw [marked,condition_congr _ (B.mark_event r hq),
    map_condition _ (pinnedAt_meas r q) (E_open _).measurableSet,B.law_zero]
  change cond (imageLaw a b B.lift) (E Complex.I) = _
  rw [covariance B.driver_pos B.driver_lt B.source B.bubble ha b]
  exact condition_scale _ _ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _))
    ENNReal.ofReal_lt_top

end Ordinary
end SLE
