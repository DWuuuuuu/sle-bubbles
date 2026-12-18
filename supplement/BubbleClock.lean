module
public import SLE.RandomMarkGeometry

/-!
# The exponential clock law of an area-marked SLE bubble

This supplement exposes the intermediate law used in the radius computation.
The independent clocks live on a separate probability space.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory ProbabilityTheory
open Thesis.Rooted Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open Thesis.Transience Thesis.Radius
open scoped ENNReal

namespace BubbleClock
variable {κ : ℝ} (B : SLE.Ordinary κ)

/-- Preserve the integer moment data on the way to the pinned law. -/
theorem pinned : LimitLaw (√κ) B.radiusLaw := by
  let ν := B.lift.restrict (above (1/2))
  have : IsFiniteMeasure ν := (B.bubble.limit _ (show (0:ℝ) < 1/2 by norm_num)).1
  have hj : ∀ᵐ p ∂ν, SimpleRoot p :=
    B.bubble.simple.filter_mono Measure.absolutelyContinuous_restrict.ae_le
  have hw : cond ν (winds loopOf) = cond B.lift encloses := by
    rw [← encloses_cond B.bubble.simple, enclosure_exact]
    exact SLE.condition_congr ν (enclosure_eq (hj.mono fun _ hp => loop_jordan hp)).symm
  have : IsProbabilityMeasure (cond ν (winds loopOf)) := hw.symm ▸ B.conditioned
  have : IsProbabilityMeasure (weighted ν loopOf) := by
    constructor
    rw [weighted,Measure.map_apply random_root.trace MeasurableSet.univ,preimage_univ,measure_univ]
  have he : (weighted ν loopOf).map cr = B.radiusLaw := by
    change _ = (cond (B.law 0) (SLE.E Complex.I)).map (SLE.normalizedRadius Complex.I)
    rw [B.normalizedRadius_law_lift 0 (q := Complex.I) (by simp),weighted,hw,
      Measure.map_map cr_continuous.measurable random_root.trace]
    congr 1
    ext p
    simp [traces,radius_exact,factor_two]
  rw [← he]
  have := (Thesis.Bridge.canonical.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨D, hd⟩ := chordal_loops Thesis.Bridge.canonical B.driver_pos B.driver_lt
    B.source.closed.data
  exact limit_law (E := fun r => (D r).chain r) B.driver_pos B.driver_lt
    (hd.mono fun _ hh => hh.flow.chord)
    (conditional_limit B.driver_pos B.driver_lt hd random_root B.bubble.endpoint.coalesces)

/-- The independent exponential construction gives the exact pinned radius law. -/
theorem clock_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hc : Clocks (√κ) μ X) : μ.map (model X) = B.radiusLaw := by
  have hl := pinned B
  have := hl.prob
  exact hc.identify B.driver_pos B.driver_lt hl.support hl.moments

/-- The same law simultaneously for all measurable windows, before normalization. -/
theorem joint :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ X : ℕ → Ω → ℝ,
    IsProbabilityMeasure μ ∧ Clocks (√κ) μ X ∧
    ∀ (r : ℝ) (K : Set ℂ), MeasurableSet K → K ⊆ upper →
      (B.areaMarked r K).map (fun p => (p.1, SLE.randomRadius p)) =
        (SLE.normalization κ • SLE.weightedMarks κ r K).prod (μ.map (model X)) := by
  obtain ⟨Ω, m, μ, X, hp, hc⟩ := clocks_exist B.driver_pos B.driver_lt
  refine ⟨Ω, m, μ, X, hp, hc, ?_⟩
  intro r K hK hu
  rw [clock_law B hc, B.areaMarked_map r hK hu]

/-- A Borel window need not be compact. Finite, positive mark mass suffices. -/
theorem finite_window (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K) (hu : K ⊆ upper)
    (hp : 0 < SLE.markMass κ r K) (hf : SLE.markMass κ r K < ∞) :
    IsProbabilityMeasure (B.randomMarked r K) ∧
    IndepFun Prod.fst SLE.randomRadius (B.randomMarked r K) ∧
    (B.randomMarked r K).map SLE.randomRadius = B.radiusLaw := by
  have hw : IsProbabilityMeasure (SLE.markLaw κ r K) := by
    constructor
    rw [SLE.markLaw_apply _ _ _ MeasurableSet.univ, univ_inter, ENNReal.inv_mul_cancel hp.ne' hf.ne]
  have hν : IsProbabilityMeasure (B.randomMarked r K) := by
    apply cond_isProbabilityMeasure_of_finite
    · rw [B.areaMarked_mass r hK hu]
      exact (ENNReal.mul_pos B.normalization_bounds.1.ne' hp.ne').ne'
    · rw [B.areaMarked_mass r hK hu]
      exact (ENNReal.mul_lt_top B.normalization_bounds.2 hf).ne
  have := B.radiusLaw_probability
  have he : (B.randomMarked r K).map SLE.randomRadius = B.radiusLaw := by
    rw [← Measure.snd_map_prodMk measurable_fst SLE.randomRadius_meas,
      B.randomMarked_map r hK hu, Measure.snd_prod]
  refine ⟨hν, ?_, he⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    SLE.randomRadius_meas.aemeasurable, B.randomMarked_mark r hK hu, he]
  exact B.randomMarked_map r hK hu

/-- The distribution can be sampled using any realization of the independent clocks. -/
theorem product_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hc : Clocks (√κ) μ X) (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K) (hu : K ⊆ upper)
    (hp : 0 < SLE.markMass κ r K) (hf : SLE.markMass κ r K < ∞) :
    IsProbabilityMeasure (B.randomMarked r K) ∧
    (B.randomMarked r K).map (fun p => (p.1, SLE.randomRadius p)) =
      (SLE.markLaw κ r K).prod (μ.map (model X)) := by
  refine ⟨(finite_window B r hK hu hp hf).1, ?_⟩
  rw [clock_law B hc, B.randomMarked_map r hK hu]

/-- Comparing the zero-indexed clock to the holding rate at lineage count n + 1. -/
theorem rate_conversion (hk : 0 < κ) (n : ℕ) :
    Thesis.Radius.rate (√κ) n = (κ/4) * (((n : ℝ) + 1) * (n + (8/κ - 1)) / 2) := by
  rw [Thesis.Radius.rate, shape, sq_sqrt hk.le]
  ring

end BubbleClock
