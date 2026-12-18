module
public import SLE.Measure
public import SLE.Curve
public import SLE.Internal.Endpoint

/-!
# From the weak limit on ordered curves to tests on arcs

An application of RelativeTest.integral_tendsto. The test need only be
defined on admissible arcs, which need not form a closed space.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real Thesis.Rooted Thesis.Radius
open scoped ENNReal NNReal

namespace SLE

export Thesis.Rooted (Arc ArcTest PlanarChords AtCut)

def observeArc (x : Arc) := quotientPath x.val

theorem observeArc_meas : Measurable observeArc :=
  quotient_lipschitz.continuous.measurable.comp measurable_subtypeVal

theorem relative_arc {f : Arc → ℝ} (hf : ArcTest f) : RelativeTest observeArc f := by
  intro p ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuous_iff.mp hf.1 p ε he
  refine ⟨δ,hd,fun q hq => ?_⟩
  unfold observeArc at hq
  rw [curve_distance] at hq
  obtain ⟨σ,hσ⟩ := exists_lt_of_ciInf_lt hq
  let z : Arc := ⟨q.val.comp σ.val.toContinuousMap,by
    change (q.val (σ.val 0)).im = 0 ∧ q.val (σ.val 1) = 0 ∧ _
    rw [σ.property.1,σ.property.2]
    exact ⟨q.property.1,q.property.2.1,fun t => q.property.2.2 (σ.val t)⟩⟩
  have heq : SameArc z q := ⟨σ.val,σ.property.1,σ.property.2,fun _ => rfl⟩
  have hw := h z (by rw [dist_comm]; exact hσ)
  rwa [hf.2.2 z q heq,dist_comm] at hw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → Arc} {g s : ℝ} {m : Measure Root}

def chordMeasures (g : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (p : ℝ → Ω → Arc)
    (s r : ℝ) : FiniteMeasure Arc :=
  ⟨ENNReal.ofReal (r ^ (-shape g)) • (P.restrict (beyond s (p r))).map (p r),
   ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

theorem map_chords {r : ℝ} (hp : Measurable (p r)) :
    (chordMeasures g P p s r).map observeArc = experiments g P p s r := by
  have he : observation (p r) ⁻¹' regionAbove s = beyond s (p r) := by
    ext w
    simp only [mem_preimage,regionAbove,mem_ofPred,observation,extent_eq,beyond,size]
  apply Subtype.ext
  change (ENNReal.ofReal (r ^ (-shape g)) • (P.restrict (beyond s (p r))).map (p r)).map observeArc =
    ENNReal.ofReal (r ^ (-shape g)) • (P.map (observation (p r))).restrict (regionAbove s)
  rw [Measure.map_smul _ observeArc_meas.aemeasurable,Measure.map_map observeArc_meas hp,
    Measure.restrict_map (observation_meas hp) (regionAbove_open _).measurableSet,he]
  rfl

/-- Reconstruct the scaled limit for a bounded invariant test solely from the
ordered weak limit and the chord family. No simplicity of the limit is used. -/
theorem test_limit (hw : WeakEndpoint g P p (ordered m))
    (hp : PlanarChords P B g p) (hs : 0 < s) : AtCut g P p s (m.restrict (above s)) := by
  obtain ⟨hfin,ht⟩ := hw s hs
  have hm : IsFiniteMeasure (m.restrict (above s)) := by
    have he := measure_lt_top ((ordered m).restrict (regionAbove s)) univ
    rw [ordered_restrict,Measure.map_apply forget_cont.measurable MeasurableSet.univ,
      preimage_univ] at he
    exact ⟨he⟩
  let ν : FiniteMeasure Arc := ⟨(m.restrict (above s)).map Subtype.val,inferInstance⟩
  have hn : ν.map observeArc = slice (ordered m) s hfin := by
    apply Subtype.ext
    change ((m.restrict (above s)).map Subtype.val).map observeArc =
      (ordered m).restrict (regionAbove s)
    rw [Measure.map_map observeArc_meas measurable_subtypeVal,ordered_restrict]
    rfl
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with r h h'
      exact ⟨h,h'⟩
  have hc : Tendsto (fun r => (chordMeasures g P p s r).map observeArc)
      (𝓝[>] (0:ℝ)) (𝓝 (ν.map observeArc)) := by
    rw [hn]
    exact ht.congr' (hr.mono fun r h => (map_chords (hp r h).measurable).symm)
  intro f hf
  obtain ⟨C,hC⟩ := hf.2.1
  have hu := (relative_arc hf).integral_tendsto observeArc_meas hf.1.measurable hC hc
  have hl : (∫ x, f x ∂(ν : Measure Arc)) = ∫ x, f x.val ∂m.restrict (above s) :=
    integral_map measurable_subtypeVal.aemeasurable hf.1.measurable.aestronglyMeasurable
  rw [hl] at hu
  apply hu.congr'
  filter_upwards [hr] with r h
  change (∫ x, f x ∂(ENNReal.ofReal (r ^ (-shape g)) •
    (P.restrict (beyond s (p r))).map (p r))) = _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg h.1.le _),
    integral_map (hp r h).measurable.aemeasurable hf.1.measurable.aestronglyMeasurable]
  rfl

end SLE
