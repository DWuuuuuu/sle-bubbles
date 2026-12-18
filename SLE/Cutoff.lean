module
public import SLE.Bubble
public import SLE.Restriction
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Changing the endpoint cutoff
A continuous homogeneous observable bounded above by a constant
multiple of extent gives the same limiting measure on its own strict
cuts. The law on each cut retains the endpoint-separation normalization.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Real Thesis.Rooted Thesis.Boundary
open Thesis.Enclosure (transform transform_eval twist den Clear imageLaw image_meas covariance)
open scoped ENNReal Pointwise

namespace SLE

/-- Positive dilations suffice. This condition is needed only on genuine paths. -/
def DegreeOne (G : Curve → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ p : Plane,
    G (quotientPath ((a:ℂ) • p)) = a * G (quotientPath p)

theorem diameter_degreeOne : DegreeOne diameter := by
  intro a ha p
  rw [diameter_eq,diameter_eq,pathDiameter,pathDiameter]
  change Metric.diam (range fun t => (a:ℂ) • p t) = _
  rw [range_smul,diam_smul₀,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]

theorem extent_degreeOne : DegreeOne extent := by
  intro a ha p
  rw [extent_eq,extent_eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]

private theorem dilation (a : ℝ) (p : Plane) : transform a 0 p = (a:ℂ) • p := by
  have hc : Clear 0 p := by simp [Clear,den]
  ext1 t
  rw [transform_eval _ hc]
  simp [twist,den]

namespace Ordinary

variable {κ : ℝ} (B : Ordinary κ) {G : Curve → ℝ}

/-- Pushforward homogeneity derived from the established covariance
of the bubble measure with zero Möbius denominator parameter. -/
theorem gauge_scale (hm : Measurable G) (hg : DegreeOne G) {a : ℝ} (ha : 0 < a)
    {S : Set ℝ} (hS : MeasurableSet S) :
    B.law 0 {x | a * G x ∈ S} =
      ENNReal.ofReal (a ^ (8/κ - 1)) * B.law 0 (G ⁻¹' S) := by
  have he := congrArg (fun ν : Measure Curve => ν (G ⁻¹' S))
    (covariance B.driver_pos B.driver_lt B.source B.bubble ha 0)
  rw [imageLaw,Measure.map_apply (image_meas _ _) (hm hS),smul_apply,smul_eq_mul,B.shape_eq] at he
  have hma : MeasurableSet {x | a * G x ∈ S} := (measurable_const.mul hm) hS
  rw [B.law_zero,← he,ordered,Measure.map_apply forget_cont.measurable hma]
  congr 1
  ext x
  simp only [mem_preimage,mem_ofPred_eq,Thesis.Enclosure.observed,dilation,hg a ha,forgetSpeed]

/-- Positive levels have zero mass. Scaling an atom to each positive
level would contradict countability of the levels of positive mass. -/
theorem gauge_no_atoms (hm : Measurable G) (hg : DegreeOne G) {s : ℝ} (hs : 0 < s) :
    B.law 0 {x | G x = s} = 0 := by
  have := B.sigmaFinite 0
  have hn := (Measure.countable_meas_level_set_pos (μ := B.law 0) hm).measure_zero volume
  by_contra h
  have sub : Ioi (0:ℝ) ⊆ {t | 0 < B.law 0 {x | G x = t}} := by
    intro t ht
    have ht' : 0 < t := ht
    have ha := div_pos hs ht'
    have he := B.gauge_scale hm hg ha (measurableSet_singleton s)
    have heq : {x | (s/t) * G x ∈ ({s} : Set ℝ)} = {x | G x = t} := by
      ext x
      simp only [mem_ofPred_eq,mem_singleton_iff]
      constructor
      · intro hx
        exact mul_left_cancel₀ ha.ne' (hx.trans (div_mul_cancel₀ s ht'.ne').symm)
      intro hx
      rw [hx,div_mul_cancel₀ _ ht'.ne']
    rw [heq] at he
    change 0 < B.law 0 {x | G x = t}
    rw [he]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos ha _)).ne' h
  have hz := measure_mono_null sub hn
  rw [Real.volume_Ioi] at hz
  exact ENNReal.top_ne_zero hz

/-- The normalization constant depends on G. The power of s does not. -/
theorem gauge_tail (hm : Measurable G) (hg : DegreeOne G) {s : ℝ} (hs : 0 < s) :
    B.law 0 {x | s < G x} =
      ENNReal.ofReal (s ^ (-(8/κ-1))) * B.law 0 {x | 1 < G x} := by
  have he := B.gauge_scale hm hg (inv_pos.mpr hs) (measurableSet_Ioi (a := (1:ℝ)))
  have hset : {x | s⁻¹ * G x ∈ Ioi (1:ℝ)} = {x | s < G x} := by
    ext x
    simp [inv_mul_eq_div,one_lt_div hs]
  rw [hset,Real.inv_rpow hs.le,← Real.rpow_neg hs.le] at he
  exact he

/-- Rescaled chord law with the actual strict G-cut. -/
def gaugeChords (G : Curve → ℝ) (s ε : ℝ) : FiniteMeasure Curve :=
  ⟨ENNReal.ofReal (ε ^ (-(8/κ-1))) •
    (pathLaw.map (observation (B.chords ε))).restrict {x | s < G x},
    ⟨by rw [smul_apply,smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

/-- Change the cutoff without renormalizing the chord experiment or
the limiting law. A single uniform upper bound suffices. -/
theorem gauge_endpoint (hc : Continuous G) (hg : DegreeOne G)
    {C : ℝ} (hC : 0 < C) (hb : ∀ x, G x ≤ C * extent x) {s : ℝ} (hs : 0 < s) :
    ∃ ν : FiniteMeasure Curve, (ν : Measure Curve) = (B.law 0).restrict {x | s < G x} ∧
      Tendsto (B.gaugeChords G s) (𝓝[>] (0:ℝ)) (𝓝 ν) := by
  let A := {x | s < G x}
  have hA : MeasurableSet A := (isOpen_lt continuous_const hc).measurableSet
  have sub : A ⊆ regionAbove (s/C) := by
    intro x hx
    exact (div_lt_iff₀' hC).mpr (lt_of_lt_of_le hx (hb x))
  obtain ⟨hf,hw⟩ := B.weakEndpoint (s/C) (div_pos hs hC)
  let m := slice (B.law 0) (s/C) hf
  have hn : (m : Measure Curve) (frontier A) = 0 := by
    have hsub : frontier A ⊆ {x | G x = s} :=
      fun x hx => (show s = G x from frontier_lt_subset_eq continuous_const hc hx).symm
    apply measure_mono_null hsub
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
      (B.gauge_no_atoms hc.measurable hg hs))
  refine ⟨m.restrict A,Measure.restrict_restrict_of_subset sub,?_⟩
  apply (tendsto_restrict_of_null_frontier hw hA hn).congr
  intro ε
  apply Subtype.ext
  change (ENNReal.ofReal (ε ^ (-Thesis.Radius.shape (√κ))) •
    (pathLaw.map (observation (B.chords ε))).restrict (regionAbove (s/C))).restrict A = _
  rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset sub,B.shape_eq]
  rfl

theorem diameter_endpoint {s : ℝ} (hs : 0 < s) :
    ∃ ν : FiniteMeasure Curve, (ν : Measure Curve) = (B.law 0).restrict {x | s < diameter x} ∧
      Tendsto (B.gaugeChords diameter s) (𝓝[>] (0:ℝ)) (𝓝 ν) :=
  B.gauge_endpoint diameter_lipschitz.continuous diameter_degreeOne two_pos
    diameter_le_twice_extent hs

theorem diameter_no_atoms {s : ℝ} (hs : 0 < s) : B.law 0 {x | diameter x = s} = 0 :=
  B.gauge_no_atoms diameter_lipschitz.continuous.measurable diameter_degreeOne hs

/-- The lower bound holds for every admissible chord and each representative
of the limiting law because it ends at zero. -/
theorem arc_extent_le_diameter (p : Arc) :
    extent (observeArc p) ≤ diameter (observeArc p) :=
  extent_le_diameter ⟨1,p.property.2.1⟩

theorem diameter_mass {s : ℝ} (hs : 0 < s) :
    0 < B.law 0 {x | s < diameter x} ∧ B.law 0 {x | s < diameter x} < ∞ ∧
    B.law 0 {x | s < diameter x} =
      ENNReal.ofReal (s ^ (-(8/κ-1))) * B.law 0 {x | 1 < diameter x} := by
  refine ⟨?_,B.finite_diameter hs,
    B.gauge_tail diameter_lipschitz.continuous.measurable diameter_degreeOne hs⟩
  rw [B.law_zero,ordered,Measure.map_apply forget_cont.measurable
    (isOpen_lt continuous_const diameter_lipschitz.continuous).measurableSet]
  refine (B.bubble.finite_pos Thesis.Bridge.canonical B.driver_pos B.driver_lt B.source hs).1.trans_le
    (measure_mono ?_)
  intro p hp
  apply lt_of_lt_of_le _ (arc_extent_le_diameter p.val)
  rwa [observeArc,extent_eq]

end Ordinary
end SLE
