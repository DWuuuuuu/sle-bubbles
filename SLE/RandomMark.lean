module
public import SLE.MarkedProduct
public import SLE.MovingMark
public import Mathlib.Probability.Independence.Basic

/-!
# A random enclosed mark and the normalized conformal radius

The starting measure on (q,x) is area on K times ordinary bubble measure,
restricted to enclosure. Both coordinates are retained while normalizing.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real MeasureTheory ProbabilityTheory
open Thesis.Enclosure (weight_pos wind_open good_mass)
open Thesis.Geometry (upper)
open scoped ENNReal

namespace SLE

/-- The measurable relation used to restrict the product, in mark-first order. -/
def enclosedPairs : Set (ℂ × Curve) := {p | p.2 ∈ E p.1}

theorem enclosedPairs_meas : MeasurableSet enclosedPairs :=
  measurable_swap wind_open.measurableSet

/-- Radius observable on the same mark-first space. -/
def randomRadius (p : ℂ × Curve) := normalizedRadius p.1 p.2

theorem randomRadius_meas : Measurable randomRadius :=
  normalizedRadius_joint.comp measurable_swap

/-- The mark weight without the constant depending only on κ. -/
def markWeight (κ r : ℝ) (q : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (weight r q ^ (8/κ - 1))

theorem markWeight_meas (κ r : ℝ) : Measurable (markWeight κ r) := by
  unfold markWeight weight
  fun_prop

theorem markWeight_pos (κ r : ℝ) {q : ℂ} (hq : 0 < q.im) : 0 < markWeight κ r q :=
  ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (weight_pos r hq) _)

/-- Total weight on a window, without the constant depending only on κ. -/
def markMass (κ r : ℝ) (K : Set ℂ) : ℝ≥0∞ := ∫⁻ q in K, markWeight κ r q

theorem markMass_pos (κ r : ℝ) {K : Set ℂ} (hu : K ⊆ upper) (hp : 0 < volume K) :
    0 < markMass κ r K := by
  rw [markMass,lintegral_pos_iff_support (markWeight_meas κ r)]
  have hs : K ⊆ Function.support (markWeight κ r) :=
    fun _ hq => (markWeight_pos κ r (hu hq)).ne'
  have hm : MeasurableSet (Function.support (markWeight κ r)) :=
    markWeight_meas κ r (measurableSet_singleton 0).compl
  rw [Measure.restrict_apply hm,inter_eq_right.mpr hs]
  exact hp

theorem markMass_lt_top (κ r : ℝ) {K : Set ℂ} (hK : IsCompact K) (hu : K ⊆ upper) :
    markMass κ r K < ∞ := by
  have hw : ContinuousOn (weight r) K := by
    apply Complex.continuous_im.continuousOn.div (by fun_prop)
    intro q hq
    have him : 0 < q.im := hu hq
    have hn : q - (r:ℂ) ≠ 0 := sub_ne_zero.mpr fun he =>
      him.ne' (by rw [he,Complex.ofReal_im])
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  obtain ⟨C,hC⟩ := hK.bddAbove_image
    (hw.rpow_const (p := 8/κ-1) fun _ hq => .inl (weight_pos r (hu hq)).ne')
  have hb : markMass κ r K ≤ ∫⁻ _q in K, ENNReal.ofReal C := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hq))
  rw [lintegral_const,Measure.restrict_apply_univ] at hb
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-- Planar area tilted by the enclosure profile, before normalization. -/
def weightedMarks (κ r : ℝ) (K : Set ℂ) : Measure ℂ :=
  (volume.restrict K).withDensity (markWeight κ r)

theorem weightedMarks_univ (κ r : ℝ) (K : Set ℂ) :
    weightedMarks κ r K univ = markMass κ r K := by
  rw [weightedMarks,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,markMass]

/-- Mark law on a window of finite positive total weight. -/
def markLaw (κ r : ℝ) (K : Set ℂ) := cond (weightedMarks κ r K) univ

theorem markLaw_apply (κ r : ℝ) (K : Set ℂ) {A : Set ℂ} (hA : MeasurableSet A) :
    markLaw κ r K A = (markMass κ r K)⁻¹ * markMass κ r (A ∩ K) := by
  rw [markLaw,cond_apply MeasurableSet.univ,univ_inter,weightedMarks_univ,
    weightedMarks,withDensity_apply _ hA,Measure.restrict_restrict hA]
  rfl

theorem markLaw_probability (κ r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) : IsProbabilityMeasure (markLaw κ r K) := by
  constructor
  rw [markLaw_apply _ _ _ MeasurableSet.univ,univ_inter,
    ENNReal.inv_mul_cancel (markMass_pos κ r hu hp).ne' (markMass_lt_top κ r hK hu).ne]

namespace Ordinary

variable {κ : ℝ} (B : Ordinary κ)

/-- The reference probability law of the normalized radius. -/
def radiusLaw : Measure ℝ :=
  (cond (B.law 0) (E Complex.I)).map (normalizedRadius Complex.I)

theorem radiusLaw_probability : IsProbabilityMeasure B.radiusLaw :=
  B.radius_distribution_probability 0 (q := Complex.I) (by simp)

/-- The actual unnormalized joint measure on marks and ordered curves. -/
def areaMarked (r : ℝ) (K : Set ℂ) : Measure (ℂ × Curve) :=
  ((volume.restrict K).prod (B.law r)).restrict enclosedPairs

/-- Sample a pair by normalizing the whole restricted product. -/
def randomMarked (r : ℝ) (K : Set ℂ) : Measure (ℂ × Curve) :=
  cond (B.areaMarked r K) univ

include B in
theorem normalization_bounds : 0 < normalization κ ∧ normalization κ < ∞ := by
  rw [← B.mass_lift.1]
  exact B.mass_lift.2

/-- Before normalization, a window of allowed marks weights each loop by
the area of the part of the window it encloses. -/
theorem areaMarked_curve (r : ℝ) (K : Set ℂ) :
    (B.areaMarked r K).map Prod.snd =
      (B.law r).withDensity (fun x => volume ({q | x ∈ E q} ∩ K)) := by
  have := B.sigmaFinite r
  rw [areaMarked,map_snd_restrict_prod _ _ enclosedPairs_meas]
  apply withDensity_congr_ae
  filter_upwards with x
  exact Measure.restrict_apply (Thesis.Enclosure.domain_open x).measurableSet

/-- Factorization on all measurable test sets, even before normalization. -/
theorem areaMarked_map (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K) (hu : K ⊆ upper) :
    (B.areaMarked r K).map (fun p => (p.1,randomRadius p)) =
      (normalization κ • weightedMarks κ r K).prod B.radiusLaw := by
  have := B.sigmaFinite r
  have := B.radiusLaw_probability
  have hd : (volume.restrict K).withDensity (fun q => B.law r (E q)) =
      normalization κ • weightedMarks κ r K := by
    rw [weightedMarks,← withDensity_smul _ (markWeight_meas κ r)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hK] with q hq
    exact B.enclosure_mass r (hu hq)
  rw [← hd]
  refine map_restrict_prod_of_cond (μ := volume.restrict K) (ν := B.law r)
    (ρ := B.radiusLaw) enclosedPairs_meas randomRadius_meas ?_
  filter_upwards [ae_restrict_mem hK] with q hq
  have hq' : 0 < q.im := hu hq
  have hc := B.normalization_bounds
  have hm := good_mass hc.1 hc.2 (8/κ-1) r hq'
  change 0 < B.law r (E q) ∧ B.law r (E q) < ∞ ∧
    (cond (B.law r) (E q)).map (normalizedRadius q) = B.radiusLaw
  refine ⟨?_,?_,B.normalizedRadius_law r hq'⟩
  · rw [B.enclosure_mass r hq']
    exact hm.1
  · rw [B.enclosure_mass r hq']
    exact hm.2

theorem areaMarked_mass (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K) (hu : K ⊆ upper) :
    B.areaMarked r K univ = normalization κ * markMass κ r K := by
  have := B.radiusLaw_probability
  have he := congrArg (fun m : Measure (ℂ × ℝ) => m univ) (B.areaMarked_map r hK hu)
  rw [Measure.map_apply (measurable_fst.prodMk randomRadius_meas) MeasurableSet.univ,
    preimage_univ,← univ_prod_univ (α := ℂ) (β := ℝ),Measure.prod_prod,
    measure_univ (μ := B.radiusLaw),mul_one,smul_apply,smul_eq_mul,weightedMarks_univ] at he
  exact he

theorem areaMarked_bounds (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    0 < B.areaMarked r K univ ∧ B.areaMarked r K univ < ∞ := by
  rw [B.areaMarked_mass r hK.measurableSet hu]
  exact ⟨ENNReal.mul_pos B.normalization_bounds.1.ne' (markMass_pos κ r hu hp).ne',
    ENNReal.mul_lt_top B.normalization_bounds.2 (markMass_lt_top κ r hK hu)⟩

theorem randomMarked_probability (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) : IsProbabilityMeasure (B.randomMarked r K) := by
  have hm := B.areaMarked_bounds r hK hu hp
  exact cond_isProbabilityMeasure_of_finite hm.1.ne' hm.2.ne

theorem randomMarked_curve (r : ℝ) (K : Set ℂ) :
    (B.randomMarked r K).map Prod.snd =
      cond ((B.law r).withDensity (fun x => volume ({q | x ∈ E q} ∩ K))) univ := by
  rw [randomMarked,map_cond_univ _ measurable_snd,B.areaMarked_curve]

/-- The global bubble normalization cancels, leaving just the tilted area
law and the reference radius distribution. -/
theorem randomMarked_map (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K) (hu : K ⊆ upper) :
    (B.randomMarked r K).map (fun p => (p.1,randomRadius p)) =
      (markLaw κ r K).prod B.radiusLaw := by
  have := B.radiusLaw_probability
  rw [randomMarked,map_cond_univ _ (measurable_fst.prodMk randomRadius_meas),
    B.areaMarked_map r hK hu,cond_prod_univ,
    condition_scale _ _ B.normalization_bounds.1 B.normalization_bounds.2,markLaw]

/-- The mark marginal is proportional to k_r(q)^(8/κ-1) on K. -/
theorem randomMarked_mark (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K) (hu : K ⊆ upper) :
    (B.randomMarked r K).map Prod.fst = markLaw κ r K := by
  have := B.radiusLaw_probability
  rw [← Measure.fst_map_prodMk measurable_fst randomRadius_meas,
    B.randomMarked_map r hK hu,Measure.fst_prod]

/-- The radius marginal is exactly the fixed-mark probability at root zero. -/
theorem randomMarked_radius (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    (B.randomMarked r K).map randomRadius = B.radiusLaw := by
  have := B.radiusLaw_probability
  have := markLaw_probability κ r hK hu hp
  rw [← Measure.snd_map_prodMk measurable_fst randomRadius_meas,
    B.randomMarked_map r hK.measurableSet hu,Measure.snd_prod]

/-- Independence on the original space of enclosed pairs. -/
theorem randomMarked_indep (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    IndepFun Prod.fst randomRadius (B.randomMarked r K) := by
  have := B.randomMarked_probability r hK hu hp
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      randomRadius_meas.aemeasurable,
    B.randomMarked_mark r hK.measurableSet hu,B.randomMarked_radius r hK hu hp]
  exact B.randomMarked_map r hK.measurableSet hu

/-- Explicit probability of a location event. -/
theorem randomMarked_mark_apply (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K)
    (hu : K ⊆ upper) {A : Set ℂ} (hA : MeasurableSet A) :
    B.randomMarked r K (Prod.fst ⁻¹' A) = (markMass κ r K)⁻¹ * markMass κ r (A ∩ K) := by
  rw [← Measure.map_apply measurable_fst hA,B.randomMarked_mark r hK hu,markLaw_apply _ _ _ hA]

/-- Every positive-area portion of the window has positive probability.
All area-null portions, including individual marks, have probability zero. -/
theorem randomMarked_mark_pos_iff (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) {A : Set ℂ} (hA : MeasurableSet A) :
    0 < B.randomMarked r K (Prod.fst ⁻¹' A) ↔ 0 < volume (A ∩ K) := by
  rw [B.randomMarked_mark_apply r hK.measurableSet hu hA]
  constructor
  · intro h
    by_contra! hn
    have hz := Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp hn)
    simp [markMass,hz] at h
  intro ha
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (markMass_lt_top κ r hK hu).ne)
    (markMass_pos κ r (inter_subset_right.trans hu) ha).ne'

/-- Selecting any Borel part of the window of positive area leaves the
entire radius law unchanged. No regularity of the boundary is required. -/
theorem randomMarked_radius_cond (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) {A : Set ℂ} (hA : MeasurableSet A) (ha : 0 < volume (A ∩ K)) :
    (cond (B.randomMarked r K) (Prod.fst ⁻¹' A)).map randomRadius = B.radiusLaw := by
  have hp : 0 < volume K := ha.trans_le (measure_mono inter_subset_right)
  have := B.randomMarked_probability r hK hu hp
  have hm := (B.randomMarked_mark_pos_iff r hK hu hA).mpr ha
  ext C hC
  rw [Measure.map_apply randomRadius_meas hC,cond_apply (measurable_fst hA),
    (B.randomMarked_indep r hK hu hp).measure_inter_preimage_eq_mul A C hA hC,
    ENNReal.inv_mul_cancel_left hm.ne' (measure_ne_top _ _),
    ← Measure.map_apply randomRadius_meas hC,B.randomMarked_radius r hK hu hp]

/-- The sampled pair has an enclosed mark in K and radius in (0,1] almost surely. -/
theorem randomMarked_ae (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    ∀ᵐ p ∂B.randomMarked r K, p.1 ∈ K ∧ 0 < p.1.im ∧ p.2 ∈ E p.1 ∧
      randomRadius p ∈ Ioc (0:ℝ) 1 := by
  have hm : ∀ᵐ p ∂B.randomMarked r K, p.1 ∈ K := by
    apply ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun q => q ∈ K)
    rw [B.randomMarked_mark r hK.measurableSet hu]
    have hac : markLaw κ r K ≪ volume.restrict K :=
      cond_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    exact (ae_restrict_mem hK.measurableSet).filter_mono hac.ae_le
  have he : ∀ᵐ p ∂B.randomMarked r K, p ∈ enclosedPairs := by
    have hac : B.randomMarked r K ≪ B.areaMarked r K := cond_absolutelyContinuous
    exact (ae_restrict_mem enclosedPairs_meas).filter_mono hac.ae_le
  have hr : ∀ᵐ p ∂B.randomMarked r K, randomRadius p ∈ Ioc (0:ℝ) 1 := by
    apply ae_of_ae_map randomRadius_meas.aemeasurable (p := fun t => t ∈ Ioc (0:ℝ) 1)
    rw [B.randomMarked_radius r hK hu hp,radiusLaw]
    exact (ae_map_iff (normalizedRadius_meas _).aemeasurable measurableSet_Ioc).mpr
      (B.normalizedRadius_ae 0 (q := Complex.I) (by simp))
  filter_upwards [hm,he,hr] with p hq hx ht
  exact ⟨hq,hu hq,hx,ht⟩

/-- The complete fixed-mark Gamma identity transfers to the random mark. -/
theorem randomMarked_moment (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) (α : ℝ) :
    (∫⁻ p, ENNReal.ofReal (randomRadius p ^ (2 * delta (√κ) α - 2))
      ∂B.randomMarked r K) =
    if √κ/2 < α ∧ α < Q (√κ) + 2/√κ then
      ENNReal.ofReal (Real.Gamma (2*α/√κ-1) * Real.Gamma (8/κ+1-2*α/√κ) /
        Real.Gamma (8/κ-1))
    else ∞ := by
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (2 * delta (√κ) α - 2))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [← lintegral_map hf randomRadius_meas,B.randomMarked_radius r hK hu hp,radiusLaw,
    lintegral_map hf (normalizedRadius_meas _)]
  exact B.marked_moment 0 (q := Complex.I) (by simp) α

/-- The area mark has no atoms, even though the ensemble is restricted to
loops that surround the sampled point. -/
theorem randomMarked_no_mark_atoms (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (q : ℂ) : B.randomMarked r K {p | p.1 = q} = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply le_of_not_gt
  intro h
  have ha := (B.randomMarked_mark_pos_iff r hK hu (measurableSet_singleton q)).mp h
  exact (ha.trans_le (measure_mono inter_subset_left)).ne' (measure_singleton q)

/-- The independence theorem involves a genuinely random radius.
At the lower endpoint its moment diverges, whereas a constant observable
would give a finite integral under a probability measure. -/
theorem randomMarked_radius_nonconstant (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) (a : ℝ) :
    ¬ (∀ᵐ p ∂B.randomMarked r K, randomRadius p = a) := by
  intro ha
  have := B.randomMarked_probability r hK hu hp
  have hm := B.randomMarked_moment r hK hu hp (√κ/2)
  rw [ite_eq_right (by simp)] at hm
  let F := fun t : ℝ => ENNReal.ofReal (t ^ (2 * delta (√κ) (√κ/2) - 2))
  have he : (∫⁻ p, F (randomRadius p) ∂B.randomMarked r K) =
      ∫⁻ _p, F a ∂B.randomMarked r K := by
    apply lintegral_congr_ae
    filter_upwards [ha] with p hp'
    rw [hp']
  rw [lintegral_const,measure_univ,mul_one] at he
  exact ENNReal.ofReal_ne_top (he.symm.trans hm)

end Ordinary

/-- A single ordinary bubble realization works for every root and every
compact window of positive area contained in the upper half-plane. -/
theorem random_mark {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ B : Ordinary κ, ∀ (r : ℝ) (K : Set ℂ), IsCompact K → K ⊆ upper → 0 < volume K →
      IsProbabilityMeasure (B.randomMarked r K) ∧
      IndepFun Prod.fst randomRadius (B.randomMarked r K) ∧
      (B.randomMarked r K).map (fun p => (p.1,normalizedRadius p.1 p.2)) =
        (markLaw κ r K).prod ((cond (B.law 0) (E Complex.I)).map (normalizedRadius Complex.I)) := by
  let B := ordinary hk hk'
  exact ⟨B,fun r _ hK hu hp => ⟨B.randomMarked_probability r hK hu hp,
    B.randomMarked_indep r hK hu hp,B.randomMarked_map r hK.measurableSet hu⟩⟩

end SLE
