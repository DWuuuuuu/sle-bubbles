module
public import SLE.RandomMark

/-!
# The same sampling experiment on planar representatives

Lift the pair law, identify enclosure with the true bounded component and
transfer independence to the geometric radius ratio on representatives.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open Thesis.Geometry (upper)
open Thesis.Enclosure (plus)
open Thesis.Rooted (SimpleRoot)
open scoped ENNReal

namespace SLE

/-- Keep the mark and translate the ordered loop to the specified root. -/
def orderedPair (r : ℝ) : ℂ × Root → ℂ × Curve := Prod.map id (translated r)

theorem orderedPair_meas (r : ℝ) : Measurable (orderedPair r) :=
  measurable_fst.prodMk ((translated_meas r).comp measurable_snd)

/-- Ratio computed from the actual planar trace, using the component
of its complement containing the mark. -/
def interiorRatio (r : ℝ) (p : ℂ × Root) : ℝ :=
  extremalRadius (connectedComponentIn (range (plus r p.2.val.val))ᶜ p.1) p.1 /
    (2 * p.1.im)

namespace Ordinary

variable {κ : ℝ} (B : Ordinary κ)

/-- Joint law on marks and parametrized representatives at the origin.
Test enclosure after translating the loop to root r. -/
def randomMarkedLift (r : ℝ) (K : Set ℂ) : Measure (ℂ × Root) :=
  cond ((volume.restrict K).prod B.lift) (orderedPair r ⁻¹' enclosedPairs)

theorem randomMarkedLift_map (r : ℝ) (K : Set ℂ) :
    (B.randomMarkedLift r K).map (orderedPair r) = B.randomMarked r K := by
  have := B.bubble.sigma
  have he : ((volume.restrict K).prod B.lift).map (orderedPair r) =
      (volume.restrict K).prod (B.law r) := by
    rw [orderedPair,← Measure.map_prod_map _ _ measurable_id (translated_meas r),Measure.map_id,
      law,Thesis.Enclosure.law_map]
    rfl
  rw [randomMarkedLift,map_condition _ (orderedPair_meas r) enclosedPairs_meas,he,
    randomMarked,areaMarked,ProbabilityTheory.cond,ProbabilityTheory.cond,
    Measure.restrict_apply_univ,Measure.restrict_univ]

theorem randomMarkedLift_probability (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) : IsProbabilityMeasure (B.randomMarkedLift r K) := by
  rw [← Measure.isProbabilityMeasure_map_iff (orderedPair_meas r).aemeasurable,
    B.randomMarkedLift_map]
  exact B.randomMarked_probability r hK hu hp

/-- Almost surely the loop is simple, the mark is off the trace in its
bounded interior, and the ordered observable equals the geometric ratio. -/
theorem randomMarkedLift_geometry (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    ∀ᵐ p ∂B.randomMarkedLift r K, p.1 ∈ K ∧ SimpleRoot p.2 ∧
      Thesis.Transience.Inside (plus r p.2.val.val) p.1 ∧
      randomRadius (orderedPair r p) = interiorRatio r p := by
  have hac : B.randomMarkedLift r K ≪ (volume.restrict K).prod B.lift :=
    cond_absolutelyContinuous
  have hs : ∀ᵐ p ∂(volume.restrict K).prod B.lift, SimpleRoot p.2 :=
    Measure.quasiMeasurePreserving_snd.ae B.bubble.simple
  have he := B.randomMarked_ae r hK hu hp
  rw [← B.randomMarkedLift_map] at he
  filter_upwards [hs.filter_mono hac.ae_le,ae_of_ae_map (orderedPair_meas r).aemeasurable he]
    with p hx h
  have hxE : translated r p.2 ∈ E p.1 := h.2.2.1
  have hq : 0 < p.1.im := h.2.1
  refine ⟨h.1,hx,(Thesis.Enclosure.shifted_inside r hx _).mp hxE,?_⟩
  rw [interiorRatio,← upper_radius hq]
  exact normalizedRadius_enclosed r hq hx hxE

theorem interiorRatio_ae (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    randomRadius ∘ orderedPair r =ᵐ[B.randomMarkedLift r K] interiorRatio r := by
  filter_upwards [B.randomMarkedLift_geometry r hK hu hp] with p hx
  exact hx.2.2.2

theorem interiorRatio_aemeasurable (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    AEMeasurable (interiorRatio r) (B.randomMarkedLift r K) :=
  (randomRadius_meas.comp (orderedPair_meas r)).aemeasurable.congr
    (B.interiorRatio_ae r hK hu hp)

/-- Independence for the ratio expressed directly with the bounded
planar component and the height of the random mark. -/
theorem interiorRatio_indep (r : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hu : K ⊆ upper) (hp : 0 < volume K) :
    IndepFun Prod.fst (interiorRatio r) (B.randomMarkedLift r K) := by
  have hi : IndepFun Prod.fst (randomRadius ∘ orderedPair r) (B.randomMarkedLift r K) := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A C hA hC
    have he := (B.randomMarked_indep r hK hu hp).measure_inter_preimage_eq_mul A C hA hC
    rw [← B.randomMarkedLift_map,
      Measure.map_apply (orderedPair_meas r) ((measurable_fst hA).inter (randomRadius_meas hC)),
      Measure.map_apply (orderedPair_meas r) (measurable_fst hA),
      Measure.map_apply (orderedPair_meas r) (randomRadius_meas hC)] at he
    exact he
  exact hi.congr (Filter.EventuallyEq.refl _ _) (B.interiorRatio_ae r hK hu hp)

end Ordinary
end SLE
