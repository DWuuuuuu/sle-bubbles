module
public import SLE.Conditioning
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# From a common conditional law to a product measure

Restrict a product to a measurable relation between a mark and a sample.
If a jointly measurable observable has the same conditional distribution
in almost every section, the pushforward retaining the mark factors.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SLE

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Tonelli on an arbitrary measurable test set, including when the input
has infinite mass. The section at x is the set of y with (x,y) in s. -/
theorem map_restrict_prod_of_cond {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {ρ : Measure Z} [SFinite ρ] {s : Set (X × Y)} (hs : MeasurableSet s)
    {F : X × Y → Z} (hF : Measurable F)
    (h : ∀ᵐ x ∂μ, 0 < ν (Prod.mk x ⁻¹' s) ∧ ν (Prod.mk x ⁻¹' s) < ∞ ∧
      (cond ν (Prod.mk x ⁻¹' s)).map (F ∘ Prod.mk x) = ρ) :
    ((μ.prod ν).restrict s).map (fun p => (p.1, F p)) =
      (μ.withDensity (fun x => ν (Prod.mk x ⁻¹' s))).prod ρ := by
  ext t ht
  have hm := measurable_fst.prodMk hF
  rw [Measure.map_apply hm ht,Measure.restrict_apply (hm ht),
    Measure.prod_apply ((hm ht).inter hs),Measure.prod_apply ht,
    lintegral_withDensity_eq_lintegral_mul μ (measurable_measure_prodMk_left hs)
      (measurable_measure_prodMk_left ht)]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  obtain ⟨hp,hf,he⟩ := hx
  have hxF : Measurable (F ∘ Prod.mk x) := hF.comp measurable_prodMk_left
  have ht' : MeasurableSet (Prod.mk x ⁻¹' t) := measurable_prodMk_left ht
  rw [Pi.mul_apply,← he,Measure.map_apply hxF ht',ProbabilityTheory.cond,
    smul_apply,smul_eq_mul,ENNReal.mul_inv_cancel_left hp.ne' hf.ne,
    Measure.restrict_apply (hxF ht')]
  rfl

/-- Forgetting the mark instead weights each sample by the measure of
the set of allowed marks. -/
theorem map_snd_restrict_prod (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    ((μ.prod ν).restrict s).map Prod.snd =
      ν.withDensity (fun y => μ ((fun x => (x,y)) ⁻¹' s)) := by
  ext t ht
  rw [Measure.map_apply measurable_snd ht,Measure.restrict_apply (measurable_snd ht),
    Measure.prod_apply_symm ((measurable_snd ht).inter hs),withDensity_apply _ ht,
    ← lintegral_indicator ht]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ t
  · rw [indicator_of_mem hy]
    congr 1
    ext x
    simp [hy]
  rw [indicator_of_notMem hy]
  have he : (fun x => (x,y)) ⁻¹' (Prod.snd ⁻¹' t ∩ s) = ∅ := by
    ext x
    simp [hy]
  rw [he,measure_empty]

/-- Normalizing by total mass commutes with measurable pushforward. -/
theorem map_cond_univ (μ : Measure X) {F : X → Y} (hF : Measurable F) :
    (cond μ univ).map F = cond (μ.map F) univ := by
  simpa only [preimage_univ] using map_condition μ hF MeasurableSet.univ

/-- If the second factor is a probability, only the first needs normalization. -/
theorem cond_prod_univ (μ : Measure X) (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    cond (μ.prod ρ) univ = (cond μ univ).prod ρ := by
  have he : μ.prod ρ univ = μ univ := by
    rw [← univ_prod_univ,Measure.prod_prod,measure_univ (μ := ρ),mul_one]
  rw [ProbabilityTheory.cond,he,Measure.restrict_univ,ProbabilityTheory.cond,
    Measure.restrict_univ,Measure.prod_smul_left]

end SLE
