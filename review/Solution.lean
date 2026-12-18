module
public import Challenge
public import SLE.MarkedProduct

/-! # Proof against the separately compiled statement -/
public section
open MeasureTheory Set ProbabilityTheory

namespace MarkReview

theorem solution : Claim := by
  intro X Y Z _ _ _ μ ν _ ρ _ A F hA hF hp hf h
  let P := cond (μ.prod ν) A
  let w := cond (μ.withDensity (fun x => ν (Prod.mk x ⁻¹' A))) univ
  have hP : IsProbabilityMeasure P := cond_isProbabilityMeasure_of_finite hp.ne' hf.ne
  have hnorm : P = cond ((μ.prod ν).restrict A) univ := by
    simp only [P, ProbabilityTheory.cond, Measure.restrict_univ, Measure.restrict_apply_univ]
  have joint : P.map (fun p => (p.1, F p)) = w.prod ρ := by
    rw [hnorm, SLE.map_cond_univ _ (measurable_fst.prodMk hF),
      SLE.map_restrict_prod_of_cond hA hF h, SLE.cond_prod_univ]
  have first : P.map Prod.fst = w := by
    rw [← Measure.fst_map_prodMk measurable_fst hF, joint, Measure.fst_prod]
  have hw : IsProbabilityMeasure w := by
    rw [← first]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hP
  have second : P.map F = ρ := by
    rw [← Measure.snd_map_prodMk measurable_fst hF, joint, Measure.snd_prod]
  refine ⟨hP, joint, second, ?_⟩
  change IndepFun Prod.fst F P
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hF.aemeasurable,
    first, second]
  exact joint

end MarkReview
