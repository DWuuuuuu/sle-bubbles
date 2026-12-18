module
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A common conditional law implies independence after marking

This statement uses only Mathlib. The product can have infinite mass.
The observable may depend on the mark, even though its conditional law is fixed.
-/
@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MarkReview

def Claim : Prop :=
  ∀ {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (A : Set (X × Y)) (F : X × Y → Z),
    MeasurableSet A → Measurable F → 0 < μ.prod ν A → μ.prod ν A < ∞ →
    (∀ᵐ x ∂μ, 0 < ν (Prod.mk x ⁻¹' A) ∧ ν (Prod.mk x ⁻¹' A) < ∞ ∧
      (cond ν (Prod.mk x ⁻¹' A)).map (F ∘ Prod.mk x) = ρ) →
    let P := cond (μ.prod ν) A
    let weighted := cond (μ.withDensity (fun x => ν (Prod.mk x ⁻¹' A))) univ
    IsProbabilityMeasure P ∧
      P.map (fun p => (p.1, F p)) = weighted.prod ρ ∧ P.map F = ρ ∧ IndepFun Prod.fst F P

end MarkReview
