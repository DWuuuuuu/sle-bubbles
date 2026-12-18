module
public import SLE.RandomMark

/-!
# Testing a physical radius threshold and the location of the mark

This separate Lake package compares an event on ordered loops with a
threshold for the original radius on the thesis representatives.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open SLE Set MeasureTheory ProbabilityTheory
open Thesis.Geometry (upper)
open scoped ENNReal

namespace Profile

/-- Cutting the window by any measurable set of positive intersection
area preserves the reference distribution on the original paths. -/
theorem selected_radius {κ : ℝ} (B : Ordinary κ) (r : ℝ) {K A : Set ℂ}
    (hc : IsCompact K) (hu : K ⊆ upper) (hA : MeasurableSet A) (ha : 0 < volume (A ∩ K)) :
    (cond (B.randomMarked r K) (Prod.fst ⁻¹' A)).map randomRadius =
      (cond B.lift encloses).map (fun x => planarRadius x / 2) := by
  rw [B.randomMarked_radius_cond r hc hu hA ha]
  exact B.normalizedRadius_law_lift 0 (q := Complex.I) (by simp)

/-- The raw radius threshold scales with height. The formula includes
every Borel location event, even one of zero area, and every real t. -/
theorem joint_cdf {κ : ℝ} (B : Ordinary κ) (r t : ℝ) {K A : Set ℂ}
    (hc : IsCompact K) (hu : K ⊆ upper) (hp : 0 < volume K) (hA : MeasurableSet A) :
    B.randomMarked r K {p | p.1 ∈ A ∧
      extremalRadius (markedComponent p.1 p.2) p.1 ≤ 2 * p.1.im * t} =
    ((markMass κ r K)⁻¹ * markMass κ r (A ∩ K)) *
      cond B.lift encloses {x | planarRadius x ≤ 2*t} := by
  have hR : B.randomMarked r K (randomRadius ⁻¹' Iic t) =
      cond B.lift encloses {x | planarRadius x ≤ 2*t} := by
    rw [← Measure.map_apply randomRadius_meas measurableSet_Iic,
      B.randomMarked_radius r hc hu hp,Ordinary.radiusLaw,
      B.normalizedRadius_law_lift 0 (q := Complex.I) (by simp),
      Measure.map_apply (Thesis.Rooted.radius_measurable.div_const 2) measurableSet_Iic]
    simp only [Set.preimage,mem_Iic,div_le_iff₀ (show (0:ℝ) < 2 by norm_num),mul_comm t]
  rw [← B.randomMarked_mark_apply r hc.measurableSet hu hA,← hR,
    ← (B.randomMarked_indep r hc hu hp).measure_inter_preimage_eq_mul A (Iic t) hA
      measurableSet_Iic]
  apply measure_congr
  filter_upwards [B.randomMarked_ae r hc hu hp] with p h
  have hm : 0 < 2 * p.1.im := mul_pos two_pos h.2.1
  simp only [mem_inter_iff,mem_preimage,mem_Iic,randomRadius,normalizedRadius,
    div_le_iff₀ hm,mul_comm t]

#print axioms selected_radius
#print axioms joint_cdf

end Profile
