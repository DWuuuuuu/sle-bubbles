module
public import SLE.MovingMark

/-!
# A consumer check using the distribution function

Compare a translated off-axis mark with an arbitrary vertical mark,
and check the result against the original observable on representatives.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open SLE Set MeasureTheory ProbabilityTheory

namespace Profile

theorem common_cdf {κ : ℝ} (B D : Ordinary κ) (r y t : ℝ) (hy : 0 < y) :
    cond (B.law 2) (E (5 + 4 * Complex.I))
      {x | normalizedRadius (5 + 4 * Complex.I) x ≤ t} =
    cond (D.law r) (E ((r:ℂ) + y * Complex.I))
      {x | normalizedRadius ((r:ℂ) + y * Complex.I) x ≤ t} := by
  have hq : 0 < (5 + 4 * Complex.I).im := by norm_num
  have hw : 0 < ((r:ℂ) + y * Complex.I).im := by simpa using hy
  have he := congrArg (fun μ : Measure ℝ => μ (Iic t)) (B.radius_at_two_marks D 2 r hq hw)
  rw [Measure.map_apply (normalizedRadius_meas _) measurableSet_Iic,
    Measure.map_apply (normalizedRadius_meas _) measurableSet_Iic] at he
  exact he

/-- Check the original threshold in unnormalized units. At the mark
5 + 4i the half-plane radius is 8. At i it is 2. -/
theorem original_threshold {κ : ℝ} (B : Ordinary κ) (t : ℝ) :
    cond (B.law 2) (E (5 + 4 * Complex.I))
      {x | extremalRadius (markedComponent (5 + 4 * Complex.I) x) (5 + 4 * Complex.I) ≤ 8*t} =
    cond B.lift encloses {x | planarRadius x ≤ 2*t} := by
  have hq : 0 < (5 + 4 * Complex.I).im := by norm_num
  have he := congrArg (fun μ : Measure ℝ => μ (Iic t)) (B.normalizedRadius_law_lift 2 hq)
  rw [Measure.map_apply (normalizedRadius_meas _) measurableSet_Iic,
      Measure.map_apply (Thesis.Rooted.radius_measurable.div_const 2) measurableSet_Iic] at he
  simp only [Set.preimage,mem_Iic,normalizedRadius,
    show 2 * (5 + 4 * Complex.I).im = 8 by norm_num,
    div_le_iff₀ (show (0:ℝ) < 8 by norm_num),div_le_iff₀ (show (0:ℝ) < 2 by norm_num),
    mul_comm t] at he
  exact he

#print axioms common_cdf
#print axioms original_threshold

end Profile
