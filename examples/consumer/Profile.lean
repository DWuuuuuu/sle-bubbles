module
public import SLE.Bubble

/-! # A downstream computation using only one public library import -/
@[expose] public section
noncomputable section
open SLE Real
open scoped ENNReal

namespace Profile

/-- One law works for every real root and every positive height. -/
theorem vertical :
    ∃ B : Ordinary (8/3), ∀ r y : ℝ, 0 < y →
      B.law r (E ((r:ℂ) + (y:ℂ) * Complex.I)) = ENNReal.ofReal (1 / (4 * y^2)) := by
  let B : Ordinary (8/3) := ordinary (by norm_num) (by norm_num)
  refine ⟨B,?_⟩
  intro r y hy
  have hz : 0 < ((r:ℂ) + (y:ℂ) * Complex.I).im := by simpa using hy
  have hw : weight r ((r:ℂ) + (y:ℂ) * Complex.I) = 1/y := by
    simp [weight,abs_of_pos hy]
    field_simp
  unfold weight at hw
  rw [B.enclosure_mass r hz,normalization,show 8/(8/3:ℝ) - 1 = 2 by norm_num,
      Thesis.Angle.special,hw,Real.rpow_two,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp

end Profile
