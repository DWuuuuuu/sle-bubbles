module
public import SLE.Mark

/-! # Independent checks at the interface between representatives and ordered curves -/
@[expose] public section
noncomputable section
open SLE Set MeasureTheory Thesis.Geometry Thesis.Rooted Thesis.Enclosure

namespace Profile

/-- In particular, negative real powers in the integral are applied to a
strictly positive number. This holds even before conditioning. -/
theorem normalized_bounds (x : Root) : planarRadius x / 2 ∈ Ioc (0:ℝ) 1 := by
  rw [radius_exact,factor_two,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  exact ⟨radius_pos _,(cr_unit _).2⟩

variable {κ : ℝ} (B : Ordinary κ)

/-- The conditioned law used for the moment formula gives exactly the
ordered probability used for the enclosure formula after forgetting speed. -/
theorem common_law :
    (ProbabilityTheory.cond B.lift encloses).map forgetSpeed =
      ProbabilityTheory.cond (B.law 0) (E Complex.I) := by
  have e : encloses =ᵐ[B.lift] forgetSpeed ⁻¹' E Complex.I := by
    filter_upwards [B.bubble.simple] with x hx
    exact ((E_iff (closed_root x) Complex.I).trans (turn_iff (closed_root x) hx _)).symm
  rw [condition_congr _ e,map_condition _ forget_cont.measurable (E_open _).measurableSet,
    B.law_zero]
  rfl

/-- Any measurable ordered observable has the same distribution in the two
pinned experiments. The geometric specialization lives in SLE.MovingMark. -/
theorem observable_law (r : ℝ) {q : ℂ} (hq : 0 < q.im)
    {Y : Type*} [MeasurableSpace Y] {F : Curve → Y} (hF : Measurable F) :
    (B.marked r q).map (F ∘ pinnedAt r q) =
      (ProbabilityTheory.cond B.lift encloses).map (F ∘ forgetSpeed) := by
  rw [← Measure.map_map hF (pinnedAt_meas r q),← Measure.map_map hF forget_cont.measurable,
    B.marked_pin r hq, common_law B]

#print axioms normalized_bounds
#print axioms common_law
#print axioms observable_law

end Profile
