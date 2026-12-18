module
public import SLE.MovingMark
public import Tests.Bubble

/-! # Independent specializations and checks of the geometric normalization -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open SLE Set MeasureTheory Real
open scoped ENNReal

namespace MovingChecks

theorem mark_on_trace (f : Plane) (t : Time) :
    normalizedRadius (f t) (quotientPath f) = 0 := by
  apply normalizedRadius_zero
  rw [slitDomain,curveTrace_eq]
  exact fun h => h.2 ⟨t,rfl⟩

/-- A path consisting only of the boundary root removes no interior point. -/
theorem boundary_only {q : ℂ} (hq : 0 < q.im) :
    normalizedRadius q (quotientPath (0 : Plane)) = 1 := by
  have he : slitDomain (quotientPath 0) = Thesis.Geometry.upper := by
    rw [slitDomain,curveTrace_eq]
    ext z
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    rintro ⟨t,rfl⟩
    simp [Thesis.Geometry.upper] at h
  rw [normalizedRadius_eq,he,upper_radius hq,div_self (by positivity)]

theorem vertical_chart (r y : ℝ) (hy : 0 < y) (v : ℂ) :
    pinPoint r ((r:ℂ) + (y:ℂ)*Complex.I) v = (v - (r:ℂ)) / y := by
  simp [pinPoint,Thesis.Enclosure.twist,Thesis.Enclosure.den,weight,abs_of_pos hy]
  field_simp

/-- A mark requiring the non-affine part of the chart. -/
theorem off_axis_chart :
    pinPoint 2 (5 + 4*Complex.I) 2 = 0 ∧
    pinPoint 2 (5 + 4*Complex.I) (5 + 4*Complex.I) = Complex.I ∧
    ‖deriv (pinPoint 2 (5 + 4*Complex.I)) (5 + 4*Complex.I)‖ = 1/4 := by
  have h : 0 < (5 + 4*Complex.I).im := by norm_num
  refine ⟨by simpa using pinPoint_root 2 (5 + 4*Complex.I),pinPoint_center 2 h,?_⟩
  rw [pinPoint_deriv_norm 2 h]
  norm_num

/-- A path on the real pole violates the deterministic hypothesis, so it
would be incorrect to apply the pointwise transport lemma unconditionally. -/
theorem pole_exception :
    ¬ Thesis.Enclosure.Clear (-(3 + 4*Complex.I).re / ‖3 + 4*Complex.I‖^2)
      (ContinuousMap.const Time (25/3:ℂ)) := by
  intro h
  apply h 0
  norm_num [Thesis.Enclosure.den,Complex.sq_norm,Complex.normSq_apply]

/-- Transfer a nonconstant moment by equality of pushforwards, using
the original quarter-moment calculation as a separate input. -/
theorem quarter_moment (B : Ordinary 2) (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    (∫⁻ x, ENNReal.ofReal (normalizedRadius q x ^ (1/4 : ℝ))
      ∂(ProbabilityTheory.cond (B.law r) (E q))) = ENNReal.ofReal (1/2) := by
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (1/4:ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [← lintegral_map hf (normalizedRadius_meas q),B.normalizedRadius_law_lift r hq,
    lintegral_map hf (Thesis.Rooted.radius_measurable.div_const 2)]
  exact BubbleChecks.quarter_moment B

theorem both_poles {κ : ℝ} (B : Ordinary κ) (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    ∀ α ∈ ({√κ/2, Q (√κ) + 2/√κ} : Set ℝ),
      (∫⁻ x, ENNReal.ofReal (normalizedRadius q x ^ (2 * delta (√κ) α - 2))
        ∂(ProbabilityTheory.cond (B.law r) (E q))) = ∞ := by
  intro α ha
  rw [B.marked_moment r hq]
  rcases ha with rfl|ha
  · simp
  rw [Set.mem_singleton_iff] at ha
  simp [ha]

end MovingChecks
