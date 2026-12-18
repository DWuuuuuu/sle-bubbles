module
public import SLE.RandomMarkGeometry
public import Tests.MovingMark

/-! # Tests of normalization, the location density and conditional laws -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open SLE Set Metric MeasureTheory ProbabilityTheory
open Thesis.Geometry (upper)
open scoped ENNReal

namespace RandomChecks

/-- A closed disk about an off-axis mark is a concrete admissible window. -/
def disk := closedBall (5 + 4*Complex.I) 1

theorem disk_window : IsCompact disk ∧ disk ⊆ upper ∧ 0 < volume disk := by
  refine ⟨isCompact_closedBall _ _,?_,measure_closedBall_pos volume _ (by norm_num)⟩
  intro z hz
  have hd : dist z (5 + 4*Complex.I) ≤ 1 := hz
  rw [dist_comm,dist_eq_norm] at hd
  have hi := (Complex.im_le_norm _).trans hd
  norm_num at hi
  change 0 < z.im
  linarith

/-- At κ = 2 and root 2 this is a probability with both formulations
of independence, without assuming a realization or a mass bound. -/
theorem disk_example :
    ∃ B : Ordinary 2, IsProbabilityMeasure (B.randomMarked 2 disk) ∧
      IndepFun Prod.fst randomRadius (B.randomMarked 2 disk) ∧
      IsProbabilityMeasure (B.randomMarkedLift 2 disk) ∧
      IndepFun Prod.fst (interiorRatio 2) (B.randomMarkedLift 2 disk) := by
  let B : Ordinary 2 := ordinary (by norm_num) (by norm_num)
  obtain ⟨hc,hu,hp⟩ := disk_window
  exact ⟨B,B.randomMarked_probability 2 hc hu hp,B.randomMarked_indep 2 hc hu hp,
    B.randomMarkedLift_probability 2 hc hu hp,B.interiorRatio_indep 2 hc hu hp⟩

/-- Restrict the location to the concentric open disk of half the radius
and recover the same nonconstant moment from the original fixed-mark test. -/
theorem subdisk_moment (B : Ordinary 2) :
    (∫⁻ p, ENNReal.ofReal (randomRadius p ^ (1/4:ℝ))
      ∂cond (B.randomMarked 2 disk) (Prod.fst ⁻¹' ball (5+4*Complex.I) (1/2))) =
      ENNReal.ofReal (1/2) := by
  obtain ⟨hc,hu,-⟩ := disk_window
  have hs : ball (5+4*Complex.I) (1/2) ⊆ disk :=
    (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)).trans ball_subset_closedBall
  have ha : 0 < volume (ball (5+4*Complex.I) (1/2) ∩ disk) := by
    rw [inter_eq_left.mpr hs]
    exact measure_ball_pos _ _ (by norm_num)
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (1/4:ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [← lintegral_map hf randomRadius_meas,
    B.randomMarked_radius_cond 2 hc hu isOpen_ball.measurableSet ha,
    Ordinary.radiusLaw,lintegral_map hf (normalizedRadius_meas _)]
  exact MovingChecks.quarter_moment B 0 (q := Complex.I) (by simp)

/-- For κ = 8/3 check the distinction between the mark weight and the
enclosure mass, which also contains the factor 1/4. -/
theorem off_axis_weight (B : Ordinary (8/3)) :
    markWeight (8/3) 2 (5 + 4*Complex.I) = ENNReal.ofReal (16/625) ∧
    B.law 2 (E (5 + 4*Complex.I)) = ENNReal.ofReal (4/625) := by
  have hw : markWeight (8/3) 2 (5 + 4*Complex.I) = ENNReal.ofReal (16/625) := by
    rw [markWeight,show 8/(8/3:ℝ) - 1 = 2 by norm_num,Real.rpow_two]
    norm_num [weight,Complex.sq_norm,Complex.normSq_apply]
  refine ⟨hw,?_⟩
  rw [B.enclosure_mass 2 (by norm_num)]
  change normalization _ * markWeight (8/3) 2 _ = _
  rw [hw,BubbleChecks.norm_eight_thirds,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- A singleton window cannot be used to condition an area mark.
This specializes to i even though the separate fixed-mark law exists. -/
theorem singleton_window {κ : ℝ} (B : Ordinary κ) (r : ℝ) (q : ℂ) :
    B.areaMarked r {q} = 0 ∧ ¬ IsProbabilityMeasure (B.randomMarked r {q}) := by
  have hz : (volume.restrict {q}) = 0 := Measure.restrict_eq_zero.mpr (measure_singleton q)
  have he : B.areaMarked r {q} = 0 := by simp [Ordinary.areaMarked,hz]
  refine ⟨he,fun h => ?_⟩
  have hu := h.measure_univ
  simp [Ordinary.randomMarked,he,ProbabilityTheory.cond] at hu

/-- Neither divergent endpoint becomes finite after randomizing the mark. -/
theorem both_poles {κ : ℝ} (B : Ordinary κ) (r : ℝ) :
    ∀ α ∈ ({√κ/2, Q (√κ) + 2/√κ} : Set ℝ),
      (∫⁻ p, ENNReal.ofReal (randomRadius p ^ (2 * delta (√κ) α - 2))
        ∂B.randomMarked r disk) = ∞ := by
  intro α ha
  obtain ⟨hc,hu,hp⟩ := disk_window
  rw [B.randomMarked_moment r hc hu hp]
  rcases ha with rfl|ha
  · simp
  rw [Set.mem_singleton_iff] at ha
  simp [ha]

end RandomChecks
