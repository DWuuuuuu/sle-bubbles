module
public import SLE.Mark

/-! # Mathematical regression checks against the explicit thesis formulas -/
@[expose] public section
noncomputable section
open Set Real MeasureTheory SLE
open scoped ENNReal

namespace BubbleChecks

theorem half_plane_at_i : extremalRadius Thesis.Geometry.upper Complex.I = 2 := by
  open Thesis.Geometry Thesis.Rooted in
    have h : DifferentiableOn ℂ (cayley Complex.I) upper :=
      (differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _)
        (fun _ hz => chart_den (le_of_lt hz))
    rw [radius_of_chart original_hol at_zero (fun _ hz => original_pos hz)
      h (fun _ hz => cayley_into (by simp) hz)
      (fun _ hz => original_inverse hz) (fun _ hz => unpin (le_of_lt hz)),
      original_deriv.deriv]
    norm_num [norm_mul]

theorem both_poles {κ : ℝ} (B : Ordinary κ) :
    ∀ α ∈ ({√κ/2, Q (√κ) + 2/√κ} : Set ℝ),
      (∫⁻ x, ENNReal.ofReal ((planarRadius x / 2) ^ (2 * delta (√κ) α - 2))
        ∂(ProbabilityTheory.cond B.lift encloses)) = ∞ := by
  intro α ha
  rw [B.moment]
  rcases ha with rfl|ha
  · simp
  rw [Set.mem_singleton_iff] at ha
  simp [ha]

/-- At both zero powers the integrand is identically one and the Gamma
side of the identity must evaluate to one as well. -/
theorem zero_powers {κ : ℝ} (B : Ordinary κ) {α : ℝ}
    (ha : α = √κ ∨ α = 4/√κ) :
    2 * delta (√κ) α - 2 = 0 ∧
    ENNReal.ofReal (Real.Gamma (2*α/√κ-1) * Real.Gamma (8/κ+1-2*α/√κ) /
      Real.Gamma (8/κ-1)) = 1 := by
  have hg := B.driver_pos
  have hd : 2 * delta (√κ) α - 2 = 0 := by
    rcases ha with rfl|rfl <;> unfold delta Q <;> field_simp <;> ring
  refine ⟨hd,?_⟩
  have := B.conditioned
  have hm := B.moment α
  rw [hd] at hm
  simp only [Real.rpow_zero,ENNReal.ofReal_one,lintegral_const,measure_univ,one_mul] at hm
  split at hm
  · exact hm.symm
  exact False.elim (ENNReal.one_ne_top hm)

/-- Thesis check at κ = 2 with a genuinely nonconstant power. -/
theorem quarter_moment (B : Ordinary 2) :
    (∫⁻ x, ENNReal.ofReal ((planarRadius x / 2) ^ (1/4 : ℝ))
      ∂(ProbabilityTheory.cond B.lift encloses)) = ENNReal.ofReal (1/2) := by
  let g := √2
  have hg : 0 < g := by unfold g; positivity
  have hk : g^2 = 2 := sq_sqrt (by norm_num)
  have he : 2*(3*g/2)/g = 3 := by field_simp
  have hw : g/2 < 3*g/2 ∧ 3*g/2 < Q g + 2/g := by
    unfold Q
    constructor
    · linarith
    · field_simp
      nlinarith
  have hd : 2 * delta g (3*g/2) - 2 = 1/4 := by
    unfold delta Q
    field_simp
    nlinarith
  have g2 : Real.Gamma 2 = 1 := by simp
  have g3 : Real.Gamma 3 = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num [Nat.factorial]
  have hm := B.moment (3*g/2)
  change (∫⁻ x, ENNReal.ofReal ((planarRadius x / 2) ^ (2 * delta g (3*g/2) - 2))
      ∂(ProbabilityTheory.cond B.lift encloses)) = _ at hm
  rw [ite_eq_left hw,hd,he] at hm
  norm_num [g2,g3] at hm
  exact hm

theorem norm_eight_thirds : normalization (8/3) = ENNReal.ofReal (1/4) := by
  rw [normalization,show 8/(8/3:ℝ) - 1 = 2 by norm_num,Thesis.Angle.special]

theorem vertical_profile (B : Ordinary (8/3)) (r y : ℝ) (hy : 0 < y) :
    B.law r (E ((r : ℂ) + (y : ℂ) * Complex.I)) = ENNReal.ofReal (1 / (4 * y^2)) := by
  have hz : 0 < ((r : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
  have hw : weight r ((r : ℂ) + (y : ℂ) * Complex.I) = 1/y := by
    simp [weight, abs_of_pos hy]
    field_simp
  unfold weight at hw
  rw [B.enclosure_mass r hz,norm_eight_thirds,show 8/(8/3:ℝ) - 1 = 2 by norm_num,hw,
      Real.rpow_two, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp

theorem off_axis (B : Ordinary (8/3)) (r : ℝ) :
    B.law r (E ((r:ℂ) + (3 + 4 * Complex.I))) = ENNReal.ofReal (4/625) := by
  have hq : 0 < ((r:ℂ) + (3 + 4 * Complex.I)).im := by norm_num
  rw [B.enclosure_mass r hq,norm_eight_thirds,show 8/(8/3:ℝ) - 1 = 2 by norm_num,
    Real.rpow_two,← ENNReal.ofReal_mul (by norm_num)]
  norm_num [Complex.sq_norm,Complex.normSq_apply]

theorem off_axis_transport (B : Ordinary (8/3)) (r : ℝ) :
    (B.marked r ((r:ℂ) + (3 + 4 * Complex.I))).map (pinnedAt r ((r:ℂ) + (3 + 4 * Complex.I))) =
      ProbabilityTheory.cond (B.law 0) (E Complex.I) :=
  B.marked_pin r (by norm_num)

end BubbleChecks
