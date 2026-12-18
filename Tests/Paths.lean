module
public import SLE.Transfer
public import SLE.Radius
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt

/-! # Deterministic checks with no stochastic Loewner development -/
@[expose] public section
noncomputable section
open SLE Set MeasureTheory Filter Topology

namespace PathChecks

def segment : Plane := ⟨fun t => (t.val : ℂ),
  Complex.continuous_ofReal.comp continuous_subtypeVal⟩

def squareHomeo : Time ≃ₜ Time where
  toFun t := ⟨(t:ℝ)^2, by rw [sq]; exact unitInterval.mul_mem t.2 t.2⟩
  invFun t := ⟨Real.sqrt t.val, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr t.2.2⟩
  left_inv t := Subtype.ext (Real.sqrt_sq t.2.1)
  right_inv t := Subtype.ext (Real.sq_sqrt t.2.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def squareClock : Clock :=
  ⟨squareHomeo,Subtype.ext (by change (0:ℝ)^2 = 0; norm_num),
    Subtype.ext (by change (1:ℝ)^2 = 1; norm_num)⟩

def retimed := segment.comp squareClock.val.toContinuousMap
def midpoint (p : Plane) := (p ⟨1/2,by constructor <;> norm_num⟩).re

theorem same_curve : quotientPath retimed = quotientPath segment :=
  reparametrize segment squareClock

theorem midpoint_fails : ¬RelativeTest quotientPath midpoint := by
  intro h
  have he := h.eq_of_eq same_curve
  change ((1/2 : ℝ)^2) = 1/2 at he
  norm_num at he

def backwards := segment.comp unitInterval.symmHomeomorph.toContinuousMap

theorem same_image : range backwards = range segment := by
  change range (segment ∘ unitInterval.symmHomeomorph) = _
  exact unitInterval.symmHomeomorph.surjective.range_comp segment

theorem reverse_separated : 1 ≤ dist (quotientPath segment) (quotientPath backwards) := by
  rw [curve_distance]
  apply le_ciInf
  intro σ
  apply le_trans _ (ContinuousMap.dist_apply_le_dist (f := segment)
    (g := backwards.comp σ.val.toContinuousMap) 0)
  change 1 ≤ dist (segment 0) (backwards (σ.val 0))
  rw [σ.property.1]
  change 1 ≤ dist ((0:ℝ) : ℂ) (((1:ℝ)-0 : ℝ) : ℂ)
  simp

theorem constant_off_origin :
    diameter (quotientPath (ContinuousMap.const Time (1:ℂ))) <
      extent (quotientPath (ContinuousMap.const Time (1:ℂ))) := by
  rw [diameter_eq,extent_eq,pathDiameter]
  simp

/-- Pushforwards of the two point masses agree even though the midpoint changes. -/
def point (p : Plane) : FiniteMeasure Plane := ⟨Measure.dirac p,inferInstance⟩

theorem point_convergence :
    Tendsto (fun _ : ℕ => (point retimed).map quotientPath) atTop
      (𝓝 ((point segment).map quotientPath)) := by
  have e : (point retimed).map quotientPath = (point segment).map quotientPath := by
    apply Subtype.ext
    change (Measure.dirac retimed).map quotientPath = (Measure.dirac segment).map quotientPath
    rw [Measure.map_dirac' quotient_lipschitz.continuous.measurable,
      Measure.map_dirac' quotient_lipschitz.continuous.measurable,same_curve]
  rw [e]
  exact tendsto_const_nhds

theorem invariant_integral {f : Plane → ℝ} {C : ℝ} (hf : Continuous f)
    (hC : ∀ x, ‖f x‖ ≤ C)
    (hinv : ∀ p : Plane, ∀ σ : Clock, f (p.comp σ.val.toContinuousMap) = f p) :
    Tendsto (fun _ : ℕ => ∫ x, f x ∂(point retimed : Measure Plane)) atTop
      (𝓝 (∫ x, f x ∂(point segment : Measure Plane))) :=
  integral_tendsto_of_invariant (μ := fun _ => point retimed) (ν := point segment)
    hf hC hinv point_convergence

theorem disk_at_zero : extremalRadius (Metric.ball 0 1) 0 = 1 := by
  rw [radius_of_chart (z := 0) (f := id) (g := id) differentiableOn_id rfl (fun _ h => h)
      differentiableOn_id (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl)]
  simp

end PathChecks
