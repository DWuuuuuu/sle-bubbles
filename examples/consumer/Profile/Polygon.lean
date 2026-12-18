module
public import SLE.Transfer
public import SLE.Pause
public import Mathlib.Tactic.NormNum

/-! # An independent example using only the deterministic curve and measure API
A triangle has the same trace and endpoints when reversed. The two traversals
are separated by the ordered metric, whereas inserting a pause is invisible.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology SLE

namespace Profile.Polygon

def first : Time := ⟨1/3, by constructor <;> norm_num⟩
def second : Time := ⟨2/3, by constructor <;> norm_num⟩
def x (t : Time) := max 0 (min (3*t.val) (2-3*t.val))
def y (t : Time) := max 0 (min (3*t.val-1) (3-3*t.val))

/-- Polygonal loop through 0, 1, i and 0 in that order. -/
def triangle : Plane :=
  ⟨fun t => (x t : ℂ) + (y t : ℂ)*Complex.I,by unfold x y; fun_prop⟩

theorem vertices : triangle 0 = 0 ∧ triangle first = 1 ∧
    triangle second = Complex.I ∧ triangle 1 = 0 := by
  norm_num [triangle,x,y,first,second]

def reverse := triangle.comp unitInterval.symmHomeomorph.toContinuousMap

theorem same_trace : range reverse = range triangle := by
  change range (triangle ∘ unitInterval.symmHomeomorph) = _
  exact unitInterval.symmHomeomorph.surjective.range_comp triangle

theorem same_ends : reverse 0 = triangle 0 ∧ reverse 1 = triangle 1 := by
  change triangle (unitInterval.symmHomeomorph 0) = _ ∧ triangle (unitInterval.symmHomeomorph 1) = _
  simp [vertices.1,vertices.2.2.2]

theorem reverse_separated : 1/2 ≤ dist (quotientPath triangle) (quotientPath reverse) := by
  rw [curve_distance]
  apply le_ciInf
  intro σ
  have hlt : first < second := by
    change (1:ℝ)/3 < 2/3
    norm_num
  have ht : (σ.val first).val < (σ.val second).val :=
    (clock_order σ.val).mp σ.property hlt
  have bound (t : Time) : ‖triangle t - reverse (σ.val t)‖ ≤
      dist triangle (reverse.comp σ.val.toContinuousMap) := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := triangle)
      (g := reverse.comp σ.val.toContinuousMap) t
  rcases le_total (σ.val first).val (1/2) with h|h
  · have hle : x (unitInterval.symmHomeomorph (σ.val first)) ≤ 1/2 := by
      apply max_le (by norm_num)
      apply min_le_of_right_le
      change 2-3*(1-(σ.val first).val) ≤ 1/2
      linarith
    refine le_trans ?_ ((Complex.re_le_norm _).trans (bound first))
    rw [vertices.2.1]
    norm_num [reverse,triangle] at hle ⊢
    linarith
  have hle : y (unitInterval.symmHomeomorph (σ.val second)) ≤ 1/2 := by
    apply max_le (by norm_num)
    apply min_le_of_left_le
    change 3*(1-(σ.val second).val)-1 ≤ 1/2
    linarith
  refine le_trans ?_ ((Complex.im_le_norm _).trans (bound second))
  rw [vertices.2.2.1]
  norm_num [reverse,triangle] at hle ⊢
  linarith

/-- Run twice as fast, then wait at the origin. -/
def pause : C(Time,Time) :=
  ⟨fun t => ⟨min (2*t.val) 1,le_min (by linarith [t.property.1]) zero_le_one,
    min_le_right _ _⟩,by fun_prop⟩

theorem paused (p : Plane) : quotientPath (p.comp pause) = quotientPath p := by
  refine reparametrize_monotone p pause ?_ ?_ ?_
  · intro a b hab
    exact min_le_min (mul_le_mul_of_nonneg_left (show a.val ≤ b.val from hab) zero_le_two) le_rfl
  · ext
    norm_num [pause]
  · ext
    norm_num [pause]

theorem no_single_clock : ¬ ∃ σ : Clock, triangle.comp pause =
    triangle.comp σ.val.toContinuousMap := by
  rintro ⟨σ,he⟩
  have h0 : triangle (σ.val second) = 0 := by
    change (triangle.comp σ.val.toContinuousMap) second = 0
    rw [← he,ContinuousMap.comp_apply,show pause second = 1 by ext; norm_num [pause,second]]
    exact vertices.2.2.2
  have hv : ∀ u : Time, triangle u = 0 → u = 0 ∨ u = 1 := by
    intro u hu
    have hx := congrArg Complex.re hu
    have hy := congrArg Complex.im hu
    simp [triangle,x,y] at hx hy
    by_cases h : u.val = 0
    · exact Or.inl (Subtype.ext h)
    right
    apply Subtype.ext
    change u.val = 1
    have hpos := lt_of_le_of_ne u.property.1 (Ne.symm h)
    rcases hx with h|h <;> rcases hy with k|k <;> linarith [u.property.2]
  rcases hv _ h0 with h|h
  · have e := σ.val.injective (h.trans σ.property.1.symm)
    have heq := congrArg Subtype.val e
    norm_num [second] at heq
  have e := σ.val.injective (h.trans σ.property.2.symm)
  have heq := congrArg Subtype.val e
  norm_num [second] at heq

def point (p : Plane) : FiniteMeasure Plane := ⟨Measure.dirac p,inferInstance⟩

def approximant (n : ℕ) : Plane := ((1 + 1/((n:ℝ)+1)) • triangle).comp pause

/-- Strictly larger triangles with a terminal pause converge after forgetting speed. -/
theorem weak_triangles :
    Tendsto (fun n => (point (approximant n)).map quotientPath) atTop
      (𝓝 ((point triangle).map quotientPath)) := by
  have ht : Tendsto (fun n : ℕ => (1 + 1/((n:ℝ)+1)) • triangle) atTop (𝓝 triangle) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat).smul (tendsto_const_nhds (x := triangle))
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have he (p : Plane) : (∫ c, F c ∂((point p).map quotientPath : Measure Curve)) =
      F (quotientPath p) := by
    rw [FiniteMeasure.toMeasure_map,integral_map quotient_lipschitz.continuous.measurable.aemeasurable
      F.continuous.measurable.aestronglyMeasurable]
    change (∫ p, F (quotientPath p) ∂Measure.dirac p) = _
    rw [integral_dirac]
  simp only [he,approximant,paused]
  exact ((F.continuous.comp quotient_lipschitz.continuous).tendsto _).comp ht

/-- Any bounded continuous clock-invariant path test works for this sequence. -/
theorem triangle_test {f : Plane → ℝ} {C : ℝ} (hf : Continuous f) (hb : ∀ p, ‖f p‖ ≤ C)
    (hi : ∀ p : Plane, ∀ σ : Clock, f (p.comp σ.val.toContinuousMap) = f p) :
    Tendsto (fun n => ∫ p, f p ∂(point (approximant n) : Measure Plane)) atTop
      (𝓝 (∫ p, f p ∂(point triangle : Measure Plane))) :=
  integral_tendsto_of_invariant (μ := fun n => point (approximant n)) (ν := point triangle)
    hf hb hi weak_triangles

/-- The timed representatives stay uniformly far from the limiting representative. -/
theorem timed_separation (n : ℕ) : 1 ≤ dist (approximant n) triangle := by
  apply le_trans _ (ContinuousMap.dist_apply_le_dist (f := approximant n) (g := triangle) second)
  rw [approximant,ContinuousMap.comp_apply,show pause second = 1 by ext; norm_num [pause,second],
    smul_apply,vertices.2.2.2,vertices.2.2.1]
  simp

#print axioms triangle_test
#print axioms reverse_separated
#print axioms no_single_clock
#print axioms timed_separation

end Profile.Polygon
