module
public import SLE.Cutoff
public import SLE.OrderedRadius
public import SLE.Alignment
public import SLE.Chart
public import Tests.Paths

/-! # What the hypotheses protect -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory SLE
open scoped ENNReal

namespace EndpointChecks

/-- The no-pause result applies on the genuine simple bubble support. -/
theorem clock_on_simple_roots {p q : Root} (hp : Thesis.Rooted.SimpleRoot p)
    (hq : Thesis.Rooted.SimpleRoot q) :
    Thesis.Rooted.forgetSpeed p = Thesis.Rooted.forgetSpeed q ↔
      ∃ σ : Clock, p.val.val = q.val.val.comp σ.val.toContinuousMap :=
  same_curve_iff_clock (noPause_of_simple hp) (noPause_of_simple hq)

def base : Plane := ⟨fun t => ((1-t.val:ℝ) : ℂ),by fun_prop⟩

def arch : Plane := ⟨fun t => (4:ℂ)*t.val*(1-t.val)*Complex.I,by fun_prop⟩

def bend (a : ℝ) : Plane := (a:ℂ) • base + arch

theorem bend_re (a : ℝ) (t : Time) : (bend a t).re = a * (1-t.val) := by
  simp [bend,base,arch]

def admissible (a : ℝ) (ha : 0 < a) : Arc :=
  ⟨bend a,by
    refine ⟨by simp [bend,base,arch],by simp [bend,base,arch],fun t => ⟨?_,?_⟩⟩
    · simp [bend,base,arch]
      exact mul_nonneg (mul_nonneg (by norm_num) t.property.1) (sub_nonneg.mpr t.property.2)
    intro h
    have he := congrArg Complex.re h
    rw [bend_re,Complex.I_re] at he
    have ht : t = 1 := Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha.ne')).symm
    simp [ht,bend,base,arch] at h
    exact Complex.I_ne_zero h.symm⟩

theorem admissible_simple (a : ℝ) (ha : 0 < a) : Function.Injective (admissible a ha).val := by
  intro t u h
  have he : (bend a t).re = (bend a u).re := congrArg Complex.re h
  rw [bend_re,bend_re] at he
  exact Subtype.ext (sub_right_injective (mul_left_cancel₀ ha.ne' he))

theorem arch_limit : Tendsto (fun n : ℕ =>
    observeArc (admissible (1/((n:ℝ)+1)) (by positivity))) atTop (𝓝 (quotientPath arch)) := by
  have ht : Tendsto (fun n : ℕ => bend (1/((n:ℝ)+1))) atTop (𝓝 arch) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have he : (0:ℂ) • base = (0:Plane) := by ext; simp
    simpa only [bend,Function.comp_def,Complex.ofReal_zero,he,zero_add] using
      (h.smul (tendsto_const_nhds (x := base))).add (tendsto_const_nhds (x := arch))
  exact (quotient_lipschitz.continuous.tendsto _).comp ht

/-- Weak convergence on the completion alone cannot guarantee the
existence of a lift supported on arcs avoiding i. -/
theorem arch_not_represented : ¬ ∃ p : Arc, observeArc p = quotientPath arch := by
  rintro ⟨p,hp⟩
  have hi : Complex.I ∈ curveTrace (quotientPath arch) := by
    rw [curveTrace_eq]
    exact ⟨⟨1/2,by constructor <;> norm_num⟩,by norm_num [arch]⟩
  rw [← hp,observeArc,curveTrace_eq] at hi
  obtain ⟨t,ht⟩ := hi
  exact (p.property.2.2 t).2 ht

def mass (t : ℝ) : FiniteMeasure ℝ := ⟨Measure.dirac t,inferInstance⟩

/-- Dropping the null-boundary condition fails even for point masses. -/
theorem boundary_matters :
    Tendsto (fun n : ℕ => mass (1/((n:ℝ)+1))) atTop (𝓝 (mass 0)) ∧
    ¬ Tendsto (fun n : ℕ => (mass (1/((n:ℝ)+1))).restrict (Ioi 0))
      atTop (𝓝 ((mass 0).restrict (Ioi 0))) := by
  constructor
  · apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    have he (a : ℝ) : (∫ x, F x ∂(mass a : Measure ℝ)) = F a := by
      change (∫ x, F x ∂Measure.dirac a) = _
      rw [integral_dirac]
    simp only [he]
    exact (F.continuous.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  intro hw
  have he := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw
    (1 : BoundedContinuousFunction ℝ ℝ)
  have hz (n : ℕ) : (1/((n:ℝ)+1)) ∈ Ioi (0:ℝ) := by show (0:ℝ) < _; positivity
  have eval (a : ℝ) : (∫ x, (1 : BoundedContinuousFunction ℝ ℝ) x
      ∂((mass a).restrict (Ioi 0) : Measure ℝ)) =
      (Ioi 0).indicator (fun _ => (1:ℝ)) a := by
    change (∫ _ in Ioi (0:ℝ), (1:ℝ) ∂Measure.dirac a) = _
    rw [← integral_indicator measurableSet_Ioi,integral_dirac]
  simp only [eval,indicator_of_mem (hz _),indicator_of_notMem (show (0:ℝ) ∉ Ioi 0 by simp)] at he
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)

/-- The diameter tail has the expected exponent even at a concrete scale. -/
theorem twice_diameter (B : Ordinary 2) :
    B.law 0 {x | 2 < diameter x} = ENNReal.ofReal (1/8) * B.law 0 {x | 1 < diameter x} := by
  rw [(B.diameter_mass (s := 2) two_pos).2.2]
  rw [show -(8/(2:ℝ)-1) = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  norm_num

theorem chart_without_inverse : extremalRadius (Metric.ball 0 1) 0 = 1 := by
  rw [radius_of_bijOn (z := 0) (f := id) differentiableOn_id (bijOn_id _) rfl]
  simp

end EndpointChecks
