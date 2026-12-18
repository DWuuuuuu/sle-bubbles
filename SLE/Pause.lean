module
public import SLE.Curve
public import Mathlib.Tactic.NormNum

/-! # Weakly increasing time changes
Adapted from the terminal-pause construction in Stage 8. A continuous
nondecreasing map fixing both ends may have flat intervals of any length.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric

namespace SLE

theorem approximate_clock (τ : C(Time, Time)) (hτ : Monotone τ) (h₀ : τ 0 = 0) (h₁ : τ 1 = 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ σ : Clock, ∀ t, dist (τ t) (σ.val t) < ε := by
  obtain ⟨d,hd,hle⟩ := exists_between (lt_min hε one_pos)
  obtain ⟨hdε,hd₁⟩ := lt_min_iff.mp hle
  let f : Time → Time := fun t => ⟨(1-d)*(τ t).val+d*t.val,by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) (τ t).2.1) (mul_nonneg hd.le t.2.1)
    nlinarith [(τ t).2.2,t.2.2]⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtypeVal.comp τ.continuous)).add
      (continuous_const.mul continuous_subtypeVal)) _
  have hf₀ : f 0 = 0 := by ext; simp [f,h₀]
  have hf₁ : f 1 = 1 := by ext; simp [f,h₁]
  have hm : StrictMono f := by
    intro s t hst
    have hv : (τ s).val ≤ (τ t).val := hτ hst.le
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-d))
      (mul_lt_mul_of_pos_left (show s.val < t.val from hst) hd)
  have hs : Function.Surjective f := by
    intro t
    apply intermediate_value_univ 0 1 hf
    rw [hf₀,hf₁]
    exact ⟨t.2.1,t.2.2⟩
  refine ⟨⟨(hm.orderIsoOfSurjective f hs).toHomeomorph,hf₀,hf₁⟩,fun t => ?_⟩
  change dist (τ t).val ((1-d)*(τ t).val+d*t.val) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith [t.2.1,t.2.2,(τ t).2.1,(τ t).2.2]

/-- Inserting arbitrary pauses preserves the ordered curve. -/
theorem reparametrize_monotone (p : Plane) (τ : C(Time, Time)) (hτ : Monotone τ)
    (h₀ : τ 0 = 0) (h₁ : τ 1 = 1) : quotientPath (p.comp τ) = quotientPath p := by
  by_contra h
  let d := dist (quotientPath (p.comp τ)) (quotientPath p)
  have hd : 0 < d := dist_pos.mpr h
  obtain ⟨δ,hδ,near⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) (d/2) (half_pos hd)
  obtain ⟨σ,hσ⟩ := approximate_clock τ hτ h₀ h₁ hδ
  have hle : d ≤ d/2 := by
    have e : d = frechet (p.comp τ) p := curve_distance _ _
    nth_rw 1 [e]
    apply (frechet_le _ _ σ).trans
    apply (ContinuousMap.dist_le (f := p.comp τ) (g := p.comp σ.val.toContinuousMap)
      (half_pos hd).le).mpr
    exact fun t => (near (hσ t)).le
  linarith

end SLE
