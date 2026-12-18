module
public import SLE.Internal.BoundaryHitting

-- Source: Stage10/Distortion.lean
/-! # Local distortion on a disk whose image avoids the negative ray -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {f : ℂ → ℂ} {d : ℝ} {z : ℂ}

theorem ratio_bound (hf : Across f 1 d) (hd : 0 < d) (hz : ‖z-1‖ ≤ d/16) :
    ‖f z - f 1‖ ≤ (32 * ‖f 1‖ / d) * ‖z-1‖ := by
  let F := fun u => f 1 - f (1+u)
  have hm : MapsTo (fun u : ℂ => 1+u) (ball 0 (d/8)) (ball 1 d) := by
    intro u hu
    simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] at hu ⊢
    linarith
  have hh : DifferentiableOn ℂ F (ball 0 (d/8)) :=
    (differentiableOn_const _).sub (hf.hol.comp (by fun_prop) hm)
  have hp : 0 < ‖f 1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hf.slit (mem_ball_self hd)))
  have hr : MapsTo F (ball 0 (d/8)) {w | w.re ≤ ‖f 1‖} := by
    intro u hu
    have ha := hf.near hd (z := 1+u) (by simpa [mem_ball,dist_eq_norm] using hu)
    change (f 1 - f (1+u)).re ≤ _
    rw [Complex.sub_re]
    exact (sub_le_self _ ha.le).trans (Complex.re_le_norm _)
  have hx : ‖z-1‖ < d/8 := by linarith
  have h := Complex.borelCaratheodory_zero hp hh hr (by positivity)
    (mem_ball_zero_iff.mpr hx) (by simp [F])
  rw [show F (z-1) = f 1 - f z by simp [F],norm_sub_rev] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by linarith) hd).mpr
  linarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg hp.le (norm_nonneg (z-1)))]

theorem ratio_slope (hf : Across f 1 d) (hd : 0 < d) :
    ‖deriv f 1‖ ≤ 32 * ‖f 1‖ / d := by
  have he := (hf.hol.differentiableAt (ball_mem_nhds _ hd)).hasDerivAt
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp he).norm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (1:ℂ) (show 0 < d/16 by positivity))] with w hw hb
  rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr
    (show w ≠ 1 from hw)))]
  exact ratio_bound hf hd (le_of_lt (by simpa [mem_ball,dist_eq_norm] using hb))

theorem reciprocal_across (hf : Across f 1 d) :
    Across (fun z => (f z)⁻¹) 1 d := by
  obtain ⟨x,hx,he⟩ := hf.positive
  refine ⟨hf.hol.inv (fun _ hz => Complex.slitPlane_ne_zero (hf.slit hz)),
    ⟨x⁻¹,inv_pos.mpr hx,by rw [he,Complex.ofReal_inv]⟩,fun z hz => ?_⟩
  have h := hf.slit hz
  have hn := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero h)
  simp only [Complex.mem_slitPlane_iff,Complex.inv_re,Complex.inv_im] at h ⊢
  exact h.imp (fun h => div_pos h hn) (fun h => div_ne_zero (neg_ne_zero.mpr h) hn.ne')

end Thesis.Compactness

end
end

-- Source: Stage10/Slope.lean
/-! # The divided difference of the Loewner map at one avoids the negative ray -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem one_domain (hb : Simple b) (ht : 0 ≤ t) : (1:ℂ) ∈ Domain b t := by
  simpa using hb.real 1 one_ne_zero t ht

theorem real_value (hb : Simple b) (ht : 0 ≤ t) (hz : z ∈ Domain b t) (hi : z.im = 0) :
    (G b t z).im = 0 := by simpa using (stays_real hb.cont ht hz).mpr hi

theorem real_slope (hb : Simple b) (ht : 0 ≤ t) (hz : z ∈ Domain b t) (hi : z.im = 0)
    (hn : z ≠ 1) : 0 < (slope (G b t) 1 z).re ∧ (slope (G b t) 1 z).im = 0 := by
  let f := fun s => slope (G b s) 1 z
  have hu := one_domain hb ht
  have hc : ContinuousOn f (Icc 0 t) := by
    simp only [f,slope_def_field]
    exact ((solved hz hb.cont).cont.sub (solved hu hb.cont).cont).div_const _
  have him (s) (hs : s ∈ Icc 0 t) : (f s).im = 0 := by
    simp [f,slope_def_field,Complex.div_im,hi,real_value hb hs.1 (earlier hz hs.2) hi,
      real_value hb hs.1 (earlier hu hs.2) Complex.one_im]
  refine ⟨?_,him t (right_mem_Icc.mpr ht)⟩
  have h₀ : (f 0).re = 1 := by
    simp [f,G_zero,slope_def_field,div_self (sub_ne_zero.mpr hn)]
  by_contra! he
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc' ht hc.re
    (show (0:ℝ) ∈ Icc (f t).re (f 0).re from ⟨he,zero_le_one.trans h₀.ge⟩)
  have hh : f s = 0 := Complex.ext h (him s hs)
  rw [show f s = _ from slope_def_field (G b s) 1 z,div_eq_zero_iff] at hh
  exact hn (LoewnerFlow.injective hb.cont hs.1 (earlier hz hs.2) (earlier hu hs.2)
    (sub_eq_zero.mp (hh.resolve_right (sub_ne_zero.mpr hn))))

theorem real_deriv (hb : Simple b) (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ deriv (G b t) 1 = (c:ℂ) := by
  have hn := regular hb.cont ht (one_domain hb ht)
  have hd := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  have hl := (hasDerivAt_iff_tendsto_slope.mp hd).comp (step_limit 1)
  have he (n : ℕ) := real_slope hb ht (z := stepPoint 1 n)
    (by simpa [stepPoint] using hb.real (1+layer n) (by have := layer_pos n; positivity) t ht)
    (by simp [stepPoint]) (by simp [stepPoint,(layer_pos n).ne'])
  have h₀ : 0 ≤ (deriv (G b t) 1).re :=
    ge_of_tendsto hl.re (Eventually.of_forall fun n => (he n).1.le)
  have h₁ : (deriv (G b t) 1).im = 0 := tendsto_nhds_unique hl.im
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).2.symm))
  exact ⟨_,h₀.lt_of_ne (fun h => hn (Complex.ext h.symm h₁)),Complex.ext rfl h₁⟩

theorem slit_slope (hb : Simple b) (ht : 0 ≤ t) (hz : z ∈ Domain b t) :
    dslope (G b t) 1 z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : z = 1
  · obtain ⟨c,hc,he⟩ := real_deriv hb ht
    rw [h,dslope_same,he]
    exact Or.inl hc
  rw [dslope_of_ne _ h]
  by_cases hi : z.im = 0
  · exact Or.inl (real_slope hb ht hz hi h).1
  refine or_iff_not_imp_right.mpr ?_
  intro hs
  have he : slope (G b t) 1 z * (z-1) = G b t z - G b t 1 := by
    rw [slope_def_field,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  obtain ⟨n,hn⟩ := hz
  obtain ⟨f,-,-,hf⟩ := height_formula n hb.cont z
  have hh := congrArg Complex.im he
  simp only [Complex.mul_im,Complex.sub_im,not_not.mp hs,Complex.one_im,zero_mul,sub_zero,
    add_zero,hn.eq_sol hb.cont (right_mem_Icc.mpr ht),hf,
    real_value hb ht (one_domain hb ht) Complex.one_im] at hh
  rw [mul_comm] at hh
  rw [mul_left_cancel₀ hi hh]
  exact Real.exp_pos _

end Thesis.Compactness

end
end

-- Source: Stage10/Chart.lean
/-! # Uniform distortion at one up to the first entrance -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

def clearance (b : ℝ → ℝ) (d t : ℝ) :=
  ∀ v ∈ Icc 0 t, d ≤ ‖trace b v - 1‖

theorem clear_ball (hb : Simple b) (ht : 0 ≤ t) (hd : d ≤ 1)
    (hc : clearance b d t) : ball (1:ℂ) d ⊆ Domain b t := by
  have hl (z : ℂ) (hz : ‖z-1‖ < d) (hi : 0 ≤ z.im) : z ∈ Domain b t := by
    rcases hi.eq_or_lt with he|he
    · have hh : (z.re:ℂ) = z := Complex.ext rfl he
      have hn : z.re ≠ 0 := by
        intro h
        rw [h,Complex.ofReal_zero] at hh
        rw [← hh,zero_sub,norm_neg,norm_one] at hz
        exact hd.not_gt hz
      exact hh ▸ hb.real _ hn t ht
    have h : z ∈ surviving b t := by
      rw [hb.cuts _ ht]
      refine ⟨he,?_⟩
      rintro ⟨v,hv,rfl⟩
      exact hz.not_ge (hc v hv)
    exact h.2
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  rcases le_total 0 z.im with hi|hi
  · exact hl z hz hi
  have hv : ‖conj z-1‖ < d := by
    rw [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
    exact hz
  simpa using reflected hb.cont ht (hl _ hv (by simpa))

def spanAt (b : ℝ → ℝ) (t : ℝ) := (G b t 1 - b t).re

theorem span_eq (hb : Simple b) (ht : 0 ≤ t) :
    G b t 1 - b t = (spanAt b t:ℂ) :=
  Complex.ext rfl ((stays_real hb.cont ht (one_domain hb ht)).mpr Complex.one_im)

theorem span_pos (hb : Simple b) (ht : 0 ≤ t) : 0 < spanAt b t := by
  have h := side_sign hb.cont hb.start ht (one_domain hb ht)
    (show 0 < (1:ℝ)*(1:ℂ).re by simp)
  simpa [Complex.mem_slitPlane_iff,span_eq hb ht] using h

theorem derivative_bound (hb : Simple b) (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : clearance b d t) :
    ‖deriv (G b t) 1‖ ≤ 32 * spanAt b t / d := by
  have hu := clear_ball hb ht hd' hc
  have hh : Across (fun z => G b t z - b t) 1 d := by
    refine ⟨((holomorphic hb.cont ht).mono hu).sub (differentiableOn_const _),
      ⟨_,span_pos hb ht,span_eq hb ht⟩,fun z hz => ?_⟩
    have hs := (Complex.abs_re_le_norm (z-1)).trans_lt
      (show ‖z-1‖ < 1 from (mem_ball_iff_norm.mp hz).trans_le hd')
    rw [Complex.sub_re,Complex.one_re] at hs
    simpa using side_sign hb.cont hb.start ht (hu hz)
      (show 0 < (1:ℝ)*z.re by linarith [(abs_lt.mp hs).1])
  have he := ratio_slope hh hd
  rw [deriv_sub_const,span_eq hb ht,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (span_pos hb ht)] at he
  exact he

theorem slope_chart (hb : Simple b) (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : clearance b d t) : Across (dslope (G b t) 1) 1 d := by
  have hu := clear_ball hb ht hd' hc
  exact ⟨(Complex.differentiableOn_dslope (ball_mem_nhds _ hd)).mpr
    ((holomorphic hb.cont ht).mono hu),by rw [dslope_same]; exact real_deriv hb ht,
    fun _ hz => slit_slope hb ht (hu hz)⟩

end Thesis.Compactness

end
end

-- Source: Stage10/Time.lean
/-! # Matching the two capacity times after restarting -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

theorem time_strict (hl : v < w) (hw : w.val < 1) : toTime v.val < toTime w.val := by
  have hl' : v.val < w.val := hl
  rw [toTime,toTime,max_eq_right v.property.1,max_eq_right w.property.1,
    div_lt_div_iff₀ (sub_pos.mpr (hl'.trans hw)) (sub_pos.mpr hw)]
  linarith

def stamp (u : ℝ) : Time :=
  ⟨max 0 u/(max 0 u+1),div_nonneg (le_max_left _ _) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

theorem stamp_lt (u : ℝ) : (stamp u).val < 1 :=
  (div_lt_one (by positivity : 0 < max 0 u+1)).mpr (by linarith)

theorem time_stamp (hu : 0 ≤ u) : toTime (stamp u).val = u := by
  rw [toTime,max_eq_right (stamp u).property.1,div_eq_iff (sub_pos.mpr (stamp_lt _)).ne']
  simp only [stamp,max_eq_right hu]
  field_simp
  ring

theorem stamp_mono : Monotone stamp := by
  intro u v huv
  change max 0 u/(max 0 u+1) ≤ max 0 v/(max 0 v+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [max_le_max (le_refl 0) huv]

def resync (t x : ℝ) (v : Time) : Time :=
  if v.val < 1 then stamp ((toTime v.val - t)/x^2) else 1

theorem resync_mono (t x : ℝ) : Monotone (resync t x) := by
  intro v w hvw
  rcases hvw.eq_or_lt with hh|hh
  · rw [hh]
  by_cases hw : w.val < 1
  · rw [resync,resync,ite_eq_left hw,ite_eq_left (lt_trans (show v.val < w.val from hh) hw)]
    exact stamp_mono (div_le_div_of_nonneg_right (sub_le_sub (time_strict hh hw).le (le_refl t))
      (sq_nonneg _))
  · rw [resync,resync,ite_eq_right hw]
    exact (resync t x v).property.2

def spot (b : ℝ → ℝ) (r u : ℝ) := (r:ℂ)/(1-trace b u)

def Follows (q : Arc) (b : ℝ → ℝ) (r : ℝ) :=
  ∀ v : Time, v.val < 1 → q.val v = spot b r (toTime v.val)

theorem follows (hb : Simple b) (hr : 0 < r)
    (hq : ∀ v, q.val v = original (chord b r v)) : Follows q b r := by
  intro v hv
  rw [hq,plane_point hb hr,ite_eq_left hv]
  rfl

theorem spot_norm (hr : 0 < r) (b : ℝ → ℝ) (u : ℝ) :
    ‖spot b r u‖ = r/‖trace b u-1‖ := by
  rw [spot,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_sub_rev]

end Thesis.Compactness

end
end

-- Source: Stage10/Past.lean
/-! # The observed tip and the positive restart scale are adapted -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

def SizeAt (B : ℝ≥0 → Ω → ℝ) (g r t : ℝ) (w : Ω) := ‖spot (drive B g w) r t‖

theorem tip_past (h : Driver P B) (ht : 0 ≤ t) (hy : 0 < y) (g : ℝ) :
    Measurable[past B h.meas t] (fun w => tipAt (drive B g w) t y) := by
  have hd (s) (hs : s ≤ t) : Measurable[past B h.meas t] (fun w => drive B g w s) :=
    measurable_const.mul (((adapted_raw h.meas s).measurable).mono
      ((past B h.meas).mono hs) le_rfl)
  have hh (w) := tip_eq (h.scaled g w) ht hy
  simp_rw [hh]
  have hc := h.scaled g
  let _ := past B h.meas t
  exact (Complex.continuous_ofReal.measurable.comp (hd t le_rfl)).add
    (back_eval (fun w => turn_cont (hc w) t)
      (fun s hs => (hd _ (sub_le_self t hs.1)).sub (hd t le_rfl)) _
      (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩))

theorem size_past (h : Driver P B) (hs : ∀ w, Simple (drive B g w))
    (ht : 0 ≤ t) (r : ℝ) : Measurable[past B h.meas t] (SizeAt B g r t) := by
  have hm' (n) := tip_past h ht (layer_pos n) g
  let _ := past B h.meas t
  have he : Tendsto layer atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall layer_pos⟩
  have hm : Measurable (fun w => trace (drive B g w) t) :=
    measurable_of_tendsto_metrizable hm'
      (tendsto_pi_nhds.mpr fun w => ((hs w).extends_tip.limit ht).comp he)
  exact (measurable_const.div (measurable_const.sub hm)).norm

def stretch (B : ℝ≥0 → Ω → ℝ) (g t : ℝ) (w : Ω) := spanAt (drive B g w) t

theorem stretch_past (h : Driver P B) (hs : ∀ w, Simple (drive B g w))
    (ht : 0 ≤ t) : Measurable[past B h.meas t] (stretch B g t) := by
  have hm' (n) := h.adapted g n 1 t
  have hb := (adapted_raw h.meas t).measurable
  let _ := past B h.meas t
  have hm : Measurable (fun w => G (drive B g w) t 1) := by
    apply measurable_of_tendsto_metrizable hm'
    apply tendsto_pi_nhds.mpr
    intro w
    obtain ⟨n,hn⟩ := one_domain (hs w) ht
    rw [hn.eq_sol (hs w).cont (right_mem_Icc.mpr ht)]
    exact tendsto_nhds_of_eventually_eq (hn.stable (hs w).cont (right_mem_Icc.mpr ht))
  have hh : Measurable (fun w => drive B g w t) :=
    measurable_const.mul hb
  exact Complex.continuous_re.measurable.comp (hm.sub (Complex.continuous_ofReal.measurable.comp hh))

end Thesis.Compactness

end
end

-- Source: Stage10/Transport.lean
/-! # A pointwise comparison after the change to the planar chord -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

def transport (b : ℝ → ℝ) (t r : ℝ) (z : ℂ) :=
  (r:ℂ) * deriv (G b t) 1 / (G b t 1 - G b t z)

theorem transport_error (hb : Simple b) (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : clearance b d t) (hr : 0 < r) (hn : z ≠ 1) (hz : ‖z-1‖ ≤ d/16) :
    ‖transport b t r z - (r:ℂ)/(1-z)‖ ≤ 32*r/d := by
  have hf := slope_chart hb ht hd hd' hc
  have hs := ratio_bound (reciprocal_across hf) hd hz
  rw [dslope_same,norm_inv] at hs
  have hu := regular hb.cont ht (one_domain hb ht)
  have hm : G b t 1 - G b t z ≠ 0 := by
    have hz' := clear_ball hb ht hd' hc (mem_ball_iff_norm.mpr (show ‖z-1‖ < d by linarith))
    exact sub_ne_zero.mpr fun he => hn (LoewnerFlow.injective hb.cont ht hz' (one_domain hb ht) he.symm)
  have he : transport b t r z - (r:ℂ)/(1-z) = (r:ℂ)/(1-z) * deriv (G b t) 1 *
      ((dslope (G b t) 1 z)⁻¹ - (deriv (G b t) 1)⁻¹) := by
    rw [transport,dslope_of_ne _ hn,slope_def_field,inv_div,
      show G b t z - G b t 1 = -(G b t 1 - G b t z) by abel]
    have := sub_ne_zero.mpr hn.symm
    field_simp
    ring
  rw [he,norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  have hz0 : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have : 0 < ‖deriv (G b t) 1‖ := norm_pos_iff.mpr hu
  exact le_of_eq (by field_simp)

def mult (b : ℝ → ℝ) (t r : ℝ) : ℂ := (r:ℂ)*deriv (G b t) 1 / (spanAt b t:ℂ)

theorem mult_le (hb : Simple b) (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : clearance b d t) (hr : 0 < r) : ‖mult b t r‖ ≤ 32*r/d := by
  have hp := span_pos hb ht
  rw [mult,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hp,div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (derivative_bound hb ht hd hd' hc) hr.le).trans_eq (by ring)

end Thesis.Compactness

end
end

-- Source: Stage10/Compare.lean
/-! # After a small initial segment every large visit has a matching fresh visit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

def Before (b : ℝ → ℝ) (r a t : ℝ) := ∀ u ∈ Icc 0 t, ‖spot b r u‖ ≤ a

theorem before_clear (hb : Simple b) (hr : 0 < r) (ha : 0 < a)
    (hc : Before b r a t) : clearance b (r/a) t := by
  intro u hu
  have hp : 0 < ‖trace b u-1‖ := by rw [norm_sub_rev]; exact trace_gap hb hu.1
  have he := hc u hu
  rw [spot_norm hr,div_le_iff₀ hp] at he
  exact (div_le_iff₀' ha).mpr he

theorem far_time (hq : Follows q b r) (ha : 0 < a) (hc : Before b r a t)
    (hv : 16*a ≤ ‖q.val v‖) :
    v.val < 1 ∧ t < toTime v.val := by
  have hv' : v.val < 1 := v.property.2.lt_of_ne fun he => by
    have hh : v = 1 := Subtype.ext he
    rw [hh,q.property.2.1,norm_zero] at hv
    linarith
  refine ⟨hv',lt_of_not_ge fun he => ?_⟩
  rw [hq v hv'] at hv
  linarith [hc _ ⟨toTime_pos hv',he⟩]

theorem transport_fresh (hb : Simple b) (ht : 0 ≤ t) (hf : Simple (fresh b t))
    (hl : Follows l (zoom (fresh b t) (spanAt b t)) 1)
    (hv : v.val < 1) (hs : t < toTime v.val) (r : ℝ) :
    transport b t r (trace b (toTime v.val)) =
      mult b t r * l.val (resync t (spanAt b t) v) := by
  have hx := span_pos hb ht
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hu := div_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (spanAt b t))
  rw [resync,ite_eq_left hv,hl _ (stamp_lt _),spot,time_stamp hu,zoom_trace hf hx hu,
    mul_div_cancel₀ _ (sq_pos_of_pos hx).ne',transport,restart_value hb ht hs hf,
    ← sub_sub,span_eq hb ht,mult,Complex.ofReal_one]
  rw [show (1:ℂ)-trace (fresh b t) (toTime v.val - t) / (spanAt b t:ℂ) =
    ((spanAt b t:ℂ)-trace (fresh b t) (toTime v.val - t))/(spanAt b t:ℂ) by
      rw [sub_div,div_self hn]]
  rw [div_div_eq_mul_div,one_mul,div_mul_div_comm]
  rw [mul_comm _ ((spanAt b t:ℂ)-_),mul_div_mul_right _ _ hn]

theorem far_compare (hb : Simple b) (ht : 0 ≤ t) (hf : Simple (fresh b t))
    (hq : Follows q b r) (hl : Follows l (zoom (fresh b t) (spanAt b t)) 1)
    (hr : 0 < r) (hra : r ≤ a) (hc : Before b r a t) (hv : 16*a ≤ ‖q.val v‖) :
    dist (q.val v) (mult b t r * l.val (resync t (spanAt b t) v)) ≤ 32*a := by
  have ha := hr.trans_le hra
  obtain ⟨hv',hs⟩ := far_time hq ha hc hv
  have hu := toTime_pos hv'
  have hp := trace_gap hb hu
  rw [hq v hv',spot_norm hr,norm_sub_rev,le_div_iff₀ hp] at hv
  have hz : ‖trace b (toTime v.val)-1‖ ≤ r/a/16 := by
    rw [norm_sub_rev,le_div_iff₀ (by norm_num),le_div_iff₀ ha]
    linarith
  have hn : trace b (toTime v.val) ≠ 1 := fun he => by rw [he,sub_self,norm_zero] at hp; exact hp.false
  rw [← transport_fresh hb ht hf hl hv' hs,hq _ hv',dist_comm,dist_eq_norm]
  exact (transport_error hb ht (div_pos hr ha) ((div_le_one ha).mpr hra)
    (before_clear hb hr ha hc) hr hn hz).trans_eq (by field_simp)

end Thesis.Compactness

end
end

-- Source: Stage10/Jumps.lean
/-! # Counting ordered disjoint intervals of large displacement -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

def Jumps (p : Plane) (ε : ℝ) : ℕ → Time → Prop
  | 0, _ => True
  | n+1, v => ∃ s t : Time, s ≤ t ∧ t ≤ v ∧ Jumps p ε n s ∧ ε ≤ dist (p s) (p t)

def Calm (p : Plane) (δ ε : ℝ) :=
  ∀ s t : Time, s ≤ t → t.val-s.val < δ → dist (p s) (p t) ≤ ε

theorem jump_cost {p : Plane} {f : Time → Time} (hf : Monotone f)
    (hh : ∀ s t : Time, s ≤ t → ε ≤ dist (p s) (p t) → δ ≤ (f t).val - (f s).val)
    {n : ℕ} (hn : Jumps p ε n v) : n * δ ≤ (f v).val := by
  induction n generalizing v with
  | zero => simpa using (f v).property.1
  | succ n ih =>
    obtain ⟨s,t,hst,ht,hs,hd⟩ := hn
    rw [Nat.cast_succ]
    linarith [hh s t hst hd,ih hs,show (f t).val ≤ (f v).val from hf ht]

theorem far_pair (hb : Simple b) (ht : 0 ≤ t) (hf : Simple (fresh b t))
    (hq : Follows q b r) (hl : Follows l (zoom (fresh b t) (spanAt b t)) 1)
    (hr : 0 < r) (hra : r ≤ a) (hc : Before b r a t)
    (hm : Calm l.val δ 1) (hvw : v ≤ w)
    (he : (resync t (spanAt b t) w).val - (resync t (spanAt b t) v).val < δ)
    (hv : 16*a ≤ ‖q.val v‖) (hw : 16*a ≤ ‖q.val w‖) :
    dist (q.val v) (q.val w) ≤ 96*a := by
  let f := resync t (spanAt b t)
  let c := mult b t r
  have ha := hr.trans_le hra
  have h₁ := mult_le hb ht (div_pos hr ha) ((div_le_one ha).mpr hra)
    (before_clear hb hr ha hc) hr
  have h₂ : ‖c‖ ≤ 32*a := h₁.trans_eq (by field_simp)
  have hd : dist (c*l.val (f v)) (c*l.val (f w)) ≤ 32*a := by
    rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hm _ _ (resync_mono _ _ hvw) he)).trans h₂
  have h₃ (i) (hi : 16*a ≤ ‖q.val i‖) : dist (q.val i) (c*l.val (f i)) ≤ 32*a :=
    far_compare hb ht hf hq hl hr hra hc hi
  apply (dist_triangle4 _ (c*l.val (f v)) (c*l.val (f w)) _).trans
  rw [dist_comm _ (q.val w)]
  linarith [h₃ v hv,h₃ w hw,hd]

theorem trim_pair {p : Plane} (ha : 0 < a) (hvw : v ≤ w)
    (h : 129*a ≤ dist (p v) (p w)) :
    ∃ i j, v ≤ i ∧ i ≤ j ∧ j ≤ w ∧ 16*a ≤ ‖p i‖ ∧ 16*a ≤ ‖p j‖ ∧ 96*a < dist (p i) (p j) := by
  have hn : dist (p v) (p w) ≤ ‖p v‖ + ‖p w‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
  by_cases hv : 16*a ≤ ‖p v‖
  · by_cases hw : 16*a ≤ ‖p w‖
    · exact ⟨v,w,le_rfl,hvw,le_rfl,hv,hw,by linarith⟩
    obtain ⟨j,hj,hj'⟩ := intermediate_value_Icc' hvw p.continuous.norm.continuousOn
      (show 16*a ∈ Icc ‖p w‖ ‖p v‖ from ⟨le_of_not_ge hw,hv⟩)
    refine ⟨v,j,le_rfl,hj.1,hj.2,hv,hj'.ge,?_⟩
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le (p v) (p j)]
  have hw : 16*a ≤ ‖p w‖ := by linarith
  obtain ⟨i,hi,hi'⟩ := intermediate_value_Icc hvw p.continuous.norm.continuousOn
    (show 16*a ∈ Icc ‖p v‖ ‖p w‖ from ⟨le_of_not_ge hv,hw⟩)
  refine ⟨i,w,hi.1,hi.2,le_rfl,hi'.ge,hw,?_⟩
  rw [dist_comm,dist_eq_norm]
  linarith [norm_sub_norm_le (p w) (p i)]

theorem jump_bound (hb : Simple b) (ht : 0 ≤ t) (hf : Simple (fresh b t))
    (hq : Follows q b r) (hl : Follows l (zoom (fresh b t) (spanAt b t)) 1)
    (hr : 0 < r) (hra : r ≤ a) (hc : Before b r a t)
    (hm : Calm l.val δ 1) {n : ℕ} (hn : Jumps q.val (129*a) n 1) :
    n * δ ≤ 1 := by
  let f := resync t (spanAt b t)
  have hm' : Monotone f := resync_mono _ _
  refine (jump_cost hm' ?_ hn).trans (f 1).property.2
  intro v w hvw h
  obtain ⟨i,j,h₁,h₂,h₃,hi,hj,hd⟩ := trim_pair (hr.trans_le hra) hvw h
  by_contra! hle
  have hh : (f j).val-(f i).val < δ := by
    linarith [show (f v).val ≤ (f i).val from hm' h₁,show (f j).val ≤ (f w).val from hm' h₃]
  exact hd.not_ge (far_pair hb ht hf hq hl hr hra hc hm h₂ hh hi hj)

end Thesis.Compactness

end
end

-- Source: Stage10/Future.lean
/-! # Brownian rescaling with an arbitrary past event retained -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {S : Set Ω}

def nextPath (h : Driver P B) (g t : ℝ) (w : Ω) :=
  magnify (stretch B g t w) (sample (shifted h t) w)

theorem next_drive (h : Driver P B) (g : ℝ) (ht : 0 ≤ t) (w : Ω) :
    drive Transience.coord g (nextPath h g t w) =
      zoom (fresh (drive B g w) t) (spanAt (drive B g w) t) := by
  rw [fresh_drive _ _ _ ht]
  exact rescale_drive (incrementsAt B t) _ _ _

theorem past_product (h : Driver P B) {V : Ω → ℝ × ℝ}
    (hv : Measurable[past B h.meas t] V) :
    MeasurePreserving (fun w => (V w,sample (shifted h t) w)) P
      ((P.map V).prod (P.map (sample h))) := by
  have hp : Indep (future B t) (past B h.meas t) P := by
    change Indep _ (Filtration.natural B (fun t => (h.meas t).stronglyMeasurable) t.toNNReal) P
    rw [Filtration.natural_eq_comap]
    exact h.law.indepFun_shift t.toNNReal
  have hm : Measurable[future B t] (sample (shifted h t)) := by
    let _ := future B t
    apply ContinuousMap.measurable_iff_eval.mpr
    intro a
    have he : Measurable[future B t] (fun w (r : ℝ≥0) => incrementsAt B t r w) :=
      Measurable.of_comap_le le_rfl
    exact (measurable_pi_apply a).comp he
  have hi : IndepFun (sample (shifted h t)) V P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hp (measurable_iff_comap_le.mp hm))
      (measurable_iff_comap_le.mp hv)
  have hv' := hv.mono ((past B h.meas).le t) le_rfl
  have hm' := sample_meas (shifted h t)
  have := (h.law.hasLaw_eval 0).isProbabilityMeasure
  exact ⟨hv'.prodMk hm',(IndepFun.map_prod_eq_prod_map_map hv'.aemeasurable hm'.aemeasurable
    hi.symm).trans (by rw [same_law (shifted h t) h])⟩

def flags (S : Set Ω) (B : ℝ≥0 → Ω → ℝ) (g t : ℝ) (w : Ω) :=
  (S.indicator (fun _ => (1:ℝ)) w,stretch B g t w)

theorem next_product [IsProbabilityMeasure P] (h : Driver P B) (hs : ∀ w, Simple (drive B g w))
    (ht : 0 ≤ t) (hS : MeasurableSet[past B h.meas t] S) :
    MeasurePreserving (fun w => (flags S B g t w,nextPath h g t w)) P
      ((P.map (flags S B g t)).prod (P.map (sample h))) := by
  have hv : Measurable[past B h.meas t] (flags S B g t) :=
    (measurable_const.indicator hS).prodMk (stretch_past h hs ht)
  have hm : Measurable (Function.uncurry (fun v : ℝ × ℝ => magnify v.2)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    have hf : Measurable (fun w : (ℝ × ℝ) × Paths => w.1.2) := measurable_fst.snd
    exact hf.inv.mul (continuous_eval.measurable.comp
      (measurable_snd.prodMk ((continuous_real_toNNReal.measurable.comp
        (hf.pow_const 2)).mul measurable_const)))
  have ha : ∀ᵐ v ∂P.map (flags S B g t), (P.map (sample h)).map (magnify v.2) =
      P.map (sample h) := by
    have hv' := hv.mono ((past B h.meas).le t) le_rfl
    have he : ∀ᵐ v ∂P.map (flags S B g t), 0 < v.2 :=
      (ae_map_iff hv'.aemeasurable (measurableSet_lt measurable_const measurable_snd)).mpr
        (Eventually.of_forall fun w => span_pos (hs w) ht)
    filter_upwards [he] with v hvv
    exact magnify_preserving h hvv
  exact ((MeasurePreserving.id (P.map (flags S B g t))).skew_product hm ha).comp (past_product h hv)

end Thesis.Compactness

end
end

-- Source: Stage10/Trial.lean
/-! # An oscillation estimate restricted to any event known at the restart -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable [IsProbabilityMeasure P]

theorem next_prob (h : Driver P B) (hs : ∀ w, Simple (drive B g w))
    (ht : 0 ≤ t) {S : Set Ω} (hS : MeasurableSet[past B h.meas t] S)
    {U : Set Paths} (hU : MeasurableSet U) :
    P (S ∩ nextPath h g t ⁻¹' U) = P S * (P.map (sample h)) U := by
  have hp := next_product h hs ht hS
  let V := {v : ℝ × ℝ | v.1 = 1}
  have hv : MeasurableSet V := measurableSet_eq_fun measurable_fst measurable_const
  have he : flags S B g t ⁻¹' V = S := by
    ext w
    by_cases hw : w ∈ S <;> simp [flags,V,hw]
  rw [show S ∩ nextPath h g t ⁻¹' U = (fun w => (flags S B g t w,nextPath h g t w)) ⁻¹'
        (V ×ˢ U) from congrArg (fun Z => Z ∩ nextPath h g t ⁻¹' U) he.symm,
      hp.measure_preimage (hv.prod hU).nullMeasurableSet,Measure.prod_prod,
      Measure.map_apply hp.measurable.fst hv,he]

theorem trial (h : Driver P B) (hg : 0 < g) (hg' : g < 2) (hs : ∀ w, Simple (drive B g w))
    {q : Ω → Arc} (hq : ∀ᵐ w ∂P, Follows (q w) (drive B g w) r)
    {l : Paths → Arc} (hl : ∀ᵐ w ∂P.map (sample h), Follows (l w) (drive Transience.coord g w) 1)
    (hr : 0 < r) (hra : r ≤ a) (ht : 0 ≤ t) {S : Set Ω}
    (hS : MeasurableSet[past B h.meas t] S)
    {n : ℕ} (hn : 1 < n * δ) (hu : MeasurableSet {w | ¬ Calm (l w).val δ 1}) :
    P {w | w ∈ S ∧ Before (drive B g w) r a t ∧ Jumps (q w).val (129*a) n 1} ≤
      P S * (P.map (sample h)) {w | ¬ Calm (l w).val δ 1} := by
  have hh : MeasurePreserving (nextPath h g t) P (P.map (sample h)) :=
    measurePreserving_snd.comp (next_product h hs ht hS)
  have hf : ∀ᵐ w ∂P, Simple (fresh (drive B g w) t) := by
    filter_upwards [simple_ae (shifted h t).law hg hg'] with w hw
    rw [fresh_drive B g w ht]
    exact hw
  rw [← next_prob h hs ht hS hu]
  apply measure_mono_ae
  filter_upwards [hq,hf,hh.quasiMeasurePreserving.ae hl] with w hw hfw hlw
  rintro ⟨hw',hc,hj⟩
  refine ⟨hw',fun hm => hn.not_ge ?_⟩
  rw [next_drive h g ht] at hlw
  exact jump_bound (hs w) ht hfw hw hlw hr hra hc hm hj

end Thesis.Compactness

end
end

-- Source: Stage10/Crossing.lean
/-! # A rational restart before the chord has reached the larger radius -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

theorem rational_entry {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (ht : 0 ≤ t) (ha : 0 < a) (ho : f 0 < a) (he : a < f t) :
    ∃ v : ℚ, 0 ≤ (v:ℝ) ∧ a/2 < f v ∧ ∀ s ∈ Icc (0:ℝ) v, f s ≤ a := by
  have h := hc.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  let K := Icc 0 t ∩ f ⁻¹' {a}
  have hk : IsCompact K := by
    have hh := (isClosed_singleton (x := a)).preimage (continuousOn_iff_continuous_domRestrict.mp h)
    have hi := hh.isCompact.image (continuous_subtypeVal (p := fun x => x ∈ Icc 0 t))
    convert hi using 1
    ext s
    exact ⟨fun h => ⟨⟨s,h.1⟩,h.2,rfl⟩,by rintro ⟨v,hv,rfl⟩; exact ⟨v.property,hv⟩⟩
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht h (show a ∈ Icc (f 0) (f t) from ⟨ho.le,he.le⟩)
  obtain ⟨s,hs,hh⟩ := hk.exists_isMinOn (show K.Nonempty from ⟨u,hu,hu'⟩) continuousOn_id
  have ha' : f s = a := hs.2
  have hp := hs.1.1.lt_of_ne (fun e => ho.ne (e.symm ▸ ha'))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hc s hs.1.1) (a/2) (half_pos ha)
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (max_lt hp (sub_lt_self s hδ))
  obtain ⟨hv₀,hv₁⟩ := max_lt_iff.mp hv
  have hnear := hd (show (v:ℝ) ∈ Ici 0 from hv₀.le)
    (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [ha',Real.dist_eq,abs_lt] at hnear
  refine ⟨v,hv₀.le,by linarith [hnear.1],fun w hw => ?_⟩
  by_contra! hn
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hw.1 (hc.mono Icc_subset_Ici_self)
    (show a ∈ Icc (f 0) (f w) from ⟨ho.le,hn.le⟩)
  have hys := hy.2.trans_lt (hw.2.trans_lt hv')
  exact hys.not_ge (hh (show y ∈ K from ⟨⟨hy.1,hys.le.trans hs.1.2⟩,hy'⟩))

theorem entry_time (hb : Simple b) (hq : Follows q b r) (hr : 0 < r)
    (hra : r < a) (ha : a ≤ 1/2) (ho : Reaches (1/2) q) :
    ∃ v : ℚ, 0 ≤ (v:ℝ) ∧ a/2 < ‖spot b r v‖ ∧ Before b r a v := by
  obtain ⟨w,hw⟩ := ho
  have hw' := w.property.2.lt_of_ne (fun he => by
    rw [show w = 1 from Subtype.ext he,q.property.2.1,norm_zero] at hw
    norm_num at hw)
  rw [hq _ hw'] at hw
  have hc : ContinuousOn (fun t => ‖spot b r t‖) (Ici 0) :=
    (continuousOn_const.div (continuousOn_const.sub hb.toGenerated.path)
      (fun _ hu => norm_pos_iff.mp (trace_gap hb hu))).norm
  exact rational_entry hc (toTime_pos hw') (hr.trans hra)
    (by simpa [spot_norm hr,hb.toGenerated.zero]) (ha.trans_lt hw)

theorem crossing_outer (hq : Follows q b r) (ht : 0 ≤ t)
    (hv : a/2 < ‖spot b r t‖) : a/2 < size q := by
  apply size_iff.mpr
  exact ⟨stamp t,by rwa [hq _ (stamp_lt _),time_stamp ht]⟩

end Thesis.Compactness

end
end

-- Source: Stage10/First.lean
/-! # First successful observation on increasing finite sets of rational times -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

def firstSeen (A : ℚ → Set Ω) (F : Finset ℚ) (i : ℚ) :=
  A i ∩ {w | ∀ j ∈ F, j < i → w ∉ A j}

omit m in
theorem first_disjoint (A : ℚ → Set Ω) (F : Finset ℚ) :
    (F : Set ℚ).PairwiseDisjoint (firstSeen A F) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro w hw hw'
  rcases lt_or_gt_of_ne hne with h|h
  · exact hw'.2 _ hi h hw.1
  · exact hw.2 _ hj h hw'.1

omit m in
theorem finite_cover {A D : ℚ → Set Ω} (hd : Antitone D) (F : Finset ℚ) :
    (⋃ i ∈ F, A i ∩ D i) ⊆ ⋃ i ∈ F, firstSeen A F i ∩ D i := by
  classical
  intro w hw
  obtain ⟨i,hi,ha,hi'⟩ := mem_iUnion₂.mp hw
  let H := F.filter fun j => w ∈ A j
  have hh : i ∈ H := Finset.mem_filter.mpr ⟨hi,ha⟩
  have hn : H.Nonempty := ⟨i,hh⟩
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (H.min'_mem hn)
  refine mem_iUnion₂.mpr ⟨_,hj,⟨hj',?_⟩,hd (H.min'_le _ hh) hi'⟩
  exact fun j hj hlt hw => hlt.not_ge (H.min'_le _ (Finset.mem_filter.mpr ⟨hj,hw⟩))

theorem countable_trials {A D : ℚ → Set Ω} {Y : Set Ω} {c : ℝ≥0∞}
    (hd : Antitone D) (hy : ∀ i, A i ≤ᵐ[P] Y)
    (hm : ∀ F i, MeasurableSet (firstSeen A F i))
    (ht : ∀ F i, P (firstSeen A F i ∩ D i) ≤ P (firstSeen A F i) * c) :
    P (⋃ i, A i ∩ D i) ≤ P Y * c := by
  let Z := fun F : Finset ℚ => ⋃ i ∈ F, A i ∩ D i
  have hz : Monotone Z := by
    intro F G h w hw
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨i,h hi,hx⟩
  have he : (⋃ F, Z F) = ⋃ i, A i ∩ D i := by
    ext w
    simp only [Z,mem_iUnion]
    exact ⟨by rintro ⟨_,i,_,hi⟩; exact ⟨i,hi⟩,by rintro ⟨i,hi⟩; exact ⟨{i},i,Finset.mem_singleton_self _,hi⟩⟩
  rw [← he]
  apply le_of_tendsto (tendsto_measure_iUnion_atTop hz)
  refine Eventually.of_forall fun F => ?_
  have hsub : (⋃ i ∈ F, firstSeen A F i) ≤ᵐ[P] Y := by
    filter_upwards [ae_all_iff.mpr hy] with w hw hh
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hh
    exact hw i hi.1
  calc
    _ ≤ P (⋃ i ∈ F, firstSeen A F i ∩ D i) := measure_mono (finite_cover hd F)
    _ ≤ ∑ i ∈ F, P (firstSeen A F i ∩ D i) := measure_biUnion_finset_le F _
    _ ≤ ∑ i ∈ F, P (firstSeen A F i) * c := Finset.sum_le_sum fun i _ => ht F i
    _ = P (⋃ i ∈ F, firstSeen A F i) * c := by
      rw [measure_biUnion_finset (first_disjoint A F) (fun i _ => hm F i),Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (measure_mono_ae hsub) (by positivity)

end Thesis.Compactness

end
end

-- Source: Stage10/Calm.lean
/-! # A deterministic modulus at a fixed resolution for one chord law -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem calm_closed (δ ε : ℝ) : IsClosed {q : Arc | Calm q.val δ ε} := by
  simp only [Calm,ofPred_forall]
  refine isClosed_iInter (fun s => isClosed_iInter (fun t => isClosed_iInter
    (fun _ => isClosed_iInter (fun _ => ?_))))
  exact isClosed_le ((continuous_subtypeVal.eval (continuous_const (y := s))).dist
    (continuous_subtypeVal.eval (continuous_const (y := t)))) continuous_const

theorem time_dist {v w : Time} (h : v ≤ w) : dist v w = w.val-v.val := by
  rw [dist_comm,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show v.val ≤ w.val from h))]

theorem calm_eventually (q : Plane) (he : 0 < ε) : ∀ᶠ n in atTop, Calm q (layer n) ε := by
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous q.continuous) ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)]
    with n hn v w hvw ht
  exact (h (by rw [time_dist hvw]; exact ht.trans hn)).le

theorem calm_tail [IsFiniteMeasure P] {q : Ω → Arc} (hm : Measurable q) (he : 0 < ε) :
    Tendsto (fun n => P {w | ¬ Calm (q w).val (layer n) ε}) atTop (𝓝 0) := by
  let U := fun n => {w | ¬ Calm (q w).val (layer n) ε}
  have hu (n) : MeasurableSet (U n) := ((calm_closed _ _).measurableSet.preimage hm).compl
  have hh : Antitone U := by
    intro i j hij w hw hi
    apply hw
    intro v y hvt hv
    apply hi v y hvt (hv.trans_le ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hz : (⋂ n, U n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨n,hn⟩ := (calm_eventually (q w).val he).exists
    exact mem_iInter.mp hw n hn
  have hl := tendsto_measure_iInter_atTop (μ := P) (fun n => (hu n).nullMeasurableSet) hh
    ⟨0,measure_ne_top _ _⟩
  rw [hz,measure_empty] at hl
  exact hl

end Thesis.Compactness

end
end

-- Source: Stage10/Counting.lean
/-! # A uniform bound on the cost of many macroscopic movements -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

def tick (i : ℚ) : ℝ := max 0 (i:ℝ)

theorem tick_nonneg (i : ℚ) : 0 ≤ tick i := le_max_left _ _
theorem tick_mono : Monotone tick := fun _ _ h => max_le_max le_rfl (by exact_mod_cast h)

def seen (B : ℝ≥0 → Ω → ℝ) (g r a : ℝ) (i : ℚ) :=
  {w | a/2 < SizeAt B g r (tick i) w}

theorem first_past (h : Driver P B) (hs : ∀ w, Simple (drive B g w)) (r a : ℝ)
    (F : Finset ℚ) (i : ℚ) :
    MeasurableSet[past B h.meas (tick i)] (firstSeen (seen B g r a) F i) := by
  have hm (j) : MeasurableSet[past B h.meas (tick j)] (seen B g r a j) :=
    measurableSet_lt measurable_const (size_past h hs (tick_nonneg j) r)
  have hle (j) (hj : j < i) : MeasurableSet[past B h.meas (tick i)] (seen B g r a j) :=
    (past B h.meas).mono (tick_mono hj.le) _ (hm j)
  let _ := past B h.meas (tick i)
  apply (hm i).inter
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun hj => (hle j hj).compl

theorem counting [IsProbabilityMeasure P] (h : Driver P B) (hg : 0 < g) (hg' : g < 2)
    (hs : ∀ w, Simple (drive B g w)) {q : Ω → Arc}
    (hq : ∀ᵐ w ∂P, Follows (q w) (drive B g w) r)
    {l : Paths → Arc} (hm : Measurable l)
    (hl : ∀ᵐ w ∂P.map (sample h), Follows (l w) (drive Transience.coord g w) 1)
    (hr : 0 < r) (hra : r < a) (ha : a ≤ 1/2) {n : ℕ} (hn : 1 < n * δ) :
    P (outer q ∩ {w | Jumps (q w).val (129*a) n 1}) ≤ P (beyond (a/2) q) *
      (P.map (sample h)) {w | ¬ Calm (l w).val δ 1} := by
  let A := seen B g r a
  let D := fun i => {w | Before (drive B g w) r a (tick i) ∧ Jumps (q w).val (129*a) n 1}
  have hd : Antitone D := fun i j hij w hw =>
    ⟨fun s hv => hw.1 s (Icc_subset_Icc_right (tick_mono hij) hv),hw.2⟩
  have he : (outer q ∩ {w | Jumps (q w).val (129*a) n 1}) ≤ᵐ[P] ⋃ i, A i ∩ D i := by
    filter_upwards [hq] with w hw
    rintro ⟨ho,hj⟩
    obtain ⟨i,hi,hi',hi''⟩ := entry_time (hs w) hw hr hra ha ho
    have hh : tick i = i := max_eq_right hi
    exact mem_iUnion.mpr ⟨i,show a/2 < SizeAt B g r (tick i) w by rw [hh]; exact hi',
      by rw [hh]; exact hi'',hj⟩
  refine (measure_mono_ae he).trans (countable_trials hd ?_ ?_ ?_)
  · intro i
    filter_upwards [hq] with w hw ha'
    exact crossing_outer hw (tick_nonneg i) ha'
  · intro F i
    exact (past B h.meas).le _ _ (first_past h hs r a F i)
  · intro F i
    exact trial h hg hg' hs hq hl hr hra.le (tick_nonneg i) (first_past h hs r a F i) hn
      (((calm_closed _ _).measurableSet.preimage hm).compl)

end Thesis.Compactness

end
end

-- Source: Stage10/Ratio.lean
/-! # Control of normalization as the endpoints merge -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem small_ratio_bound (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (ha : 0 < a) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      (P (outer (p r)))⁻¹ * P (beyond (a/2) (p r)) ≤ K := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let c := cutoffMass g (a/2) / cutoffMass g (1/2)
  have hc := (cutoff_limit hB hg hg' h (half_pos ha)).div
    (weight_limit hB hg hg' h) (cutoff_pos hB hg hg' (s := 1/2) (by norm_num)).ne'
  refine ⟨ENNReal.ofReal (c+1),ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one c)),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with r hr hr₀ hr₁
  have hp : 0 < r := hr₀
  have hn := (h r ⟨hp,hr₁⟩).outer_pos hB hg hg' hp
  have ht := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hn.ne')
    (measure_ne_top P (beyond (a/2) (p r)))
  rw [← ENNReal.ofReal_toReal ht,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [Pi.div_apply,Rooted.weight,mul_div_mul_left _ _ (by positivity : r ^ (-shape g) ≠ 0),
    div_eq_inv_mul] at hr
  exact ENNReal.ofReal_le_ofReal hr.le

theorem choose_scale {K η : ℝ≥0∞} (hk : K ≠ ∞) (hη : 0 < η)
    [IsFiniteMeasure P] {q : Ω → Arc} (hm : Measurable q) (he : 0 < ε) :
    ∃ δ > 0, K * P {w | ¬ Calm (q w).val δ ε} ≤ η := by
  have hl := ENNReal.Tendsto.const_mul (calm_tail (P := P) hm he) (Or.inr hk)
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hη)).exists
  exact ⟨layer n,layer_pos n,hn.le⟩

def many (p : Ω → Arc) (ε : ℝ) (n : ℕ) :=
  {w | Jumps (p w).val ε n 1}

theorem small_counts (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (ha : 0 < a) (ha' : a ≤ 1/2)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ n : ℕ, 1 < (n:ℝ)*δ →
      ProbabilityTheory.cond P (outer (p r)) (many (p r) (129*a) n) ≤ η := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc,he,hs⟩ := nice_version hB g (simple_ae hB hg hg')
  have hμ := coord_brownian hc
  have := (hμ.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨l,hl⟩ := planar_chord hμ hg hg' (right_mem_Ioc.mpr one_pos)
  have hf : ∀ᵐ w ∂P.map (sample hc), Follows (l w) (drive Transience.coord g w) 1 := by
    filter_upwards [simple_ae hμ hg hg',hl.formula] with w hw hv
    exact follows hw one_pos hv
  obtain ⟨K,hk,hK⟩ := small_ratio_bound hB hg hg' h ha
  obtain ⟨δ,hδ,hv⟩ := choose_scale hk hη (P := P.map (sample hc)) hl.measurable one_pos
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)]
    with r hr hr₀ hra n hn
  have hp : 0 < r := hr₀
  have hq := h r ⟨hp,(le_of_lt hra).trans (ha'.trans (by norm_num))⟩
  have hv' : ∀ᵐ w ∂P, Follows (p r w) (drive C g w) r := by
    filter_upwards [hq.formula,he] with w hw hh
    rw [same_driver hh g] at hw
    exact follows (hs w) hp hw
  have hj := counting hc hg hg' hs hv' hl.measurable hf hp hra ha' hn
  rw [ProbabilityTheory.cond_apply hq.outer_meas]
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (P (outer (p r)))⁻¹)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans hv

end Thesis.Compactness

end
end

-- Source: Stage10/Uniform.lean
/-! # Tightness of the number of jumps uniformly over all endpoint separations -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem scale_one (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ w ∂P, (p r w).val = (r:ℂ) • (p 1 w).val := by
  simpa only [mul_one] using dilate hB hg hg' h (right_mem_Ioc.mpr one_pos) hr.1
    (show r*1 ≤ 1 by simpa using hr.2)

theorem outer_mono (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : d ∈ Ioc (0:ℝ) 1) (hdr : d ≤ r) : P (outer (p d)) ≤ P (outer (p r)) := by
  rw [← beyond_half,← beyond_half]
  apply measure_mono_ae
  filter_upwards [scale_one hB hg hg' h hr,scale_one hB hg hg' h hd] with w hw hw' hh
  change 1/2 < size (p d w) at hh
  change 1/2 < size (p r w)
  rw [size_mul hr.1 hw]
  rw [size_mul hd.1 hw'] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_right hdr (norm_nonneg _))

theorem scaled_calm {q l : Arc} (hr : r ∈ Ioc (0:ℝ) 1)
    (he : q.val = (r:ℂ) • l.val) (hc : Calm l.val δ (ε/2)) (hp : 0 < ε)
    {n : ℕ} (hn : 1 < n*δ) : ¬ Jumps q.val ε n 1 := by
  intro hj
  refine hn.not_ge ((jump_cost (f := id) monotone_id ?_ hj).trans (show (1:Time).val ≤ 1 from le_rfl))
  intro i j hij hh
  by_contra! ht
  have hd : dist (q.val i) (q.val j) ≤ ε/2 := by
    rw [he,dist_eq_norm,smul_apply,smul_apply,← smul_sub,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1,← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hr.2).trans (hc i j hij ht)
  linarith

theorem uniform_jumps (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (he : 0 < ε) (he' : ε ≤ 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ n : ℕ, ∀ r ∈ Ioc (0:ℝ) 1, ProbabilityTheory.cond P (outer (p r)) (many (p r) ε n) ≤ η := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨δ,hδ,hl⟩ := small_counts hB hg hg' h (a := ε/129) (by positivity) (by linarith) hη
  rw [show 129*(ε/129) = ε by ring] at hl
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  let d := min v 1
  have hd : d ∈ Ioc (0:ℝ) 1 := ⟨lt_min hv one_pos,min_le_right _ _⟩
  have hp := (h d hd).outer_pos hB hg hg' hd.1
  obtain ⟨a,ha,hc⟩ := choose_scale (P := P) (ENNReal.inv_ne_top.mpr hp.ne') hη
    (h 1 (right_mem_Ioc.mpr one_pos)).measurable (half_pos he)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/δ) (1/a))
  obtain ⟨hn',hn''⟩ := max_lt_iff.mp hn
  refine ⟨n,fun r hr => ?_⟩
  rcases lt_or_ge r d with hrd|hrd
  · exact hv' (show r ∈ Ioo 0 v from ⟨hr.1,hrd.trans_le (min_le_left _ _)⟩) n
      ((div_lt_iff₀ hδ).mp hn')
  rw [ProbabilityTheory.cond_apply (h _ hr).outer_meas]
  refine le_trans (mul_le_mul' (ENNReal.inv_le_inv.mpr (outer_mono hB hg hg' h hr hd hrd)) ?_) hc
  apply measure_mono_ae
  filter_upwards [scale_one hB hg hg' h hr] with w hw hh hq
  exact scaled_calm hr hw hq he ((div_lt_iff₀ ha).mp hn'') hh.2

end Thesis.Compactness

end
end

-- Source: Stage10/Level.lean
/-! # Largest common displacement for an ordered chain, capped at one -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {v w : Time} {p q : Plane} {n : ℕ} {ε δ a : ℝ}

theorem Jumps.later (hj : Jumps p ε n v) (h : v ≤ w) : Jumps p ε n w := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨s,t,hs,ht,hj,hd⟩ := hj
    exact ⟨s,t,hs,ht.trans h,hj,hd⟩

theorem Jumps.weaken (hj : Jumps p ε n v) (h : δ ≤ ε) : Jumps p δ n v := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    obtain ⟨s,t,hs,ht,hj,hd⟩ := hj
    exact ⟨s,t,hs,ht,ih hj,h.trans hd⟩

theorem zero_jumps (p : Plane) (n : ℕ) (v : Time) : Jumps p 0 n v := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨v,v,le_rfl,le_rfl,ih,dist_nonneg⟩

def level (p : Plane) (n : ℕ) (v : Time) := sSup {a : ℝ | a ≤ 1 ∧ Jumps p a n v}

theorem le_level (h : ε ≤ 1) (hj : Jumps p ε n v) : ε ≤ level p n v :=
  le_csSup ⟨1,fun _ hi => hi.1⟩ ⟨h,hj⟩

theorem level_le (h : ∀ a : ℝ, a ≤ 1 → Jumps p a n v → a ≤ ε) : level p n v ≤ ε :=
  csSup_le ⟨0,zero_le_one,zero_jumps _ _ _⟩ (fun a ha => h a ha.1 ha.2)

theorem level_mem (p : Plane) (n : ℕ) (v : Time) : level p n v ∈ Icc (0:ℝ) 1 :=
  ⟨le_level zero_le_one (zero_jumps _ _ _),level_le fun _ ha _ => ha⟩

theorem level_zero (p : Plane) (v : Time) : level p 0 v = 1 :=
  le_antisymm (level_mem _ _ _).2 (le_level le_rfl trivial)

theorem level_mono (p : Plane) (n : ℕ) : Monotone (level p n) :=
  fun _ _ h => level_le fun _ ha hj => le_level ha (hj.later h)

theorem level_small (h : ¬ Jumps p ε n 1) (v : Time) : level p n v ≤ ε := by
  refine level_le fun _ _ hj => le_of_not_gt fun he => ?_
  exact h ((hj.weaken he.le).later (show v ≤ 1 from v.property.2))

theorem level_step (h : v ≤ w) (hd : ε ≤ dist (p v) (p w)) (he : ε ≤ 1)
    (ha : a ≤ level p n v) (ha' : a ≤ ε) : a ≤ level p (n+1) w := by
  by_contra! hc
  have hb : level p n v ≤ level p (n+1) w := by
    refine level_le fun x hx hj => ?_
    rcases le_total x ε with hl|hl
    · exact le_level hx ⟨v,w,h,le_rfl,hj,hl.trans hd⟩
    · exact (hc.not_ge (ha'.trans (le_level he ⟨v,w,h,le_rfl,hj.weaken hl,hd⟩))).elim
  exact hc.not_ge (ha.trans hb)

end Thesis.Compactness

end
end

-- Source: Stage10/Clip.lean
/-! # Joint continuity of jump levels by stopping both paths -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {v w : Time} {p q : Plane} {n : ℕ} {ε δ a : ℝ}

def stopped (p : Plane) (v : Time) : Plane :=
  ⟨fun t => p (min t v), p.continuous.comp (continuous_id.min continuous_const)⟩

theorem stopped_cont : Continuous (fun x : Plane × Time => stopped x.1 x.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.fst.eval (continuous_snd.min continuous_fst.snd))

theorem Jumps.stop {t : Time} (hj : Jumps p ε n t) (ht : t ≤ v) (q : Plane) (w : Time) :
    Jumps q (ε - 2*dist (stopped p v) (stopped q w)) n (min t w) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    obtain ⟨i,j,hij,hj,hi,hd⟩ := hj
    refine ⟨min i w,min j w,min_le_min_right _ hij,min_le_min_right _ hj,
      ih hi (hij.trans (hj.trans ht)),?_⟩
    have h (x : Time) (hx : x ≤ v) :
        dist (p x) (q (min x w)) ≤ dist (stopped p v) (stopped q w) := by
      have hh := ContinuousMap.dist_apply_le_dist (f := stopped p v) (g := stopped q w) x
      change dist (p (min x v)) _ ≤ _ at hh
      rwa [min_eq_left hx] at hh
    linarith [dist_triangle (p i) (q (min i w)) (p j),
      dist_triangle (q (min i w)) (q (min j w)) (p j),
      h i (hij.trans (hj.trans ht)),h j (hj.trans ht),dist_comm (q (min j w)) (p j)]

theorem level_sub (p q : Plane) (v w : Time) (n : ℕ) :
    level p n v ≤ level q n w + 2*dist (stopped p v) (stopped q w) := by
  refine level_le fun _ ha hj => sub_le_iff_le_add.mp (le_level
    ((sub_le_self _ (by positivity)).trans ha) ((hj.stop le_rfl q w).later (min_le_right _ _)))

theorem level_cont (n : ℕ) : Continuous (fun x : Plane × Time => level x.1 n x.2) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  obtain ⟨δ,hδ,hh⟩ := Metric.continuous_iff.mp stopped_cont x (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hd : dist (stopped y.1 y.2) (stopped x.1 x.2) < ε/2 := hh y hy
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [level_sub x.1 y.1 x.2 y.2 n,level_sub y.1 x.1 y.2 x.2 n,
    dist_comm (stopped x.1 x.2) (stopped y.1 y.2)]

end Thesis.Compactness

end
end

-- Source: Stage10/Score.lean
/-! # A continuous increasing function assembled from all jump levels -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {v w : Time} {p q : Plane} {n : ℕ} {ε δ a : ℝ}

def score (p : Plane) (v : Time) := ∑' n : ℕ, (1/2:ℝ)^n * level p n v

theorem weights : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
  convert hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num) using 1
  norm_num

theorem score_term (p : Plane) (n : ℕ) (v : Time) :
    ‖(1/2:ℝ)^n * level p n v‖ ≤ (1/2:ℝ)^n := by
  have h := level_mem p n v
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) h.1)]
  exact mul_le_of_le_one_right (by positivity) h.2

theorem score_sum (p : Plane) (v : Time) :
    Summable (fun n : ℕ => (1/2:ℝ)^n * level p n v) :=
  Summable.of_norm_bounded weights.summable (fun n => score_term p n v)

theorem score_cont : Continuous (fun x : Plane × Time => score x.1 x.2) :=
  continuous_tsum (f := fun n (x : Plane × Time) => (1/2:ℝ)^n * level x.1 n x.2)
    (fun n => continuous_const.mul (level_cont n)) weights.summable
    (fun n x => score_term x.1 n x.2)

theorem score_bounds (p : Plane) (v : Time) : score p v ∈ Icc (0:ℝ) 2 := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (by positivity) (level_mem p n v).1),?_⟩
  exact ((score_sum p v).tsum_le_tsum (fun n => mul_le_of_le_one_right
    (by positivity) (level_mem p n v).2) weights.summable).trans_eq weights.tsum_eq

theorem score_mono (p : Plane) : Monotone (score p) :=
  fun v w h => (score_sum p v).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
    (level_mono p n h) (by positivity)) (score_sum p w)

theorem score_step (p : Plane) (n : ℕ) (h : v ≤ w) :
    (1/2:ℝ)^n * (level p n w - level p n v) ≤ score p w - score p v := by
  rw [score,score,← (score_sum p w).tsum_sub (score_sum p v),mul_sub]
  exact ((score_sum p w).sub (score_sum p v)).le_tsum n
    (fun i _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (level_mono p i h) (by positivity)))

end Thesis.Compactness

end
end

-- Source: Stage10/Growth.lean
/-! # A macroscopic displacement forces a quantitative increase in the score -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {v w : Time} {p q : Plane} {n : ℕ} {ε δ a : ℝ}

def toll (ε : ℝ) (n : ℕ) := ε / (4*((n:ℝ)+1)) * (1/2:ℝ)^n

theorem toll_pos (he : 0 < ε) (n : ℕ) : 0 < toll ε n := by
  unfold toll
  positivity

theorem score_growth (hv : v ≤ w) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : ε ≤ dist (p v) (p w)) (hn : ¬ Jumps p (ε/2) n 1) :
    toll ε n ≤ score p w - score p v := by
  let c := ε / (4*((n:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  by_contra! h
  have hinc (k : ℕ) (hk : k ≤ n) : level p k w - level p k v < c := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1/2:ℝ)^k by positivity)
    exact ((score_step p k hv).trans_lt h).trans_le (by
      rw [toll,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) hc.le)
  have hl (k : ℕ) (hk : k ≤ n) : ε - k*c ≤ level p k v := by
    induction k with
    | zero => simpa [level_zero] using he'
    | succ k ih =>
      have hs := level_step hv hd he' (ih (Nat.le_of_succ_le hk))
        (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hc.le))
      rw [Nat.cast_succ]
      linarith [hinc _ hk]
  have hh : 4*((n:ℝ)+1)*c = ε := by
    unfold c
    exact mul_div_cancel₀ _ (by positivity)
  linarith [hl n le_rfl,level_small hn v]

end Thesis.Compactness

end
end

-- Source: Stage10/Schedule.lean
/-! # A normalized clock with a vanishing linear term -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {v w : Time} {p q : Plane} {n : ℕ} {ε δ a : ℝ}
variable {r : ℝ}

def duration (r : ℝ) (p : Plane) := r + (score p 1 - score p 0)

def schedule (r : ℝ) (p : Plane) (v : Time) :=
  (r*v.val + (score p v - score p 0)) / duration r p

theorem duration_pos (hr : 0 < r) (p : Plane) : 0 < duration r p :=
  add_pos_of_pos_of_nonneg hr (sub_nonneg.mpr (score_mono p (show (0:Time) ≤ 1 from zero_le_one)))

theorem duration_le (hr : r ≤ 1) (p : Plane) : duration r p ≤ 3 := by
  unfold duration
  linarith [(score_bounds p 1).2,(score_bounds p 0).1]

theorem schedule_cont (hr : 0 < r) :
    Continuous (fun x : Plane × Time => schedule r x.1 x.2) := by
  have h (t : Time) : Continuous (fun x : Plane × Time => score x.1 t) :=
    score_cont.comp (continuous_fst.prodMk continuous_const)
  exact ((continuous_const.mul continuous_snd.subtypeVal).add
    (score_cont.sub (h 0))).div (continuous_const.add ((h 1).sub (h 0)))
    (fun x => (duration_pos hr x.1).ne')

theorem schedule_zero (r : ℝ) (p : Plane) : schedule r p 0 = 0 := by
  simp [schedule]

theorem schedule_one (hr : 0 < r) (p : Plane) : schedule r p 1 = 1 := by
  simp only [schedule,show (1:Time).val = 1 from rfl,mul_one]
  exact div_self (duration_pos hr p).ne'

theorem schedule_strict (hr : 0 < r) (p : Plane) : StrictMono (schedule r p) :=
  fun _ _ h => div_lt_div_of_pos_right (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left h hr) (sub_le_sub (score_mono p h.le) le_rfl))
      (duration_pos hr p)

theorem schedule_mem (hr : 0 < r) (p : Plane) (v : Time) : schedule r p v ∈ unitInterval :=
  ⟨(schedule_zero r p).symm.le.trans ((schedule_strict hr p).monotone
    (show (0:Time) ≤ v from v.property.1)),
    ((schedule_strict hr p).monotone (show v ≤ (1:Time) from v.property.2)).trans
      (schedule_one hr p).le⟩

theorem schedule_step (hr : r ∈ Ioc (0:ℝ) 1) (hv : v ≤ w) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : ε ≤ dist (p v) (p w)) (hn : ¬ Jumps p (ε/2) n 1) :
    toll ε n / 3 ≤ schedule r p w - schedule r p v := by
  rw [schedule,schedule,← sub_div]
  refine (div_le_div_of_nonneg_left (toll_pos he n).le (duration_pos hr.1 p)
    (duration_le hr.2 p)).trans (div_le_div_of_nonneg_right ?_ (duration_pos hr.1 p).le)
  linarith [score_growth hv he he' hd hn,
    mul_le_mul_of_nonneg_left (show v.val ≤ w.val from hv) hr.1.le]

end Thesis.Compactness

end
end

-- Source: Stage10/Pace.lean
/-! # The order isomorphism and measurability of its inverse -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {v w : Time} {p q : Plane} {n : ℕ} {ε δ a : ℝ}
variable {r : ℝ}

def pace (hr : 0 < r) (p : Plane) : Time ≃o Time := by
  let f : Time → Time := fun v => ⟨schedule r p v,schedule_mem hr p v⟩
  refine StrictMono.orderIsoOfSurjective f (fun _ _ h => schedule_strict hr p h) ?_
  intro v
  have hc : Continuous (schedule r p) :=
    (schedule_cont hr).comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:Time) ≤ 1 from zero_le_one)
    hc.continuousOn (show v.val ∈ Icc (schedule r p 0) (schedule r p 1) by
      rw [schedule_zero,schedule_one hr]; exact v.property)
  exact ⟨t,Subtype.ext ht⟩

theorem pace_eq (hr : 0 < r) (p : Plane) (v : Time) :
    (pace hr p v).val = schedule r p v := rfl

theorem pace_zero (hr : 0 < r) (p : Plane) : pace hr p 0 = 0 :=
  Subtype.ext (schedule_zero _ _)

theorem pace_one (hr : 0 < r) (p : Plane) : pace hr p 1 = 1 :=
  Subtype.ext (schedule_one hr p)

theorem inverse_measurable (hr : 0 < r) (v : Time) :
    Measurable (fun p : Plane => (pace hr p).symm v) := by
  apply measurable_of_Ioi
  intro w
  have he : (fun p : Plane => (pace hr p).symm v) ⁻¹' Ioi w =
      {p : Plane | schedule r p w < v.val} := by
    ext p
    change w < (pace hr p).symm v ↔ pace hr p w < v
    rw [← (pace hr p).lt_symm_apply]
  rw [he]
  have hc : Continuous (fun p : Plane => schedule r p w) :=
    (schedule_cont hr).comp (continuous_id.prodMk continuous_const)
  exact (isOpen_lt hc continuous_const).measurableSet

end Thesis.Compactness

end
end

-- Source: Stage10/Reclock.lean
/-! # Measurable time change preserving the ordered arc -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

def reclock (hr : 0 < r) (q : Arc) : Arc := by
  refine ⟨q.val.comp (pace hr q.val).symm.toHomeomorph.toContinuousMap,?_,?_,?_⟩
  · change (q.val ((pace hr q.val).symm 0)).im = 0
    rw [(pace hr q.val).symm_apply_eq.mpr (pace_zero hr q.val).symm]
    exact q.property.1
  · change q.val ((pace hr q.val).symm 1) = 0
    rw [(pace hr q.val).symm_apply_eq.mpr (pace_one hr q.val).symm]
    exact q.property.2.1
  · exact fun _ => q.property.2.2 _

theorem reclock_apply (hr : 0 < r) (q : Arc) (v : Time) :
    (reclock hr q).val v = q.val ((pace hr q.val).symm v) := rfl

theorem reclock_measurable (hr : 0 < r) : Measurable (reclock hr) := by
  apply Measurable.subtype_mk
  refine ContinuousMap.measurable_iff_eval.mpr (fun v => ?_)
  have he : Continuous (fun x : Plane × Time => x.1 x.2) := continuous_fst.eval continuous_snd
  exact he.measurable.comp (measurable_subtypeVal.prodMk
    ((inverse_measurable hr v).comp measurable_subtypeVal))

theorem reclock_same (hr : 0 < r) (q : Arc) : SameArc q (reclock hr q) := by
  refine ⟨(pace hr q.val).toHomeomorph,pace_zero hr _,pace_one hr _,fun v => ?_⟩
  change q.val v = q.val ((pace hr q.val).symm (pace hr q.val v))
  rw [OrderIso.symm_apply_apply]

theorem reclock_calm (hr : r ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (he' : ε ≤ 1)
    {n : ℕ} (hn : ¬ Jumps q.val (ε/2) n 1) : Calm (reclock hr.1 q).val (toll ε n / 3) ε := by
  intro v w hv ht
  rw [reclock_apply,reclock_apply]
  by_contra! h
  have hl := schedule_step hr ((pace hr.1 q.val).symm.monotone hv) he he' h.le hn
  rw [← pace_eq hr.1,← pace_eq hr.1,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply] at hl
  exact ht.not_ge hl

def retimed (p : ℝ → Ω → Arc) (r : ℝ) (w : Ω) : Arc :=
  if hr : 0 < r then reclock hr (p r w) else p r w

theorem retimed_measurable (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1) :
    Measurable (retimed p r) := by
  unfold retimed
  simp only [dite_eq_left hr.1]
  exact (reclock_measurable hr.1).comp (h _ hr).measurable

omit m in
theorem retimed_same (p : ℝ → Ω → Arc) (hr : 0 < r) (w : Ω) :
    SameArc (p r w) (retimed p r w) := by
  rw [retimed,dite_eq_left hr]
  exact reclock_same hr _

end Thesis.Compactness

end
end

-- Source: Stage10/Modulus.lean
/-! # Uniform conditional moduli for the same measurable clock at every resolution -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

theorem uniform_modulus (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (he : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ Ioc (0:ℝ) 1,
      sampleLaw P (p r) (retimed p r) {q | ¬ Calm q.val δ ε} ≤ η := by
  let a := min ε 1
  have ha : 0 < a := lt_min he one_pos
  have hu : a ≤ 1 := min_le_right _ _
  obtain ⟨n,hn⟩ := uniform_jumps hB hg hg' h (half_pos ha) (by linarith) hη
  refine ⟨toll a n / 3,div_pos (toll_pos ha n) (by norm_num),fun r hr => ?_⟩
  rw [sampleLaw,Measure.map_apply (retimed_measurable h hr) (show MeasurableSet
    {q : Arc | ¬ Calm q.val (toll a n / 3) ε} from (calm_closed _ _).measurableSet.compl)]
  refine le_trans (measure_mono ?_) (hn r hr)
  intro w hw
  by_contra hc
  apply hw
  rw [retimed,dite_eq_left hr.1]
  exact fun s t hst ht => (reclock_calm (q := p r w) hr ha hu hc s t hst ht).trans (min_le_left _ _)

def family (δ : ℕ → ℝ) : Set Plane := {p | p 1 = 0 ∧ ∀ n, Calm p (δ n) (layer n)}

theorem family_equicontinuous {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    Equicontinuous (fun p : family δ => (p.val : Time → ℂ)) := by
  apply UniformEquicontinuous.equicontinuous
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists
  refine ⟨δ n,hδ n,fun v w hd p => ?_⟩
  rcases le_total v w with hv|hv
  · rw [time_dist hv] at hd
    exact (p.property.2 n v w hv hd).trans_lt hn
  · rw [dist_comm,time_dist hv] at hd
    rw [dist_comm]
    exact (p.property.2 n w v hv hd).trans_lt hn

theorem common_modulus (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ ∀ r ∈ Ioc (0:ℝ) 1,
      sampleLaw P (p r) (retimed p r) {q | q.val ∉ family δ} ≤ η := by
  obtain ⟨e,he,hs⟩ := ENNReal.exists_pos_sum_of_countable hη.ne' ℕ
  choose δ hδ hl using fun n => uniform_modulus hB hg hg' h (layer_pos n)
    (show 0 < (e n:ℝ≥0∞) by exact_mod_cast he n)
  refine ⟨δ,hδ,fun r hr => ?_⟩
  let U := fun n => {q : Arc | ¬ Calm q.val (δ n) (layer n)}
  have hsub : {q : Arc | q.val ∉ family δ} ⊆ ⋃ n, U n := by
    intro q hq
    by_contra hc
    exact hq ⟨q.property.2.1,fun n => Classical.byContradiction fun hn => hc (mem_iUnion.mpr ⟨n,hn⟩)⟩
  exact (measure_mono hsub).trans ((measure_iUnion_le U).trans
    ((tsum_le_tsum fun n => hl n r hr).trans hs.le))

end Thesis.Compactness

end
end

-- Source: Stage10/Compact.lean
/-! # Uniform compact containment in the space of continuous planar paths -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

theorem endpoint_bound {f : Plane} (h : Calm f δ 1) (hf : f 1 = 0) (hδ : 0 < δ)
    (n : ℕ) (v : Time) (hv : 1-v.val ≤ n*(δ/2)) : ‖f v‖ ≤ n := by
  induction n generalizing v with
  | zero =>
    have he : v = 1 := Subtype.ext (show v.val = 1 by push_cast at hv; linarith [v.property.2])
    simp [he,hf]
  | succ n ih =>
    let w : Time := ⟨min 1 (v.val+δ/2),le_min zero_le_one
      (add_nonneg v.property.1 (half_pos hδ).le),min_le_left _ _⟩
    have hvw : v ≤ w := le_min v.property.2 (le_add_of_nonneg_right (half_pos hδ).le)
    have hw : w.val-v.val < δ := by
      change min 1 (v.val+δ/2)-v.val < δ
      linarith [min_le_right (1:ℝ) (v.val+δ/2)]
    have hs : 1-w.val ≤ n*(δ/2) := by
      rw [Nat.cast_succ] at hv
      change 1-min 1 (v.val+δ/2) ≤ _
      rcases le_total 1 (v.val+δ/2) with hl|hl
      · rw [min_eq_left hl,sub_self]
        positivity
      · rw [min_eq_right hl]
        linarith
    rw [Nat.cast_succ]
    have hd := h v w hvw hw
    rw [dist_eq_norm] at hd
    linarith [norm_le_insert' (f v) (f w),ih w hs]

theorem family_compact {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    IsCompact (closure (family δ)) := by
  have : T2Space (UniformOnFun Time ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun p : Plane => (p : Time → ℂ)) (𝔖 := {K : Set Time | IsCompact K})
    (fun _ hk => hk) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · exact fun K _ => (family_equicontinuous hδ).equicontinuousOn K
  intro K hK t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(δ 0/2))
  have hn' := (div_lt_iff₀ (half_pos (hδ 0))).mp hn
  refine ⟨_,isCompact_closedBall (0:ℂ) (n:ℝ),fun f hf => mem_closedBall_zero_iff.mpr
    (endpoint_bound ?_ hf.1 (hδ 0) n t ((sub_le_self _ t.property.1).trans hn'.le))⟩
  simpa [layer] using hf.2 0

def planarLaw (P : Measure Ω) (p : ℝ → Ω → Arc) (r : ℝ) : Measure Plane :=
  (sampleLaw P (p r) (retimed p r)).map Subtype.val

theorem tight_paths (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) :
    IsTightMeasureSet (planarLaw P p '' Ioc (0:ℝ) 1) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun η hη => ?_
  obtain ⟨δ,hδ,hp⟩ := common_modulus hB hg hg' h hη
  refine ⟨_,family_compact hδ,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  rw [planarLaw,Measure.map_apply measurable_subtypeVal
    (family_compact hδ).isClosed.measurableSet.compl]
  refine (measure_mono ?_).trans (hp r hr)
  exact fun _ hq hv => hq (subset_closure hv)

end Thesis.Compactness

end
end

-- Source: Stage10/Intrinsic.lean
/-! # The score only uses the order of traversal -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {v w : Time} {p q : Plane} {n : ℕ} {ε δ a : ℝ}

theorem Jumps.compose (σ : Time ≃o Time) (hj : Jumps p ε n v)
    (h : ∀ t, p t = q (σ t)) : Jumps q ε n (σ v) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    obtain ⟨s,t,hst,ht,hs,hd⟩ := hj
    exact ⟨σ s,σ t,σ.monotone hst,σ.monotone ht,ih hs,by rwa [← h,← h]⟩

theorem score_invariant (σ : Time ≃o Time) (h : ∀ t, p t = q (σ t)) (v : Time) :
    score p v = score q (σ v) := by
  apply tsum_congr
  intro n
  have he : level p n v = level q n (σ v) := by
    apply le_antisymm
    · exact level_le fun _ ha hj => le_level ha (hj.compose σ h)
    · refine level_le fun _ ha hj => le_level ha ?_
      have hs := hj.compose (q := p) σ.symm (fun t => by rw [h,OrderIso.apply_symm_apply])
      rwa [OrderIso.symm_apply_apply] at hs
  rw [he]

theorem level_start (p : Plane) : level p 1 0 = 0 := by
  refine le_antisymm (level_le ?_) (level_mem _ _ _).1
  rintro a _ ⟨s,t,hst,ht,_,hd⟩
  have h : t ≤ s := ht.trans (show (0:Time) ≤ s from s.property.1)
  rwa [hst.antisymm h,dist_self] at hd

theorem score_rise (h : p 1 = 0) (hp : 1/2 ≤ ‖p‖) : 1/4 ≤ score p 1 - score p 0 := by
  have hl : (1:ℝ)/2 ≤ level p 1 1 := by
    have hu : ‖p‖ ≤ level p 1 1 ∨ 1 ≤ level p 1 1 := by
      by_cases hh : ∀ t, ‖p t‖ ≤ 1
      · refine Or.inl (p.norm_le_of_nonempty.mpr fun t => le_level (hh t)
          ⟨t,1,t.property.2,le_rfl,trivial,by simp [h]⟩)
      · push Not at hh
        obtain ⟨t,ht⟩ := hh
        exact Or.inr (le_level le_rfl ⟨t,1,t.property.2,le_rfl,trivial,by simpa [h] using ht.le⟩)
    exact hu.elim (hp.trans ·) ((show (1:ℝ)/2 ≤ 1 by norm_num).trans ·)
  have hs := score_step p 1 (show (0:Time) ≤ 1 from zero_le_one)
  rw [level_start,pow_one] at hs
  linarith

theorem pause_score (h : v ≤ w) (hc : ∀ t ∈ Icc v w, p t = p v) :
    score p v = score p w := by
  have he : stopped p w = stopped p v := by
    ext t
    change p (min t w) = p (min t v)
    rcases le_total t v with ht|ht
    · rw [min_eq_left ht,min_eq_left (ht.trans h)]
    rw [min_eq_right ht]
    exact hc _ ⟨le_min ht h,min_le_right _ _⟩
  refine le_antisymm (score_mono p h) ((score_sum p w).tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left ?_ (by positivity)) (score_sum p v))
  simpa only [he,dist_self,mul_zero,add_zero] using level_sub p p w v n

end Thesis.Compactness

end
end

-- Source: Stage10/Balance.lean
/-! # Limits of the clocks have constant speed in the intrinsic score -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d t u a x y s ε δ : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {v w : Time} {q l : Arc}

def errorAt (f : Plane) (v : Time) := score f v - score f 0 - v.val * (score f 1 - score f 0)

theorem error_cont (v : Time) : Continuous (fun f : Plane => errorAt f v) := by
  have h (t : Time) : Continuous (fun f : Plane => score f t) :=
    score_cont.comp (continuous_id.prodMk continuous_const)
  exact ((h v).sub (h 0)).sub (continuous_const.mul ((h 1).sub (h 0)))

theorem reclock_error (hr : 0 < r) (q : Arc) (v : Time) :
    |errorAt (reclock hr q).val v| ≤ r := by
  let σ := pace hr q.val
  have hs (t : Time) : score (reclock hr q).val t = score q.val (σ.symm t) :=
    score_invariant σ.symm (fun _ => rfl) _
  have h₀ : σ.symm 0 = 0 := σ.symm_apply_eq.mpr (pace_zero hr q.val).symm
  have h₁ : σ.symm 1 = 1 := σ.symm_apply_eq.mpr (pace_one hr q.val).symm
  have hc : v.val = schedule r q.val (σ.symm v) := congrArg Subtype.val
    (σ.apply_symm_apply v).symm
  rw [schedule,eq_div_iff (duration_pos hr q.val).ne',duration] at hc
  rw [errorAt,hs,hs,hs,h₀,h₁,abs_le]
  have hh (t : Time) : r*t.val ∈ Icc (0:ℝ) r :=
    ⟨mul_nonneg hr.le t.property.1,mul_le_of_le_one_right hr.le t.property.2⟩
  constructor <;> linarith [(hh v).1,(hh v).2,(hh (σ.symm v)).1,(hh (σ.symm v)).2]

def nearLoops (δ : ℝ) : Set Plane := {f | ‖f 0‖ ≤ δ ∧ f 1 = 0 ∧ 1/2 ≤ ‖f‖ ∧
  ∀ v, 0 ≤ (f v).im ∧ |errorAt f v| ≤ δ}

theorem nearLoops_closed (δ : ℝ) : IsClosed (nearLoops δ) := by
  have he (v : Time) : Continuous (fun f : Plane => f v) := continuous_id.eval continuous_const
  change IsClosed ({f : Plane | ‖f 0‖ ≤ δ} ∩ ({f | f 1 = 0} ∩
    ({f | 1/2 ≤ ‖f‖} ∩ {f | ∀ v, 0 ≤ (f v).im ∧ |errorAt f v| ≤ δ})))
  refine (isClosed_le (he 0).norm continuous_const).inter
    ((isClosed_eq (he 1) continuous_const).inter
    ((isClosed_le continuous_const continuous_norm).inter ?_))
  simp only [ofPred_forall]
  refine isClosed_iInter fun v => ?_
  change IsClosed ({f : Plane | 0 ≤ (f v).im} ∩ {f | |errorAt f v| ≤ δ})
  exact
    (isClosed_le continuous_const (Complex.continuous_im.comp (he v))).inter
      (isClosed_le (error_cont v).abs continuous_const)

structure TimedLoop (f : Plane) : Prop where
  start : f 0 = 0
  finish : f 1 = 0
  large : 1/2 ≤ ‖f‖
  upper : ∀ v, 0 ≤ (f v).im
  balance : ∀ v, score f v - score f 0 = v.val * (score f 1 - score f 0)

theorem TimedLoop.no_pause {f : Plane} (h : TimedLoop f) (hv : v < w) :
    ∃ t ∈ Icc v w, f t ≠ f v := by
  by_contra! hp
  have he := pause_score hv.le hp
  have ht := mul_lt_mul_of_pos_right (show v.val < w.val from hv)
    ((show (0:ℝ) < 1/4 by norm_num).trans_le (score_rise h.finish h.large))
  rw [← h.balance,← h.balance,he] at ht
  exact (lt_irrefl _ ht)

theorem timed_limit {f : Plane} (h : ∀ n, f ∈ nearLoops (layer n)) : TimedLoop f := by
  have hz (x : ℝ) (hx : ∀ n, x ≤ layer n) : x ≤ 0 :=
    ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hx)
  refine ⟨norm_le_zero_iff.mp (hz _ fun n => (h n).1),(h 0).2.1,(h 0).2.2.1,
    fun t => ((h 0).2.2.2 t).1,fun t => sub_eq_zero.mp (abs_nonpos_iff.mp
      (hz _ (fun n => ((h n).2.2.2 t).2)))⟩

end Thesis.Compactness

end
end

-- Source: Stage10/Limit.lean
/-! # Rooted nonconstant loops under every subsequential planar limit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r δ : ℝ} {u : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Plane}
  {ν : ProbabilityMeasure Plane}

theorem near_mem (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1) (hδ : r ≤ δ) :
    ∀ᵐ f ∂planarLaw P p r, f ∈ nearLoops δ := by
  unfold planarLaw sampleLaw
  apply (ae_map_iff measurable_subtypeVal.aemeasurable (nearLoops_closed δ).measurableSet).mpr
  apply (ae_map_iff (retimed_measurable h hr).aemeasurable
    ((nearLoops_closed δ).measurableSet.preimage measurable_subtypeVal)).mpr
  filter_upwards [ae_cond_mem (h r hr).outer_meas] with w hw
  have hs := retimed_same p hr.1 w
  refine ⟨?_,(retimed p r w).property.2.1,?_,fun v =>
    ⟨((retimed p r w).property.2.2 v).1,?_⟩⟩
  · rw [← same_start hs,(h r hr).start,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
    exact hδ
  · exact (size_iff.mpr ((same_reaches hs _).mp hw)).le
  rw [retimed,dite_eq_left hr.1]
  exact (reclock_error hr.1 _ _).trans hδ

structure Converges (P : Measure Ω) (p : ℝ → Ω → Arc) (u : ℕ → ℝ)
    (μ : ℕ → ProbabilityMeasure Plane) (ν : ProbabilityMeasure Plane) : Prop where
  range : ∀ n, u n ∈ Ioc (0:ℝ) 1
  zero : Tendsto u atTop (𝓝[>] 0)
  law : ∀ n, (μ n : Measure Plane) = planarLaw P p (u n)
  weak : Tendsto μ atTop (𝓝 ν)

def Cluster (P : Measure Ω) (p : ℝ → Ω → Arc) (ν : ProbabilityMeasure Plane) :=
  ∃ u μ, Converges P p u μ ν

theorem Cluster.timed (hc : Cluster P p ν) (h : PlanarChords P B g p) :
    ∀ᵐ f ∂(ν : Measure Plane), TimedLoop f := by
  obtain ⟨u,μ,hc⟩ := hc
  have hl (j : ℕ) : ∀ᵐ f ∂(ν : Measure Plane), f ∈ nearLoops (layer j) := by
    have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc.weak
      (nearLoops_closed (layer j)).isOpen_compl
    have hz : (fun n => (μ n : Measure Plane) (nearLoops (layer j))ᶜ) =ᶠ[atTop]
        fun _ => (0:ℝ≥0∞) := by
      filter_upwards [((tendsto_nhdsWithin_iff.mp hc.zero).1.eventually (gt_mem_nhds
        (layer_pos j)))] with n hn
      rw [hc.law]
      exact ae_iff.mp (near_mem h (hc.range n) hn.le)
    rw [liminf_congr hz,liminf_const] at ht
    exact ae_iff.mpr (le_antisymm ht bot_le)
  exact (ae_all_iff.mpr hl).mono fun _ hf => timed_limit hf

theorem extract_paths (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hu : ∀ n, u n ∈ Ioc (0:ℝ) 1) (hz : Tendsto u atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure Plane) (ν : ProbabilityMeasure Plane),
      StrictMono φ ∧ Converges P p (u ∘ φ) μ ν ∧ ∀ᵐ f ∂(ν : Measure Plane), TimedLoop f := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hp (n : ℕ) : IsProbabilityMeasure (planarLaw P p (u n)) := by
    have hi := sample_prob ((h _ (hu n)).outer_pos hB hg hg' (hu n).1) (retimed p (u n))
    unfold planarLaw
    infer_instance
  let m : ℕ → ProbabilityMeasure Plane := fun n => ⟨_,hp n⟩
  have hk : IsCompact (closure (range m)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    obtain ⟨K,hK,hs⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (tight_paths hB hg hg' h) ε hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact hs _ ⟨_,hu n,rfl⟩
  obtain ⟨ν,_,φ,hφ,hl⟩ := hk.tendsto_subseq fun n => subset_closure (mem_range_self n)
  have hc : Converges P p (u ∘ φ) (m ∘ φ) ν :=
    ⟨fun n => hu _,hz.comp hφ.tendsto_atTop,fun _ => rfl,hl⟩
  exact ⟨φ,_,ν,hφ,hc,Cluster.timed ⟨_,_,hc⟩ h⟩

end Thesis.Compactness

end
end

-- Source: Stage10/Representation.lean
/-! # Representing a planar cluster law on arcs when the mark is avoided -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r δ : ℝ} {u : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Plane}
  {ν : ProbabilityMeasure Plane}

theorem avoids_open : IsOpen {f : Plane | ∀ t, f t ≠ Complex.I} := by
  have hc : IsClosed {x : Plane × Time | x.1 x.2 = Complex.I} :=
    isClosed_eq (continuous_fst.eval continuous_snd) continuous_const
  have he : {f : Plane | ∀ t, f t ≠ Complex.I} =
      (Prod.fst '' {x : Plane × Time | x.1 x.2 = Complex.I})ᶜ := by
    ext f
    simp
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

theorem arc_embedding : MeasurableEmbedding (Subtype.val : Arc → Plane) := by
  have he (v : Time) : Continuous (fun f : Plane => (f v).im) :=
    Complex.continuous_im.comp (continuous_id.eval continuous_const)
  have hu : IsClosed {f : Plane | ∀ t, 0 ≤ (f t).im} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le continuous_const (he t)
  have hf : IsClosed {f : Plane | f 1 = 0} := isClosed_eq (continuous_id.eval continuous_const)
    continuous_const
  refine MeasurableEmbedding.subtypeVal (s := {f : Plane | (f 0).im = 0 ∧ f 1 = 0 ∧
    ∀ t, 0 ≤ (f t).im ∧ f t ≠ Complex.I}) ?_
  have hs := ((isClosed_eq (he 0) (continuous_const (y := 0))).measurableSet.inter
    (hf.measurableSet.inter (hu.measurableSet.inter avoids_open.measurableSet)))
  convert hs using 1
  ext f
  simp [forall_and]

def Regular (f : Plane) := (∀ t, f t ≠ Complex.I) ∧ InjOn f (Iio (1:Time))

theorem Cluster.represent (hc : Cluster P p ν) (h : PlanarChords P B g p)
    (hs : ∀ᵐ f ∂(ν : Measure Plane), Regular f) :
    ∃ ρ : ProbabilityMeasure Arc, (ρ : Measure Arc).map Subtype.val = (ν : Measure Plane) ∧
      (∀ᵐ q ∂(ρ : Measure Arc), q.val 0 = 0) ∧ ∀ᵐ q ∂(ρ : Measure Arc), SimpleArc q := by
  have ht := hc.timed h
  let m : Measure Arc := (ν : Measure Plane).comap Subtype.val
  have he : m.map Subtype.val = (ν : Measure Plane) := by
    unfold m
    rw [arc_embedding.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ht,hs] with f hf hh
    exact ⟨⟨f,by simp [hf.start],hf.finish,fun t => ⟨hf.upper t,hh.1 t⟩⟩,rfl⟩
  have hm : IsProbabilityMeasure m := by
    rw [← Measure.isProbabilityMeasure_map_iff arc_embedding.measurable.aemeasurable,he]
    infer_instance
  rw [← he,arc_embedding.ae_map_iff] at ht hs
  exact ⟨⟨m,hm⟩,he,ht.mono fun _ hf => hf.start,hs.mono fun _ hf => hf.2⟩

end Thesis.Compactness

end
end

-- Source: Stage10/Observables.lean
/-! # Subsequential convergence for every bounded continuous curve observable -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r δ : ℝ} {u : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Plane}
  {ν : ProbabilityMeasure Plane}

theorem planar_mean (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1)
    (F : BoundedContinuousFunction Curve ℝ) :
    curveMean P p F r = ∫ f, F (quotientPath f) ∂planarLaw P p r := by
  have hm := (curve_test F).1.measurable
  have hf : Continuous (fun f : Plane => F (quotientPath f)) :=
    F.continuous.comp quotient_lipschitz.continuous
  rw [curveMean,planarLaw,integral_map measurable_subtypeVal.aemeasurable
      hf.measurable.aestronglyMeasurable,
    sampleLaw,sampleLaw,integral_map (h _ hr).measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map (retimed_measurable h hr).aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    congrArg F (quotient_equal (retimed_same p hr.1 w)))

theorem Converges.observables (hc : Converges P p u μ ν) (h : PlanarChords P B g p)
    (F : BoundedContinuousFunction Curve ℝ) :
    Tendsto (curveMean P p F ∘ u) atTop
      (𝓝 (∫ f, F (quotientPath f) ∂(ν : Measure Plane))) := by
  have hi := ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le ‖F‖
    (F.continuous.comp quotient_lipschitz.continuous) (fun _ => F.norm_coe_le_norm _) hc.weak
  apply hi.congr'
  filter_upwards with n
  rw [Function.comp_apply,planar_mean h (hc.range n),hc.law]
  rfl

theorem Converges.weighted (hc : Converges P p u μ ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (F : BoundedContinuousFunction Curve ℝ) :
    Tendsto (weightedTest g P p (fun q => F (quotientPath q.val)) ∘ u) atTop
      (𝓝 (cutoffMass g (1/2) * ∫ f, F (quotientPath f) ∂(ν : Measure Plane))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply (((weight_limit hB hg hg' h).comp hc.zero).mul (hc.observables h F)).congr'
  refine Eventually.of_forall fun n => ?_
  have hp := h _ (hc.range n)
  exact (weight_times (hp.outer_pos hB hg hg' (hc.range n).1) hp.measurable
    (Eventually.of_forall fun _ => ⟨Homeomorph.refl _,rfl,rfl,fun _ => rfl⟩) (curve_test F)).symm

end Thesis.Compactness

end
end

-- Source: Stage10/Identification.lean
/-! # Identifying the curve law across subsequences suffices for full convergence -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r δ : ℝ} {u : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Plane}
  {ν : ProbabilityMeasure Plane}

def Identified (P : Measure Ω) (p : ℝ → Ω → Arc) (ν : ProbabilityMeasure Plane) :=
  ∀ ρ : ProbabilityMeasure Plane, Cluster P p ρ →
    (ρ : Measure Plane).map quotientPath = (ν : Measure Plane).map quotientPath

theorem Identified.limit (hi : Identified P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (F : BoundedContinuousFunction Curve ℝ) :
    Tendsto (weightedTest g P p (fun q => F (quotientPath q.val))) (𝓝[>] (0:ℝ))
      (𝓝 (cutoffMass g (1/2) * ∫ f, F (quotientPath f) ∂(ν : Measure Plane))) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually (show Ioc (0:ℝ) 1 ∈ 𝓝[>] 0 from
    Ioc_mem_nhdsGT one_pos))
  let v := fun n => u (n+N)
  obtain ⟨φ,μ,ρ,_,hc,_⟩ := extract_paths hB hg hg' h
    (u := v) (fun n => hN _ (Nat.le_add_left _ _)) (hu.comp (tendsto_add_atTop_nat N))
  have he := hi ρ ⟨_,_,hc⟩
  have ht := congrArg (fun m : Measure Curve => ∫ c, F c ∂m) he
  simp only [integral_map quotient_lipschitz.continuous.measurable.aemeasurable
    F.continuous.measurable.aestronglyMeasurable] at ht
  rw [← ht]
  exact ⟨fun n => φ n+N,hc.weighted hB hg hg' h F⟩

theorem Cluster.construct (hc : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (hs : ∀ᵐ f ∂(ν : Measure Plane), Regular f) (hi : Identified P p ν) :
    ∃ m, Bubble g P p m := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ρ,he,hr,hj⟩ := hc.represent h hs
  let M := cutoffMass g (1/2)
  have hm : 0 ≤ M := (cutoff_pos hB hg hg' (s := 1/2) (by norm_num)).le
  have hf := cutoff_finite M hr
  have hl : OnCurves g P p (1/2) (cutoff M ρ) := by
    intro F K _
    have ht := hi.limit hB hg hg' h F
    have hv : Continuous (fun f : Plane => F (quotientPath f)) :=
      F.continuous.comp quotient_lipschitz.continuous
    rw [← he,integral_map arc_embedding.measurable.aemeasurable
      hv.measurable.aestronglyMeasurable] at ht
    rw [half_test]
    unfold forgetSpeed
    rw [cutoff_integral hm hr (curve_test F).1]
    exact ht
  exact ⟨_,(half_cut.mp (hl.lift h)).extend hB hg hg' h (cutoff_simple M hr hj)⟩

end Thesis.Compactness

end
end

-- Source: Stage10/Separation.lean
/-! # Supplying the modulus field in the finite-chord approach -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r δ : ℝ} {u : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Plane}
  {ν : ProbabilityMeasure Plane}

structure Separation (P : Measure Ω) (p : ℝ → Ω → Arc) (u : ℕ → ℝ) : Prop where
  range : ∀ n, u n ∈ Ioc (0:ℝ) 1
  zero : Tendsto u atTop (𝓝[>] 0)
  bounds : ∀ η : ℝ≥0∞, 0 < η → ∃ S : Set Plane,
    (∀ t, ∃ d > 0, ∀ f ∈ S, d ≤ dist (f t) Complex.I) ∧
    (∀ s t : Time, s < 1 → t < 1 → s ≠ t →
      ∃ d > 0, ∀ f ∈ S, d ≤ dist (f s) (f t)) ∧
    ∀ n, sampleLaw P (p (u n)) (retimed p (u n)) {a | a.val ∉ S} ≤ η

theorem Separation.shape (e : Separation P p u) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ShapeEstimates P p u (retimed p ∘ u) := by
  refine ⟨e.range,e.zero,fun n => retimed_measurable h (e.range n),
    fun n => Eventually.of_forall (retimed_same p (e.range n).1),fun η hη => ?_⟩
  have hp := ENNReal.half_pos hη.ne'
  obtain ⟨S,ha,hs,hl⟩ := e.bounds _ hp
  obtain ⟨δ,hδ,ht⟩ := common_modulus hB hg hg' h hp
  refine ⟨S ∩ family δ,⟨(family_equicontinuous hδ).comp
    (fun f : ↥(S ∩ family δ) => ⟨f.val,f.property.2⟩),?_,?_⟩,fun n => ?_⟩
  · intro t
    obtain ⟨d,hd,hg⟩ := ha t
    exact ⟨d,hd,fun f hf => hg f hf.1⟩
  · intro v w hv hw hvw
    obtain ⟨d,hd,hg⟩ := hs v w hv hw hvw
    exact ⟨d,hd,fun f hf => hg f hf.1⟩
  have hu : {a : Arc | a.val ∉ S ∩ family δ} ⊆ {a | a.val ∉ S} ∪ {a | a.val ∉ family δ} :=
    fun _ ha => or_iff_not_imp_left.mpr fun hb hc => ha ⟨not_not.mp hb,hc⟩
  exact (measure_mono hu).trans ((measure_union_le _ _).trans
    ((add_le_add (hl n) (ht _ (e.range n))).trans_eq (ENNReal.add_halves η)))

end Thesis.Compactness

end
end

-- Source: Stage10/Proposition.lean
/-! # Revised Proposition 1.1.5 after unconditional planar tightness -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary
namespace Thesis.Compactness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r δ : ℝ} {u : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Plane}
  {ν : ProbabilityMeasure Plane}

theorem exists_cluster (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) :
    ∃ ν : ProbabilityMeasure Plane, Cluster P p ν ∧
      ∀ᵐ f ∂(ν : Measure Plane), TimedLoop f := by
  have hu (n : ℕ) : layer n ∈ Ioc (0:ℝ) 1 := by
    exact ⟨layer_pos n,div_le_self zero_le_one (by simp)⟩
  have hz : Tendsto layer atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall layer_pos⟩
  obtain ⟨_,_,ν,_,hc,ht⟩ := extract_paths hB hg hg' h hu hz
  exact ⟨ν,⟨_,_,hc⟩,ht⟩

/-- The first three conclusions hold for Brownian chords. Either of the two
remaining criteria suffices to construct the ordered rooted bubble law. -/
theorem proposition_1_1_5 [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ p, PlanarChords P B (√κ) p ∧
      IsTightMeasureSet (planarLaw P p '' Ioc (0:ℝ) 1) ∧
      (∃ ν : ProbabilityMeasure Plane, Cluster P p ν ∧
        ∀ᵐ f ∂(ν : Measure Plane), TimedLoop f) ∧
      (((∃ ν : ProbabilityMeasure Plane, Cluster P p ν ∧
          (∀ᵐ f ∂(ν : Measure Plane), Regular f) ∧ Identified P p ν) ∨
        ((∃ u, Separation P p u) ∧ ConditionalStable P p)) →
        ∃ m : Measure Root, Bubble (√κ) P p m ∧ SigmaFinite (ordered m) ∧
          ordered m univ = ∞ ∧ WeakEndpoint (√κ) P p (ordered m) ∧
          (∀ s > 0, m.real (above s) = cutoffMass (√κ) s) ∧
          m.real encloses = massConstant (shape (√κ)) ∧ 0 < m encloses ∧ m encloses < ∞ ∧
          NullMeasurableSet encloses m ∧ IsProbabilityMeasure (ProbabilityTheory.cond m encloses) ∧
          Formula κ m) := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨p,h⟩ := planar_chords hB hg hg'
  refine ⟨p,h,tight_paths hB hg hg' h,exists_cluster hB hg hg' h,fun hc => ?_⟩
  have he : ∃ m, Bubble (√κ) P p m := by
    rcases hc with ⟨_,hv,hs,hi⟩|⟨⟨_,e⟩,hs⟩
    · exact hv.construct hB hg hg' h hs hi
    exact (hs.stable hB hg hg' h).construct hB hg hg' h
      ((e.shape hB hg hg' h).estimates hB hg hg' h)
  obtain ⟨m,hb⟩ := he
  obtain ⟨hm,hp,hf⟩ := hb.mass hB hg hg' h
  obtain ⟨hn,ht⟩ := hb.condition hB hg hg' h
  refine ⟨m,hb,hb.sigma_ordered,?_,hb.weak h,fun _ hs => bubble_cutoff hB hg hg' h hb hs,
    hm,hp,hf,hn,ht,hb.formula hB hk hk' h⟩
  rw [ordered,Measure.map_apply forget_cont.measurable MeasurableSet.univ,preimage_univ]
  exact hb.infinite hB hg hg' h

end Thesis.Compactness

end
end
