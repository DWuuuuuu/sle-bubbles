module
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import SLE.Internal.Tightness

-- Source: Stage11/Barrier.lean
/-! # The image of the small circle separates the exterior from the pole -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}

theorem barrier (hb : Simple b) (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : clearance b d t) (hr : 0 < r) (hz : z ∈ surviving b t)
    (hl : 48*r/d < ‖transport b t r z‖) : ‖z-1‖ < d/16 := by
  let A := ‖(r:ℂ) * deriv (G b t) 1‖
  let R := A / (48*r/d)
  have hu := one_domain hb ht
  have hp : 0 < 48*r/d := by positivity
  have hR : 0 < R := div_pos (norm_pos_iff.mpr (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr hr.ne') (regular hb.cont ht hu))) hp
  have he (u : ℂ) (hu' : u ∈ surviving b t) :
      G b t u ∈ ball (G b t 1) R ↔ 48*r/d < ‖transport b t r u‖ := by
    have hn : G b t 1 ≠ G b t u := by
      intro h
      have he := LoewnerFlow.injective hb.cont ht hu hu'.2 h
      exact (show 0 < u.im from hu'.1).ne (by rw [← he,Complex.one_im])
    rw [mem_ball,dist_comm,dist_eq_norm,transport,norm_div,
      lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
    unfold R A
    rw [lt_div_iff₀ hp,mul_comm]
  let S := Geometry.upper ∩ ball (G b t 1) R
  have hcv : Convex ℝ Geometry.upper := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hs : IsPreconnected S := (hcv.inter (convex_ball _ _)).isPreconnected
  have hf := conformal hb.cont ht
  have hcont : ContinuousAt (G b t) 1 :=
    (differentiableAt_of_deriv_ne_zero (regular hb.cont ht hu)).continuousAt
  have hx : ∃ x ∈ surviving b t, ‖x-1‖ < d/16 ∧ G b t x ∈ S := by
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hcont R hR
    obtain ⟨e,he₀,he'⟩ := exists_between (lt_min hδ (show 0 < d/16 by positivity))
    let x : ℂ := 1+e*Complex.I
    have hx : ‖x-1‖ = e := by simp [x,abs_of_pos he₀]
    have hw : x ∈ surviving b t := ⟨show 0 < x.im by simpa [x] using he₀,
      clear_ball hb ht hd' hc (mem_ball_iff_norm.mpr (by rw [hx]; linarith [(lt_min_iff.mp he').2]))⟩
    exact ⟨x,hw,by rw [hx]; exact (lt_min_iff.mp he').2,hf.into hw,
      hδ' (by rw [dist_eq_norm,hx]; exact (lt_min_iff.mp he').1)⟩
  obtain ⟨x,hx,hxx,hxs⟩ := hx
  by_contra! h
  have hzs : G b t z ∈ S := ⟨hf.into hz,(he z hz).mpr hl⟩
  have hi : ContinuousOn (fun y => ‖inverse b t y - 1‖) S :=
    ((hf.inv.continuousOn.mono inter_subset_left).sub (continuousOn_const (c := (1:ℂ)))).norm
  obtain ⟨y,hy,hy'⟩ := hs.intermediate_value hxs hzs hi
    (show d/16 ∈ Icc ‖inverse b t (G b t x)-1‖ ‖inverse b t (G b t z)-1‖ by
      rw [hf.left hx,hf.left hz]; exact ⟨hxx.le,h⟩)
  change ‖inverse b t y - 1‖ = d/16 at hy'
  have hv := hf.back hy.1
  have hm := (he _ hv).mp (by rw [hf.right hy.1]; exact hy.2)
  have hn : inverse b t y ≠ 1 := fun h => by
    rw [h,sub_self,norm_zero] at hy'
    linarith
  have hd₁ := transport_error hb ht hd hd' hc hr hn hy'.le
  have hd₂ : ‖(r:ℂ)/(1-inverse b t y)‖ = 16*r/d := by
    rw [norm_div,norm_sub_rev,hy',Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    ring
  linarith [norm_le_insert' (transport b t r (inverse b t y)) ((r:ℂ)/(1-inverse b t y)),
    show 48*r/d = 32*r/d+16*r/d by ring]

end Thesis.Bridge

end
end

-- Source: Stage11/Patch.lean
/-! # The normalized forward map is uniformly Lipschitz away from the initial segment -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}

def chart (b : ℝ → ℝ) (t r : ℝ) (z : ℂ) :=
  transport b t r (1 - (r:ℂ)/z)

theorem chart_far (hb : Simple b) (ht : 0 ≤ t) (hr : 0 < r) (hra : r ≤ a)
    (hc : Before b r a t) (hz : 16*a < ‖z‖) :
    DifferentiableAt ℂ (chart b t r) z ∧ dist (chart b t r z) z ≤ 32*a := by
  have ha := hr.trans_le hra
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu : 1 - (r:ℂ)/z ≠ 1 := by
    intro h
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hn (sub_eq_self.mp h)
  have hl : ‖1 - (r:ℂ)/z - 1‖ ≤ r/a/16 := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr,div_div]
    exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
  have hd := div_pos hr ha
  have hd' := (div_le_one ha).mpr hra
  have hs := before_clear hb hr ha hc
  have hy := clear_ball hb ht hd' hs (mem_ball_iff_norm.mpr (hl.trans_lt (by linarith)))
  constructor
  · have hf : DifferentiableAt ℂ (G b t) (1-(r:ℂ)/z) := differentiableAt_of_deriv_ne_zero (regular hb.cont ht hy)
    have hne : G b t 1 - G b t (1-(r:ℂ)/z) ≠ 0 :=
      sub_ne_zero.mpr fun he => hu (LoewnerFlow.injective hb.cont ht hy (one_domain hb ht) he.symm)
    have hh : DifferentiableAt ℂ (fun y : ℂ => 1-(r:ℂ)/y) z := by fun_prop
    have hf' := hf.comp z hh
    exact (differentiableAt_const _).div ((differentiableAt_const _).sub hf') hne
  · have he := transport_error hb ht hd hd' hs hr hu hl
    rw [sub_sub_cancel,div_div_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')] at he
    rw [dist_eq_norm]
    exact he.trans_eq (by field_simp)

theorem chart_close (hb : Simple b) (ht : 0 ≤ t) (hr : 0 < r) (hra : r ≤ a)
    (hc : Before b r a t) (hz : 17*a ≤ ‖z‖) (hu : dist u z < a) :
    dist (chart b t r u) (chart b t r z) ≤ 65 * dist u z := by
  have ha := hr.trans_le hra
  have hv (w : ℂ) (hw : w ∈ ball z a) : 16*a < ‖w‖ := by
    rw [mem_ball,dist_comm,dist_eq_norm] at hw
    linarith [norm_le_insert' z w]
  have hl := fun w hw => chart_far hb ht hr hra hc (hv w hw)
  have hh : DifferentiableOn ℂ (chart b t r) (ball z a) :=
    fun w hw => (hl w hw).1.differentiableWithinAt
  have hm : MapsTo (chart b t r) (ball z a) (closedBall (chart b t r z) (65*a)) := by
    intro w hw
    have := (hl z (mem_ball_self ha)).2
    apply mem_closedBall.mpr
    linarith [(hl w hw).2,dist_triangle (chart b t r w) w z,
      dist_triangle (chart b t r w) z (chart b t r z),dist_comm (chart b t r z) z,mem_ball.mp hw]
  simpa only [mul_div_cancel_right₀ _ ha.ne'] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hh hm (mem_ball.mpr hu)

theorem chart_spot (hb : Simple b) (ht : 0 ≤ t) (hf : Simple (fresh b t))
    (hq : Follows q b r) (hl : Follows l (zoom (fresh b t) (spanAt b t)) 1)
    (hr : 0 < r) (hv : v.val < 1) (hs : t < toTime v.val) :
    chart b t r (q.val v) = mult b t r * l.val (resync t (spanAt b t) v) := by
  rw [chart,hq _ hv,spot,div_div_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),
    sub_sub_cancel,transport_fresh hb ht hf hl hv hs]

end Thesis.Bridge

end
end

-- Source: Stage11/Height.lean
/-! # A comparison of imaginary height and the two-point derivatives -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}
variable {n : ℕ}

def loss (n : ℕ) (b : ℝ → ℝ) (z : ℂ) (t : ℝ) :=
  -2 / floorRad n (sol n b z t - b t) / floorRad n (sol n b z t - b t)

theorem loss_cont (n : ℕ) (hb : Continuous b) (z : ℂ) : Continuous (loss n b z) := by
  have hc : Continuous (fun t => floorRad n (sol n b z t - b t)) :=
    continuous_const.max ((sol_cont n hb z).sub hb.ofReal).norm
  exact (continuous_const.div hc (fun _ => (floor_pos _ _).ne')).div hc
    (fun _ => (floor_pos _ _).ne')

theorem loss_eq (n : ℕ) (hb : Continuous b) (z : ℂ) (t : ℝ) :
    (sol n b z t).im = z.im * exp (∫ s in (0:ℝ)..t, loss n b z s) := by
  let d := fun t => floorRad n (sol n b z t - b t)
  let a := fun t => -2 / d t / d t
  let f := fun t => ∫ s in (0:ℝ)..t, a s
  have hd (t) : 0 < d t := floor_pos n _
  have hc : Continuous d := continuous_const.max ((sol_cont n hb z).sub hb.ofReal).norm
  have ha : Continuous a := (continuous_const.div hc (fun t => (hd t).ne')).div hc
    (fun t => (hd t).ne')
  have hf (t) : HasDerivAt f (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have h0 : f 0 = 0 := by simp [f]
  have hy (t) : HasDerivAt (fun s => (sol n b z s).im) ((sol n b z t).im * a t) t := by
    convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (sol_deriv n hb z t) using 1
    simp [a,d,field,kernel,ballDiv,Complex.div_ofReal_im]
    ring
  let q := fun t => (sol n b z t).im / exp (f t)
  have hq (t) : HasDerivAt q 0 t := by
    convert! (hy t).div (hf t).exp (exp_pos _).ne' using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (hq s).differentiableAt)
    (fun s => (hq s).deriv) t 0
  exact (div_eq_iff (exp_pos _).ne').mp (he.trans (by simp [q,h0,sol_zero]))

theorem rate_ineq (hb : Simple b) (h₁ : Safe n b 1 t) (hz : Safe n b z t)
    (hs : s ∈ Icc 0 t) :
    (factorRate n b 1 1 s).re + loss n b z s ≤ 2*(factorRate n b 1 z s).re := by
  have ha : (inverseGap n b 1 s).im = 0 := by
    rw [inverseGap,atTime,max_eq_left hs.1,kernel_exact (h₁.safe_sol hs).le,Complex.inv_im,
      ← h₁.eq_sol hb.cont hs,Complex.sub_im,real_value hb hs.1 (one_domain hb hs.1) Complex.one_im]
    simp
  have hl : loss n b z s = -2*‖inverseGap n b z s‖^2 := by
    rw [loss,floorRad,max_eq_right (hz.safe_sol hs).le,inverseGap,atTime,max_eq_left hs.1,
      kernel_exact (hz.safe_sol hs).le,norm_inv]
    ring
  rw [hl,Complex.sq_norm,Complex.normSq_apply]
  simp only [factorRate,Complex.mul_re,Complex.mul_im,ha,Complex.neg_re,Complex.neg_im,
    Complex.re_ofNat,Complex.im_ofNat]
  nlinarith [sq_nonneg ((inverseGap n b 1 s).re - (inverseGap n b z s).re)]

theorem factor_ineq (hb : Simple b) (ht : 0 ≤ t) (h₁ : Safe n b 1 t) (hz : Safe n b z t) :
    ‖LoewnerFlow.factor n b 1 1 t‖ * exp (∫ s in (0:ℝ)..t, loss n b z s) ≤
      ‖LoewnerFlow.factor n b 1 z t‖^2 := by
  have hf (u) := (rate_cont n hb.cont 1 u).intervalIntegrable (μ := volume) 0 t
  have hi (u) : IntervalIntegrable (fun s => (factorRate n b 1 u s).re) volume 0 t :=
    (Complex.continuous_re.comp (rate_cont n hb.cont 1 u)).intervalIntegrable
    (μ := volume) 0 t
  have he (u) : (∫ s in (0:ℝ)..t, (factorRate n b 1 u s).re) =
      (∫ s in (0:ℝ)..t, factorRate n b 1 u s).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hf u)
  rw [LoewnerFlow.factor,LoewnerFlow.factor,Complex.norm_exp,Complex.norm_exp,
    ← exp_add,pow_two,← exp_add,exp_le_exp,← he 1,← he z,← two_mul,
    ← intervalIntegral.integral_const_mul]
  have ha := (loss_cont n hb.cont z).intervalIntegrable (μ := volume) 0 t
  rw [← intervalIntegral.integral_add (hi 1) ha]
  exact intervalIntegral.integral_mono_on ht ((hi 1).add ha) ((hi z).const_mul 2)
    fun _ hs => rate_ineq hb h₁ hz hs

end Thesis.Bridge

end
end

-- Source: Stage11/Vertical.lean
/-! # The normalized forward image cannot gain imaginary height -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}

theorem vertical_sq (hb : Simple b) (ht : 0 ≤ t) (hz : z ∈ surviving b t) :
    ‖deriv (G b t) 1‖ * (G b t z).im * ‖1-z‖^2 ≤ z.im * ‖G b t 1-G b t z‖^2 := by
  obtain ⟨n,hn⟩ := one_domain hb ht
  obtain ⟨m,hm⟩ := hz.2
  obtain ⟨k,hk⟩ := exists_ix _ (lt_min (layer_pos n) (layer_pos m))
  have h₁ := hn.finer hb.cont (lt_min_iff.mp hk).1.le
  have h₂ := hm.finer hb.cont (lt_min_iff.mp hk).2.le
  have hi := right_mem_Icc.mpr ht
  rw [norm_sub_rev (G b t 1),h₁.eq_sol hb.cont hi,h₂.eq_sol hb.cont hi,
    (h₁.derivative hb.cont hi).deriv,h₁.difference h₂ hb.cont hi,norm_mul,mul_pow,
    loss_eq k hb.cont z,norm_sub_rev (1:ℂ)]
  have hx := mul_le_mul_of_nonneg_left (factor_ineq hb ht h₁ h₂)
    (mul_nonneg (show 0 ≤ z.im from (show 0 < z.im from hz.1).le) (sq_nonneg ‖z-1‖))
  linarith only [hx]

theorem vertical (hb : Simple b) (ht : 0 ≤ t) (hz : z ∈ surviving b t) (hr : 0 < r) :
    (transport b t r z).im ≤ ((r:ℂ)/(1-z)).im := by
  obtain ⟨x,hx,hx'⟩ := real_deriv hb ht
  have hn : (1:ℂ) ≠ z := fun he => (show 0 < z.im from hz.1).ne (by rw [← he,Complex.one_im])
  have hm : G b t 1 ≠ G b t z :=
    fun he => hn (LoewnerFlow.injective hb.cont ht (one_domain hb ht) hz.2 he)
  have hs := vertical_sq hb ht hz
  rw [hx',Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hs
  simp only [transport,hx',← Complex.ofReal_mul,Complex.div_im,Complex.ofReal_im,zero_mul,
    zero_div,zero_sub,Complex.ofReal_re,Complex.sub_im,Complex.one_im,Complex.normSq_eq_norm_sq,
    real_value hb ht (one_domain hb ht) Complex.one_im, mul_neg, neg_div,neg_neg]
  rw [div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hm)) 2)
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)]
  linarith only [mul_le_mul_of_nonneg_left hs hr.le]

theorem scale_pos (hb : Simple b) (ht : 0 ≤ t) (hr : 0 < r) :
    0 < ‖mult b t r‖ ∧ mult b t r = (‖mult b t r‖:ℂ) := by
  obtain ⟨x,hx,hx'⟩ := real_deriv hb ht
  have hc := div_pos (mul_pos hr hx) (span_pos hb ht)
  rw [mult,hx',← Complex.ofReal_mul,← Complex.ofReal_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hc]
  exact ⟨hc,rfl⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Align.lean
/-! # Surjective monotone alignments in the ordered curve metric -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}

theorem resync_one (t x : ℝ) : resync t x 1 = 1 :=
  ite_eq_right (by exact lt_irrefl (1:ℝ))

theorem resync_before (hv : v.val < 1) (hs : toTime v.val ≤ t) (x : ℝ) :
    resync t x v = 0 := by
  have he := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sq_nonneg x)
  ext
  simp [resync,hv,stamp,max_eq_left he]

theorem resync_onto (ht : 0 ≤ t) (hx : 0 < x) : Function.Surjective (resync t x) := by
  intro v
  rcases v.property.2.eq_or_lt with h|h
  · exact ⟨1,(resync_one _ _).trans (Subtype.ext h.symm)⟩
  let u := t+x^2*toTime v.val
  have hu : 0 ≤ u := add_nonneg ht (mul_nonneg (sq_nonneg _) (toTime_pos h))
  refine ⟨stamp u,?_⟩
  rw [resync,ite_eq_left (stamp_lt _),time_stamp hu,show u-t = x^2*toTime v.val by
    unfold u; ring,mul_div_cancel_left₀ _ (pow_ne_zero 2 hx.ne')]
  have he := time_stamp (toTime_pos h)
  rcases lt_trichotomy (stamp (toTime v.val)) v with hl|hl|hl
  · exact ((time_strict hl h).ne he).elim
  · exact hl
  · exact ((time_strict hl (stamp_lt _)).ne he.symm).elim

theorem approx_clock {τ : Time → Time} (hm : Monotone τ) (hc : Continuous τ)
    (h₀' : τ 0 = 0) (h₁' : τ 1 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Time ≃ₜ Time, σ 0 = 0 ∧ σ 1 = 1 ∧ ∀ t, dist (τ t) (σ t) < ε := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hε (show (0:ℝ) < 1 from zero_lt_one))
  have hdε := hd'.trans_le (min_le_left _ _)
  have hd₁ := hd'.trans_le (min_le_right _ _)
  let f : Time → Time := fun t => ⟨(1-d)*(τ t).val+d*t.val,by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) (τ t).2.1) (mul_nonneg hd.le t.2.1)
    nlinarith [(τ t).2.2,t.2.2]⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtypeVal.comp hc)).add
      (continuous_const.mul continuous_subtypeVal)) _
  have h₀ : f 0 = 0 := by ext; simp [f,h₀']
  have h₁ : f 1 = 1 := by ext; simp [f,h₁']
  have hm : StrictMono f := by
    intro s t hst
    change s.val < t.val at hst
    have hv : (τ s).val ≤ (τ t).val := hm hst.le
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-d))
      (mul_lt_mul_of_pos_left hst hd)
  have hs : Function.Surjective f := by
    intro t
    apply intermediate_value_univ 0 1 hf
    rw [h₀,h₁]
    exact ⟨t.2.1,t.2.2⟩
  refine ⟨(hm.orderIsoOfSurjective f hs).toHomeomorph,h₀,h₁,fun t => ?_⟩
  change dist (τ t).val ((1-d)*(τ t).val+d*t.val) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith [t.2.1,t.2.2,(τ t).2.1,(τ t).2.2]


theorem align_bound {f k : Plane} {τ : Time → Time} (hm : Monotone τ)
    (hs : Function.Surjective τ) (ha : 0 ≤ a) (he : ∀ t, dist (f t) (k (τ t)) ≤ a) :
    dist (quotientPath f) (quotientPath k) ≤ a := by
  obtain ⟨x,hx⟩ := hs 0
  obtain ⟨y,hy⟩ := hs 1
  have h₀ : τ 0 = 0 := le_antisymm ((hm (show 0 ≤ x from x.property.1)).trans hx.le) (τ 0).property.1
  have h₁ : τ 1 = 1 := le_antisymm (τ 1).property.2 (hy.symm.le.trans (hm y.property.2))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous k.continuous) ε hε
  obtain ⟨σ,hz,ho,hσ⟩ := approx_clock hm (hm.continuous_of_surjective hs) h₀ h₁ hd
  rw [curve_distance]
  refine (frechet_le f k ⟨σ,hz,ho⟩).trans
    ((ContinuousMap.dist_le (add_nonneg ha hε.le)).mpr fun t => ?_)
  exact (dist_triangle (f t) (k (τ t)) (k (σ t))).trans (add_le_add (he t) (h (hσ t)).le)

end Thesis.Bridge

end
end

-- Source: Stage11/Relation.lean
/-! # A two-sided comparison with the scaled future, retaining height and order -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}
variable {f k : Plane} {τ : Time → Time}

structure Match (a c : ℝ) (f k : Plane) (τ : Time → Time) : Prop where
  scale : c ∈ Icc (0:ℝ) (32*a)
  mono : Monotone τ
  onto : Function.Surjective τ
  near : ∀ v, dist (f v) ((c:ℂ)*k (τ v)) ≤ 64*a
  height : ∀ v, c * (k (τ v)).im ≤ (f v).im
  pair : ∀ v w, 18*a ≤ ‖f v‖ → dist (f w) (f v) < a →
    dist ((c:ℂ)*k (τ w)) ((c:ℂ)*k (τ v)) ≤ 65 * dist (f w) (f v)

theorem comparison (hb : Simple b) (ht : 0 ≤ t) (hf : Simple (fresh b t))
    (hq : Follows q b r) (hl : Follows l (zoom (fresh b t) (spanAt b t)) 1)
    (h₀ : l.val 0 = 1) (hr : 0 < r) (hra : r ≤ a) (hc : Before b r a t) :
    Match a ‖mult b t r‖ q.val l.val (resync t (spanAt b t)) := by
  have ha := hr.trans_le hra
  have hd := div_pos hr ha
  have hd' := (div_le_one ha).mpr hra
  have hs := before_clear hb hr ha hc
  have he := (scale_pos hb ht hr).2
  have hm : ‖mult b t r‖ ≤ 32*a := (mult_le hb ht hd hd' hs hr).trans_eq (by field_simp)
  let σ := resync t (spanAt b t)
  have aux (v : Time) : dist (q.val v) (mult b t r * l.val (σ v)) ≤ 64*a ∧
      (mult b t r * l.val (σ v)).im ≤ (q.val v).im := by
    rcases v.property.2.eq_or_lt with hv|hv
    · have hv' : v = 1 := Subtype.ext hv
      simp only [hv',σ,resync_one,q.property.2.1,l.property.2.1,mul_zero,dist_self]
      exact ⟨by positivity,le_rfl⟩
    rcases le_or_gt (toTime v.val) t with h|h
    · rw [show σ v = 0 from resync_before hv h _,h₀,mul_one]
      have hu : ‖q.val v‖ ≤ a := by rw [hq v hv]; exact hc _ ⟨toTime_pos hv,h⟩
      refine ⟨?_,by rw [he,Complex.ofReal_im]; exact (q.property.2.2 v).1⟩
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)
    have hy := hb.later _ ht _ h
    rw [show mult b t r * l.val (σ v) = _ from (transport_fresh hb ht hf hl hv h r).symm]
    refine ⟨?_,by rw [hq v hv]; exact vertical hb ht hy hr⟩
    by_cases hl' : 16*a ≤ ‖q.val v‖
    · rw [transport_fresh hb ht hf hl hv h r]
      exact (far_compare hb ht hf hq hl hr hra hc hl').trans (by linarith)
    rcases le_or_gt ‖transport b t r (trace b (toTime v.val))‖ (48*r/(r/a)) with hu|hu
    · rw [show 48*r/(r/a) = 48*a by field_simp] at hu
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)
    have hz := barrier hb ht hd hd' hs hr hy hu
    have hn : trace b (toTime v.val) ≠ 1 :=
      fun he => (show 0 < (trace b (toTime v.val)).im from hy.1).ne (by rw [he,Complex.one_im])
    rw [dist_comm,dist_eq_norm,hq v hv]
    exact (transport_error hb ht hd hd' hs hr hn hz.le).trans
      (by rw [show 32*r/(r/a) = 32*a by field_simp]; linarith)
  refine ⟨⟨norm_nonneg _,hm⟩,resync_mono _ _,resync_onto ht (span_pos hb ht),
    fun v => by rw [← he]; exact (aux v).1,fun v => ?_,fun v w hv hw => ?_⟩
  · have hu := (aux v).2
    rw [he,Complex.im_ofReal_mul] at hu
    exact hu
  have hw' : 16*a ≤ ‖q.val w‖ := by
    rw [dist_comm,dist_eq_norm] at hw
    linarith [norm_le_insert' (q.val v) (q.val w)]
  obtain ⟨hv',hv''⟩ := far_time hq ha hc (show 16*a ≤ ‖q.val v‖ by linarith)
  obtain ⟨hw',hw''⟩ := far_time hq ha hc hw'
  rw [← he,← chart_spot hb ht hf hq hl hr hv' hv'',← chart_spot hb ht hf hq hl hr hw' hw'']
  exact chart_close hb ht hr hra hc (by linarith) hw

theorem Match.retime (h : Match a c q.val k τ) (hr : 0 < r) :
    Match a c (reclock hr q).val k (τ ∘ (pace hr q.val).symm) :=
  ⟨h.scale,h.mono.comp (pace hr q.val).symm.monotone,
    h.onto.comp (pace hr q.val).symm.surjective,fun _ => h.near _,fun _ => h.height _,
    fun _ _ => h.pair _ _⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Source.lean
/-! # A common Brownian future for all endpoint separations -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

structure Source (g : ℝ) (L : ℝ → Paths → Arc) : Prop where
  motion : IsBrownianReal Transience.coord pathLaw
  positive : 0 < g
  small : g < 2
  chords : PlanarChords pathLaw Transience.coord g L

theorem source (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) : ∃ L, Source g L := by
  obtain ⟨C,hc,_⟩ := continuous_version hB
  have hμ : IsBrownianReal Transience.coord pathLaw := pathLaw_eq hc ▸ coord_brownian hc
  obtain ⟨L,hL⟩ := planar_chords hμ hg hg'
  exact ⟨L,hμ,hg,hg',hL⟩

theorem Source.unit (u : Source g L) :
    PlanarChord pathLaw Transience.coord g 1 (L 1) :=
  u.chords 1 (right_mem_Ioc.mpr one_pos)

theorem Source.form (u : Source g L) :
    ∀ᵐ w ∂pathLaw, Follows (L 1 w) (drive Transience.coord g w) 1 := by
  filter_upwards [simple_ae u.motion u.positive u.small,u.unit.formula] with w hw hv
  exact follows hw one_pos hv

structure Start (P : Measure Ω) (C : ℝ≥0 → Ω → ℝ) (g r : ℝ) (Q : Ω → Arc) : Prop where
  driver : Driver P C
  marked : ∀ w, Marked (drive C g w) r
  form : ∀ᵐ w ∂P, Follows (Q w) (drive C g w) r

theorem start (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ C, Start P C g r (p r) := by
  obtain ⟨C,hc,he,hs⟩ := nice_version hB g (F := fun b => Marked b r) (marked_ae hB hg hg' hr.1)
  refine ⟨C,hc,hs,?_⟩
  filter_upwards [(h _ hr).formula,he] with w hw hh
  rw [same_driver hh g] at hw
  exact follows (hs w).path hr.1 hw

theorem Start.simple (h : Start P C g r Q) (w : Ω) : Simple (drive C g w) :=
  (h.marked w).path

def Start.next (h : Start P C g r Q) (t : ℝ) := nextPath h.driver g t

theorem Start.product [IsProbabilityMeasure P] (h : Start P C g r Q)
    (ht : 0 ≤ t) (hS : MeasurableSet[past C h.driver.meas t] S) {U : Set Paths}
    (hu : MeasurableSet U) : P (S ∩ h.next t ⁻¹' U) = P S * pathLaw U := by
  rw [pathLaw_eq h.driver]
  exact next_prob h.driver h.simple ht hS hu

theorem Start.preserved [IsProbabilityMeasure P] (h : Start P C g r Q) (ht : 0 ≤ t) :
    MeasurePreserving (h.next t) P pathLaw := by
  rw [pathLaw_eq h.driver]
  exact measurePreserving_snd.comp (next_product h.driver h.simple ht
    (MeasurableSet.univ (α := Ω)))

def multiplier (C : ℝ≥0 → Ω → ℝ) (g r t : ℝ) (w : Ω) := ‖mult (drive C g w) t r‖

theorem Start.matches [IsProbabilityMeasure P] (h : Start P C g r Q) (u : Source g L)
    (ht : 0 ≤ t) (hr : 0 < r) (hra : r ≤ a) :
    ∀ᵐ w ∂P, Before (drive C g w) r a t →
      ∃ τ, Match a (multiplier C g r t w) (Q w).val (L 1 (h.next t w)).val τ := by
  filter_upwards [h.form,(h.preserved ht).quasiMeasurePreserving.ae u.form,
    simple_ae (shifted h.driver t).law u.positive u.small] with w hw hl hf
  have hf' : Simple (fresh (drive C g w) t) := by rwa [fresh_drive C g w ht]
  unfold Start.next at hl
  rw [next_drive h.driver g ht] at hl
  exact fun hc => ⟨_,comparison (h.simple w) ht hf' hw hl
    (by simpa only [Complex.ofReal_one] using u.unit.start (h.next t w)) hr hra hc⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Transfer.lean
/-! # Charging an exceptional event at a rational entrance -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

theorem Start.charge (h : Start P C g r Q) (hr : 0 < r) (hra : r < a) (ha : a ≤ 1/2)
    (trial : ∀ t, 0 ≤ t → ∀ S : Set Ω, MeasurableSet[past C h.driver.meas t] S →
      P (S ∩ {w | Before (drive C g w) r a t ∧ w ∈ Y}) ≤ P S * η) :
    P (outer Q ∩ Y) ≤ P (beyond (a/2) Q) * η := by
  let A := seen C g r a
  let D := fun i => {w | Before (drive C g w) r a (tick i) ∧ w ∈ Y}
  have hd : Antitone D := fun i j hij w hw =>
    ⟨fun s hv => hw.1 s (Icc_subset_Icc_right (tick_mono hij) hv),hw.2⟩
  have he : (outer Q ∩ {w | w ∈ Y}) ≤ᵐ[P] ⋃ i, A i ∩ D i := by
    filter_upwards [h.form] with w hw
    rintro ⟨ho,hj⟩
    obtain ⟨i,hi,hi',hi''⟩ := entry_time (h.simple w) hw hr hra ha ho
    have hh : tick i = i := max_eq_right hi
    exact mem_iUnion.mpr ⟨i,show a/2 < SizeAt C g r (tick i) w by rw [hh]; exact hi',
      by rw [hh]; exact hi'',hj⟩
  refine (measure_mono_ae he).trans (countable_trials hd ?_ ?_ ?_)
  · intro i
    filter_upwards [h.form] with w hw ha'
    exact crossing_outer hw (tick_nonneg i) ha'
  · intro F i
    exact (past C h.driver.meas).le _ _ (first_past h.driver h.simple r a F i)
  · intro F i
    exact trial _ (tick_nonneg i) _ (first_past h.driver h.simple r a F i)

theorem Start.exception [IsProbabilityMeasure P] (h : Start P C g r Q) (u : Source g L)
    (hr : 0 < r) (hra : r < a) (ha : a ≤ 1/2)
    {U : Set Paths} (hu : MeasurableSet U)
    (bad : ∀ w ∈ Y, ∀ t ≥ 0, Before (drive C g w) r a t →
      ∀ k τ, Match a (multiplier C g r t w) (Q w).val (L 1 k).val τ → k ∈ U) :
    P (outer Q ∩ Y) ≤ P (beyond (a/2) Q) * pathLaw U := by
  refine h.charge hr hra ha fun t ht S hS => ?_
  rw [← h.product ht hS hu]
  apply measure_mono_ae
  filter_upwards [h.matches u ht hr hra.le] with w hw
  rintro ⟨hwS,hc,hwY⟩
  obtain ⟨τ,hτ⟩ := hw hc
  exact ⟨hwS,bad w hwY _ ht hc _ _ hτ⟩

theorem budget {K : ℝ≥0∞} (hk : K ≠ ∞) (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ K * δ ≤ η := by
  have ht := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hk)
  rw [ENNReal.ofReal_zero,mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨_,ENNReal.ofReal_pos.mpr (layer_pos n),hn.le⟩

theorem conditional_bound (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1)
    {K c : ℝ≥0∞} (hK : (P (outer (p r)))⁻¹ * P (beyond (a/2) (p r)) ≤ K)
    (he : P (outer (p r) ∩ Y) ≤ P (beyond (a/2) (p r)) * c) (hk : K*c ≤ η) :
    ProbabilityTheory.cond P (outer (p r)) Y ≤ η := by
  rw [ProbabilityTheory.cond_apply (h _ hr).outer_meas]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans hk

end Thesis.Bridge

end
end

-- Source: Stage11/Closed.lean
/-! # Closed constraints on a fresh path and its monotone correspondence -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}
variable {f k : Plane} {τ : Time → Time}

structure Clean (k : Plane) : Prop where
  start : k 0 = 1
  finish : k 1 = 0
  interior : ∀ v : Time, 0 < v → v < 1 → 0 < (k v).im
  simple : Function.Injective k

structure Link (a c : ℝ) (f k : Plane) (τ : Time → Time) : Prop where
  mono : Monotone τ
  near : ∀ v, dist (f v) ((c:ℂ)*k (τ v)) ≤ 64*a
  height : ∀ v, c * (k (τ v)).im ≤ (f v).im
  pair : ∀ v w, 18*a < ‖f v‖ → dist (f w) (f v) < a →
    dist ((c:ℂ)*k (τ w)) ((c:ℂ)*k (τ v)) ≤ 65 * dist (f w) (f v)

def Covered (a : ℝ) (K : Set Plane) := {f : Plane | ∃ k ∈ K, ∃ c ∈ Icc (0:ℝ) (32*a),
  ∃ τ, Link a c f k τ}

theorem Match.covered {K : Set Plane} (h : Match a c f k τ) (hk : k ∈ K) : f ∈ Covered a K :=
  ⟨k,hk,c,h.scale,τ,h.mono,h.near,h.height,fun v w hv => h.pair v w hv.le⟩

theorem closed_all {X ι : Type*} [TopologicalSpace X] {P : X → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  simp only [ofPred_forall]
  exact isClosed_iInter h

theorem closed_and {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (h : IsClosed {x | P x}) (h' : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} :=
  h.inter h'

theorem closed_imp {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (h : IsOpen {x | P x}) (h' : IsClosed {x | Q x}) : IsClosed {x | P x → Q x} := by
  simp only [imp_iff_not_or]
  exact h.isClosed_compl.union h'

theorem covered_closed (a : ℝ) {K : Set Plane} (hK : IsCompact K) : IsClosed (Covered a K) := by
  let := isCompact_iff_compactSpace.mp hK
  let X := Plane × (↥K × ↥(Icc (0:ℝ) (32*a)) × (Time → Time))
  let F := fun (x : X) (t : Time) => x.1 t
  let G := fun (x : X) (t : Time) => x.2.1.val (x.2.2.2 t)
  let A := fun x : X => x.2.2.1.val
  let H := fun (x : X) (t : Time) => (A x:ℂ)*G x t
  have hf (t) : Continuous (fun x => F x t) := continuous_fst.eval continuous_const
  have hg (t) : Continuous (fun x => G x t) :=
    continuous_snd.fst.subtypeVal.eval ((continuous_apply t).comp continuous_snd.snd.snd)
  have ha : Continuous A := continuous_snd.snd.fst.subtypeVal
  have hh (t) : Continuous (fun x => H x t) := ha.ofReal.mul (hg t)
  let S := {x : X | Monotone x.2.2.2 ∧ (∀ v, dist (F x v) (H x v) ≤ 64*a) ∧
    (∀ v, A x * (G x v).im ≤ (F x v).im) ∧ ∀ v w, 18*a < ‖F x v‖ →
      dist (F x w) (F x v) < a → dist (H x w) (H x v) ≤ 65 * dist (F x w) (F x v)}
  have he : Covered a K = Prod.fst '' S := by
    ext f
    constructor
    · rintro ⟨k,hk,c,hc,τ,hl⟩
      exact ⟨(f,⟨k,hk⟩,⟨c,hc⟩,τ),⟨hl.mono,hl.near,hl.height,hl.pair⟩,rfl⟩
    rintro ⟨⟨f,⟨k,hk⟩,⟨c,hc⟩,τ⟩,⟨hm,hn,hh,hp⟩,rfl⟩
    exact ⟨k,hk,c,hc,τ,hm,hn,hh,hp⟩
  rw [he]
  refine isClosedMap_fst_of_compactSpace _ (closed_and ?_ (closed_and ?_ (closed_and ?_ ?_)))
  · simp only [Monotone,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).comp continuous_snd.snd.snd)
        ((continuous_apply j).comp continuous_snd.snd.snd)
  · exact closed_all fun v => isClosed_le ((hf v).dist (hh v)) continuous_const
  · exact closed_all fun v => isClosed_le (ha.mul (Complex.continuous_im.comp (hg v)))
      (Complex.continuous_im.comp (hf v))
  exact closed_all fun v => closed_all fun w => closed_imp
    (isOpen_lt continuous_const (hf v).norm) (closed_imp
      (isOpen_lt ((hf w).dist (hf v)) continuous_const)
      (isClosed_le ((hh w).dist (hh v)) (continuous_const.mul ((hf w).dist (hf v)))))

end Thesis.Bridge

end
end

-- Source: Stage11/Clean.lean
/-! # Compact approximation inside the simple interior unit chords -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

theorem clean_measurable : MeasurableSet {k | Clean k} := by
  let A := fun n => {x : Plane × Time | layer n ≤ x.2.val ∧ x.2.val ≤ 1-layer n ∧ (x.1 x.2).im ≤ 0}
  let D := fun n => {x : Plane × Time × Time | layer n ≤ dist x.2.1 x.2.2 ∧ x.1 x.2.1 = x.1 x.2.2}
  have ha (n) : IsClosed (Prod.fst '' A n) := by
    refine isClosedMap_fst_of_compactSpace _ (closed_and
      (isClosed_le continuous_const continuous_snd.subtypeVal) (closed_and
      (isClosed_le continuous_snd.subtypeVal continuous_const) ?_))
    exact isClosed_le (Complex.continuous_im.comp (continuous_fst.eval continuous_snd)) continuous_const
  have hd (n) : IsClosed (Prod.fst '' D n) := by
    exact isClosedMap_fst_of_compactSpace _ (closed_and
      (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd))
      (isClosed_eq (continuous_fst.eval continuous_snd.fst) (continuous_fst.eval continuous_snd.snd)))
  have he : {k | Clean k} = {k : Plane | k 0 = 1 ∧ k 1 = 0} ∩
      (⋃ n, Prod.fst '' A n ∪ Prod.fst '' D n)ᶜ := by
    ext k
    constructor
    · intro h
      refine ⟨⟨h.start,h.finish⟩,fun hh => ?_⟩
      obtain ⟨n,hx⟩ := mem_iUnion.mp hh
      rcases hx with ⟨⟨k,v⟩,⟨hv,hw,hc⟩,rfl⟩|⟨⟨k,v,w⟩,⟨hv,hw⟩,rfl⟩
      · exact hc.not_gt (h.interior v ((layer_pos n).trans_le hv)
          (show v.val < 1 from hw.trans_lt (sub_lt_self _ (layer_pos n))))
      · have hh : layer n ≤ dist v w := hv
        rw [show v = w from h.simple hw,dist_self] at hh
        exact (layer_pos n).not_ge hh
    rintro ⟨⟨h₀,h₁⟩,h⟩
    refine ⟨h₀,h₁,fun v hv hw => ?_,fun v w he => ?_⟩
    · obtain ⟨n,hn⟩ := exists_ix _ (lt_min (show 0 < v.val from hv)
        (sub_pos.mpr (show v.val < 1 from hw)))
      exact lt_of_not_ge fun hh => h (mem_iUnion.mpr ⟨n,Or.inl
        ⟨(k,v),⟨(lt_min_iff.mp hn).1.le,le_sub_comm.mp (lt_min_iff.mp hn).2.le,hh⟩,rfl⟩⟩)
    by_contra hh
    obtain ⟨n,hn⟩ := exists_ix _ (dist_pos.mpr hh)
    exact h (mem_iUnion.mpr ⟨n,Or.inr ⟨(k,v,w),⟨hn.le,he⟩,rfl⟩⟩)
  rw [he]
  exact (closed_and (isClosed_eq (continuous_id.eval continuous_const) continuous_const)
    (isClosed_eq (continuous_id.eval continuous_const) continuous_const)).measurableSet.inter
    (MeasurableSet.iUnion fun n => ((ha n).union (hd n)).measurableSet).compl

theorem Source.clean (u : Source g L) : ∀ᵐ w ∂pathLaw, Clean (L 1 w).val := by
  filter_upwards [u.form,simple_ae u.motion u.positive u.small] with w hw hs
  refine ⟨by simpa only [Complex.ofReal_one] using u.unit.start w,(L 1 w).property.2.1,
    fun v hv hv' => ?_,u.unit.simple w⟩
  have ht : 0 < toTime v.val := div_pos (lt_of_lt_of_le (show 0 < v.val from hv)
    (le_max_right _ _)) (sub_pos.mpr hv')
  have hp : 0 < (trace (drive Transience.coord g w) (toTime v.val)).im := hs.interior _ ht
  rw [hw v hv',spot,Complex.ofReal_one,one_div,Complex.inv_im,Complex.sub_im,Complex.one_im,
    zero_sub,neg_neg]
  exact div_pos hp (Complex.normSq_pos.mpr (sub_ne_zero.mpr (by
    intro he; rw [← he,Complex.one_im] at hp; exact hp.false)))

theorem Source.compacts (u : Source g L) (hη : 0 < η) :
    ∃ K : Set Plane, IsCompact K ∧ (∀ k ∈ K, Clean k) ∧
      pathLaw {w | (L 1 w).val ∉ K} ≤ η := by
  have := (u.motion.hasLaw_eval 0).isProbabilityMeasure
  let f := fun w => (L 1 w).val
  have hm : Measurable f := measurable_subtypeVal.comp u.unit.measurable
  have hc : ∀ᵐ k ∂pathLaw.map f, Clean k := (ae_map_iff hm.aemeasurable clean_measurable).mpr u.clean
  obtain ⟨K,hK,hc',hv⟩ := clean_measurable.exists_isCompact_sdiff_lt
    (measure_ne_top (pathLaw.map f) _) hη.ne'
  refine ⟨K,hc',fun _ hx => hK hx,?_⟩
  change pathLaw (f ⁻¹' Kᶜ) ≤ η
  rw [← Measure.map_apply hm hc'.isClosed.measurableSet.compl]
  refine (measure_mono_ae ?_).trans hv.le
  exact hc.mono fun k hk hv => ⟨hk,hv⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Support.lean
/-! # Transferring the geometric comparisons to every planar cluster law -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν : ProbabilityMeasure Plane}

theorem law_apply (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1)
    {U : Set Plane} (hu : MeasurableSet U) :
    planarLaw P p r U = ProbabilityTheory.cond P (outer (p r)) {w | (retimed p r w).val ∈ U} := by
  rw [planarLaw,Measure.map_apply measurable_subtypeVal hu,sampleLaw,
    Measure.map_apply (retimed_measurable h hr) (hu.preimage measurable_subtypeVal)]
  rfl

theorem cluster_ae (hc : Cluster P p ν) {F : Plane → Prop}
    (hF : ∀ η : ℝ≥0∞, 0 < η → ∃ U : Set Plane, IsOpen U ∧ (∀ f, ¬ F f → f ∈ U) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), planarLaw P p r U ≤ η) : ∀ᵐ f ∂(ν : Measure Plane), F f := by
  obtain ⟨v,μ,h⟩ := hc
  apply ae_iff.mpr
  by_contra hne
  obtain ⟨η,hη,hlt⟩ := exists_between (pos_of_ne_zero hne)
  obtain ⟨U,hu,hsub,hb⟩ := hF η hη
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.weak hu
  refine hlt.not_ge ((measure_mono (show {f | ¬ F f} ⊆ U from fun f => hsub f)).trans
    (hl.trans (liminf_le_of_frequently_le ?_)))
  apply Eventually.frequently
  filter_upwards [h.zero.eventually hb] with n hn
  rw [h.law]
  exact hn

def Linked (a : ℝ) (f : Plane) := ∃ k, Clean k ∧ ∃ c ∈ Icc (0:ℝ) (32*a), ∃ τ, Link a c f k τ

theorem linked (hc : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∀ᵐ f ∂(ν : Measure Plane), Linked a f := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨L,u⟩ := source hB hg hg'
  refine cluster_ae hc fun η hη => ?_
  obtain ⟨M,hM,hM'⟩ := small_ratio_bound hB hg hg' h ha
  obtain ⟨δ,hδ,hb⟩ := budget hM hη
  obtain ⟨K,hK,hk,he⟩ := u.compacts hδ
  have ho := (covered_closed a hK).isOpen_compl
  refine ⟨_,ho,?_,?_⟩
  · intro f hn
    rintro ⟨k,hs,hh⟩
    exact hn ⟨k,hk _ hs,hh⟩
  filter_upwards [hM',self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hM'' hr hra
  have hi : r ∈ Ioc (0:ℝ) 1 := ⟨hr,by linarith [show r < a from hra]⟩
  obtain ⟨C,hs⟩ := start hB hg hg' h hi
  rw [law_apply h hi ho.measurableSet]
  refine conditional_bound h hi hM'' (hs.exception u hi.1 hra ha'
    (show MeasurableSet {w | (L 1 w).val ∉ K} from
      hK.isClosed.measurableSet.compl.preimage (measurable_subtypeVal.comp u.unit.measurable)) ?_)
    ((mul_le_mul_of_nonneg_left he bot_le).trans hb)
  intro w hw t ht _ k τ hm hk
  apply hw
  simp only [retimed,dite_eq_left hi.1]
  exact (hm.retime hi.1).covered hk

end Thesis.Bridge

end
end

-- Source: Stage11/Simplicity.lean
/-! # Interior and simplicity of the limiting rooted loops -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}
variable {f k : Plane} {τ : Time → Time}

theorem Link.away (h : Link a c f k τ) (hc : c ∈ Icc (0:ℝ) (32*a)) (hk : Clean k)
    (hv : 96*a < ‖f v‖) : 0 < c ∧ 0 < τ v ∧ τ v < 1 := by
  have hh := norm_le_insert' (f v) ((c:ℂ)*k (τ v))
  rw [← dist_eq_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at hh
  have he : 32*a < c*‖k (τ v)‖ := by linarith [h.near v]
  have hu : 1 < ‖k (τ v)‖ := by
    by_contra! h'
    exact he.not_ge ((mul_le_of_le_one_right hc.1 h').trans hc.2)
  refine ⟨hc.1.lt_of_ne ?_,lt_of_le_of_ne (τ v).property.1 ?_,lt_of_le_of_ne (τ v).property.2 ?_⟩
  · intro hh
    rw [← hh,zero_mul] at he
    exact he.not_ge (hc.1.trans hc.2)
  · intro h₀
    have hh : τ v = 0 := h₀.symm
    simp [hh,hk.start] at hu
  · intro h₁
    have hh : τ v = 1 := h₁
    simp [hh,hk.finish] at hu
    exact hu.not_ge zero_le_one

theorem Linked.inside (h : Linked a f) {u : Time} (hv : v ≤ w) (hw : w ≤ u)
    (hi : 96*a < ‖f v‖) (hj : 96*a < ‖f u‖) : 0 < (f w).im := by
  obtain ⟨k,hk,c,hc,τ,hl⟩ := h
  obtain ⟨hp,ht,_⟩ := hl.away hc hk hi
  have ht' := (hl.away hc hk hj).2.2
  exact (mul_pos hp (hk.interior _ (ht.trans_le (hl.mono hv))
    ((hl.mono hw).trans_lt ht'))).trans_le (hl.height w)

theorem Linked.return (h : Linked a f) (ha : 0 < a) (hv : 96*a < ‖f v‖)
    (he : f w = f v) {u : Time} (hu : u ∈ Icc v w) : dist (f u) (f v) ≤ 128*a := by
  obtain ⟨k,hk,c,hc,τ,hl⟩ := h
  have hp := (hl.away hc hk hv).1
  have hd := hl.pair v w (by linarith) (by rw [he,dist_self]; exact ha)
  rw [he,dist_self,mul_zero,dist_le_zero] at hd
  have ht := hk.simple (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') hd)
  have hu' := (hl.mono hu.2).trans ht.le
  have hh := hl.near u
  rw [hu'.antisymm (hl.mono hu.1)] at hh
  linarith [hl.near v,dist_triangle_right (f u) (f v) ((c:ℂ)*k (τ v))]

def AllScales (f : Plane) := ∀ a > (0:ℝ), ∃ d ∈ Ioo (0:ℝ) a, Linked d f

theorem AllScales.interior (hl : AllScales f) (hf : TimedLoop f)
    (hv : 0 < v) (hw : v < 1) : 0 < (f v).im := by
  obtain ⟨i,hi,hi'⟩ := hf.no_pause hv
  rw [hf.start] at hi'
  have hh : ∃ j, v ≤ j ∧ f j ≠ 0 := by
    by_cases he : f v = 0
    · obtain ⟨j,hj,hj'⟩ := hf.no_pause hw
      rw [he] at hj'
      exact ⟨j,hj.1,hj'⟩
    exact ⟨v,le_rfl,he⟩
  obtain ⟨j,hj,hj'⟩ := hh
  obtain ⟨d,hd,h⟩ := hl _ (div_pos (lt_min (norm_pos_iff.mpr hi') (norm_pos_iff.mpr hj'))
    (by norm_num : (0:ℝ) < 96))
  obtain ⟨hi'',hj''⟩ := lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0:ℝ) < 96)).mp hd.2)
  exact h.inside hi.2 hj (by linarith) (by linarith)

theorem AllScales.simple (hl : AllScales f) (hf : TimedLoop f) : InjOn f (Iio (1:Time)) := by
  have aux (v w : Time) (hw : w < 1) (hvw : v < w) (he : f v = f w) : False := by
    have hi := hl.interior hf ((show (0:Time) ≤ v from v.property.1).trans_lt hvw) hw
    rw [← he] at hi
    have hn : 0 < ‖f v‖ := norm_pos_iff.mpr fun he => by simp [he] at hi
    obtain ⟨u,hu,hne⟩ := hf.no_pause hvw
    obtain ⟨a,ha,h⟩ := hl _ (div_pos (lt_min hn (dist_pos.mpr hne)) (by norm_num : (0:ℝ) < 128))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0:ℝ) < 128)).mp ha.2)
    linarith [h.return ha.1 (v := v) (by linarith [ha.1]) he.symm hu]
  intro v hv w hw he
  exact le_antisymm (le_of_not_gt fun h => aux w v hv h he.symm)
    (le_of_not_gt fun h => aux v w hw h he)

end Thesis.Bridge

end
end

-- Source: Stage11/Interior.lean
/-! # Every planar cluster is carried by simple loops in the open half-plane -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν : ProbabilityMeasure Plane}

theorem every_scale (hc : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∀ᵐ f ∂(ν : Measure Plane), AllScales f := by
  have hu (n) := linked hc hB hg hg' h (lt_min (layer_pos n)
    (by norm_num : (0:ℝ) < 1/2)) (min_le_right _ _)
  filter_upwards [ae_all_iff.mpr hu] with f hf a ha
  obtain ⟨n,hn⟩ := exists_ix _ ha
  exact ⟨_,⟨lt_min (layer_pos n) (by norm_num),(min_le_left _ _).trans_lt hn⟩,hf n⟩

theorem simple_limit (hc : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∀ᵐ f ∂(ν : Measure Plane), InjOn (f : Plane) (Iio (1:Time)) ∧
      ∀ t : Time, 0 < t → t < 1 → 0 < (f t).im := by
  filter_upwards [every_scale hc hB hg hg' h,hc.timed h] with f hf ht
  exact ⟨hf.simple ht,fun _ => hf.interior ht⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Target.lean
/-! # A compact family of moving targets missed by the unit chord -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

abbrev Target := ℝ × ℂ

def window : Set Target := Icc (0:ℝ) 1 ×ˢ closedBall Complex.I (1/2)
def contact : Set (Target × Plane) := {x | ∃ v, (x.1.1:ℂ)*x.2 v = x.1.2}

theorem contact_closed : IsClosed contact := by
  let U := {x : (Target × Plane) × Time | (x.1.1.1:ℂ)*x.1.2 x.2 = x.1.1.2}
  have h : IsClosed U := isClosed_eq (continuous_fst.fst.fst.ofReal.mul
    (continuous_fst.snd.eval continuous_snd)) continuous_fst.fst.snd
  have he : contact = Prod.fst '' U := by ext x; simp [U,contact]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

theorem Source.point (u : Source g L) {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ w ∂pathLaw, ∀ v, (L 1 w).val v ≠ z := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hp : 0 < (1-z⁻¹).im := by
    rw [Complex.sub_im,Complex.one_im,Complex.inv_im,zero_sub,neg_div,neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr hn)
  filter_upwards [u.form,simple_ae u.motion u.positive u.small,
    non_swallowing u.motion u.positive u.small hp] with w hw hs hv v he
  rcases v.property.2.eq_or_lt with h|h
  · rw [show v = 1 from Subtype.ext h,(L 1 w).property.2.1] at he
    exact hn he.symm
  rw [hw _ h,spot,Complex.ofReal_one,one_div] at he
  obtain ⟨T,n,hT,ht,hh,_⟩ := hv.represent (toTime v.val)
  have hmem : 1-z⁻¹ ∈ Domain (drive Transience.coord g w) (toTime v.val) :=
    ⟨n,fun s hu => hh s ⟨hu.1,hu.2.trans ht.le⟩⟩
  rw [← he,inv_inv,sub_sub_cancel] at hmem
  exact hs.extends_tip.exits hs.cont (toTime_pos h) hmem

theorem Source.miss (u : Source g L) {x : Target} (hx : x ∈ window) :
    ∀ᵐ w ∂pathLaw, (x,(L 1 w).val) ∉ contact := by
  obtain ⟨hc,hy⟩ := hx
  have hp : 0 < x.2.im := by
    have hl := Complex.im_le_norm (Complex.I-x.2)
    rw [Complex.sub_im,Complex.I_im] at hl
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
    linarith
  rcases hc.1.eq_or_lt with h|h
  · refine Eventually.of_forall fun w => ?_
    rintro ⟨t,ht⟩
    change (x.1:ℂ)*(L 1 w).val t = x.2 at ht
    rw [← h,Complex.ofReal_zero,zero_mul] at ht
    simp [← ht] at hp
  have hz : 0 < (x.2/(x.1:ℂ)).im := by rw [Complex.div_ofReal_im]; exact div_pos hp h
  filter_upwards [u.point hz] with w hw
  rintro ⟨t,ht⟩
  exact hw t ((eq_div_iff (Complex.ofReal_ne_zero.mpr h.ne')).mpr ((mul_comm _ _).trans ht))

end Thesis.Bridge

end
end

-- Source: Stage11/Thick.lean
/-! # Uniform small-ball estimates for the transformed mark -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

def nearTarget (L : ℝ → Paths → Arc) (x : Target) (d : ℝ) :=
  {w | (x,(L 1 w).val) ∈ thickening d contact}

theorem Source.local_bound (u : Source g L) (hη : 0 < η) {x : Target} (hx : x ∈ window) :
    ∃ d > 0, pathLaw (nearTarget L x d) ≤ η := by
  have := (u.motion.hasLaw_eval 0).isProbabilityMeasure
  let U := fun n => nearTarget L x (layer n)
  have hm (n) : MeasurableSet (U n) := isOpen_thickening.measurableSet.preimage
    (measurable_const.prodMk (measurable_subtypeVal.comp u.unit.measurable))
  have ha : Antitone U := by
    intro i j hij w hw
    exact thickening_mono (show layer j ≤ layer i from one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) contact hw
  have hz : pathLaw (⋂ n, U n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (u.miss hx))
    intro w hw ha'
    apply ha'
    apply contact_closed.closure_subset
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := exists_ix _ hε
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp (show (x,(L 1 w).val) ∈ thickening (layer n) contact
      from mem_iInter.mp hw n)
    exact ⟨y,hy,hd.trans hn⟩
  have hl := tendsto_measure_iInter_atTop (μ := pathLaw) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [hz] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hη)).exists
  exact ⟨layer n,layer_pos n,hn.le⟩

theorem Source.uniform_target (u : Source g L) (hη : 0 < η) :
    ∃ d > 0, ∀ x ∈ window, pathLaw (nearTarget L x d) ≤ η := by
  have hk : IsCompact window := isCompact_Icc.prod (isCompact_closedBall _ _)
  refine hk.induction_on (p := fun S => ∃ d > 0, ∀ x ∈ S, pathLaw (nearTarget L x d) ≤ η)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T h ⟨d,hd,hh⟩
    exact ⟨d,hd,fun x hx => hh x (h hx)⟩
  · rintro S T ⟨a,ha,hs⟩ ⟨b,hb,ht⟩
    refine ⟨min a b,lt_min ha hb,fun x hx => ?_⟩
    rcases hx with h|h
    · refine (measure_mono ?_).trans (hs x h)
      exact fun _ hw => thickening_mono (min_le_left a b) contact hw
    refine (measure_mono ?_).trans (ht x h)
    exact fun _ hw => thickening_mono (min_le_right a b) contact hw
  intro x hx
  obtain ⟨d,hd,hh⟩ := u.local_bound hη hx
  refine ⟨ball x (d/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hd)),
    d/2,half_pos hd,fun y hy => (measure_mono ?_).trans hh⟩
  intro w hw
  obtain ⟨z,hz,hw'⟩ := mem_thickening_iff.mp hw
  refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
  have hv : dist (x,(L 1 w).val) (y,(L 1 w).val) < d/2 := by
    rw [Prod.dist_eq,dist_self,dist_comm]
    exact max_lt (mem_ball.mp hy) (half_pos hd)
  exact (dist_triangle _ (y,(L 1 w).val) _).trans_lt
    ((add_lt_add hv hw').trans_eq (add_halves d))

end Thesis.Bridge

end
end

-- Source: Stage11/Fiber.lean
/-! # Integrating a uniform estimate against a random past target -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable [IsProbabilityMeasure P]

theorem Start.joint (h : Start P C g r Q) (ht : 0 ≤ t)
    {X : Type*} [MeasurableSpace X] {V : Ω → X}
    (hv : Measurable[past C h.driver.meas t] V) :
    MeasurePreserving (fun w => (V w,h.next t w)) P ((P.map V).prod pathLaw) := by
  have hm := hv.mono ((past C h.driver.meas).le t) le_rfl
  have hn := h.preserved ht
  have hi : IndepFun V (h.next t) P := by
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s z hs hz => ?_
    rw [h.product ht (hv hs) hz,hn.measure_preimage hz.nullMeasurableSet]
  exact ⟨hm.prodMk hn.measurable,(hi.map_prod_eq_prod_map_map hm.aemeasurable
    hn.measurable.aemeasurable).trans (by rw [hn.map_eq])⟩

theorem Start.target_bound (h : Start P C g r Q) (u : Source g L) (ht : 0 ≤ t)
    (hS : MeasurableSet[past C h.driver.meas t] S)
    {Z : Ω → Target} (hz : Measurable[past C h.driver.meas t] Z)
    (hd : ∀ x ∈ window, pathLaw (nearTarget L x d) ≤ η) :
    P {w | w ∈ S ∧ Z w ∈ window ∧ h.next t w ∈ nearTarget L (Z w) d} ≤ P S * η := by
  have := (u.motion.hasLaw_eval 0).isProbabilityMeasure
  let V := fun w => (S.indicator (fun _ => (1:ℝ)) w,Z w)
  have hv : Measurable[past C h.driver.meas t] V :=
    (measurable_const.indicator hS).prodMk hz
  let A := {x : ℝ × Target | x.1 = 1}
  let E := {x : (ℝ × Target) × Paths | x.1 ∈ A ∧ x.1.2 ∈ window ∧
    x.2 ∈ nearTarget L x.1.2 d}
  have ha : MeasurableSet A := measurableSet_eq_fun measurable_fst measurable_const
  have hw : MeasurableSet window := measurableSet_Icc.prod measurableSet_closedBall
  have he : MeasurableSet E := (ha.preimage measurable_fst).inter
    ((hw.preimage measurable_fst.snd).inter (isOpen_thickening.measurableSet.preimage
      (measurable_fst.snd.prodMk ((measurable_subtypeVal.comp u.unit.measurable).comp measurable_snd))))
  have eq (w) : V w ∈ A ↔ w ∈ S := by
    by_cases h : w ∈ S <;> simp [A,V,h]
  have ee : {w | w ∈ S ∧ Z w ∈ window ∧ h.next t w ∈ nearTarget L (Z w) d} =
      (fun w => (V w,h.next t w)) ⁻¹' E := Set.ext fun w =>
    and_congr (eq w).symm Iff.rfl
  rw [ee,(h.joint ht hv).measure_preimage he.nullMeasurableSet,Measure.prod_apply he]
  have le (x : ℝ × Target) : pathLaw (Prod.mk x ⁻¹' E) ≤ A.indicator (fun _ => η) x := by
    by_cases hx : x ∈ A ∧ x.2 ∈ window
    · rw [indicator_of_mem hx.1]
      refine (measure_mono ?_).trans (hd _ hx.2)
      exact fun _ h => h.2.2
    rw [show Prod.mk x ⁻¹' E = ∅ from eq_empty_of_forall_notMem fun _ h => hx ⟨h.1,h.2.1⟩,
      measure_empty]
    exact bot_le
  refine (lintegral_mono le).trans_eq ?_
  rw [lintegral_indicator_const ha,Measure.map_apply (hv.mono ((past C h.driver.meas).le t) le_rfl)
    ha,show V ⁻¹' A = S from Set.ext eq,mul_comm]

end Thesis.Bridge

end
end

-- Source: Stage11/Adapted.lean
/-! # Observing the boundary derivative, the restart scale and the marked point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

theorem Start.observe (h : Start P C g r Q) (ht : 0 ≤ t) {z : ℂ}
    (hd : ∀ w, z ∈ Domain (drive C g w) t) :
    Measurable[past C h.driver.meas t] (fun w => G (drive C g w) t z) := by
  have hm (n) := h.driver.adapted g n z t
  have hs := h.simple
  let _ := past C h.driver.meas t
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro w
  obtain ⟨n,hn⟩ := hd w
  rw [hn.eq_sol (hs w).cont (right_mem_Icc.mpr ht)]
  exact tendsto_nhds_of_eventually_eq (hn.stable (hs w).cont (right_mem_Icc.mpr ht))

theorem Start.derivative (h : Start P C g r Q) (ht : 0 ≤ t) :
    Measurable[past C h.driver.meas t] (fun w => deriv (G (drive C g w) t) 1) := by
  have h₀ := h.observe ht (fun w => one_domain (h.simple w) ht)
  have hm (n) := h.observe ht (z := stepPoint 1 n) (fun w => by
    simpa [stepPoint] using (h.simple w).real (1+layer n) (by have := layer_pos n; positivity) t ht)
  have hs := h.simple
  let _ := past C h.driver.meas t
  apply measurable_of_tendsto_metrizable
    (fun n => ((hm n).sub h₀).div (measurable_const (a := stepPoint 1 n - 1)))
  apply tendsto_pi_nhds.mpr
  intro w
  have hd := differentiableAt_of_deriv_ne_zero
    (regular (hs w).cont ht (one_domain (hs w) ht))
  simpa only [Function.comp_def,slope_def_field,Pi.sub_apply,Pi.div_apply] using
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp (step_limit 1)

theorem Start.multiplier_meas (h : Start P C g r Q) (ht : 0 ≤ t) :
    Measurable[past C h.driver.meas t] (multiplier C g r t) :=
  by
    have hd := h.derivative ht
    have hm := stretch_past h.driver h.simple ht
    let _ := past C h.driver.meas t
    exact ((measurable_const.mul hd).div (Complex.continuous_ofReal.measurable.comp hm)).norm

def aim (C : ℝ≥0 → Ω → ℝ) (g r t : ℝ) (w : Ω) : Target :=
  (multiplier C g r t w,chart (drive C g w) t r Complex.I)

theorem Start.aim_meas (h : Start P C g r Q) (ht : 0 ≤ t) :
    Measurable[past C h.driver.meas t] (aim C g r t) := by
  have hm := h.driver.observed (g := g) (fun w => (h.marked w).good) t
  have h₀ := h.observe ht (fun w => one_domain (h.simple w) ht)
  have hd := h.derivative ht
  have he : 1-(r:ℂ)/Complex.I = mark r := by
    simp [div_eq_mul_inv,mark,sub_eq_add_neg]
  have hw := h.multiplier_meas ht
  let _ := past C h.driver.meas t
  unfold aim chart transport
  simp only [he]
  exact hw.prodMk
    ((measurable_const.mul hd).div (h₀.sub hm.1))

end Thesis.Bridge

end
end

-- Source: Stage11/Visit.lean
/-! # A visit near the marked point forces a fresh visit to the moving target -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

def visit (ε : ℝ) := {f : Plane | ∃ v, dist (f v) Complex.I < ε}

theorem visit_open (ε : ℝ) : IsOpen (visit ε) := by
  unfold visit
  simp only [ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_lt
    ((continuous_id.eval continuous_const).dist continuous_const) continuous_const

theorem Start.visit_transfer (h : Start P C g r Q) (u : Source g L)
    (ht : 0 ≤ t) (hr : 0 < r) (hra : r ≤ a) (ha : 64*a ≤ 1)
    (he : ε ≤ a) (hd : 65*ε ≤ d) :
    ∀ᵐ w ∂P, Before (drive C g w) r a t → (Q w).val ∈ visit ε →
      aim C g r t w ∈ window ∧ h.next t w ∈ nearTarget L (aim C g r t w) d := by
  have := (h.driver.law.hasLaw_eval 0).isProbabilityMeasure
  filter_upwards [h.form,(h.preserved ht).quasiMeasurePreserving.ae u.form,
    simple_ae (shifted h.driver t).law u.positive u.small] with w hw hl hf
  have hf' : Simple (fresh (drive C g w) t) := by rwa [fresh_drive C g w ht]
  unfold Start.next at hl
  rw [next_drive h.driver g ht] at hl
  rintro hc ⟨v,hv⟩
  have ha' := hr.trans_le hra
  have hm := mult_le (h.simple w) ht (div_pos hr ha') ((div_le_one ha').mpr hra)
    (before_clear (h.simple w) hr ha' hc) hr
  rw [show 32*r/(r/a) = 32*a by field_simp] at hm
  have hI : 17*a ≤ ‖Complex.I‖ := by rw [Complex.norm_I]; linarith
  refine ⟨⟨⟨norm_nonneg _,hm.trans (by linarith)⟩,mem_closedBall.mpr
    ((chart_far (h.simple w) ht hr hra hc (show 16*a < ‖Complex.I‖ by linarith)).2.trans
      (by linarith))⟩,?_⟩
  have hy : 16*a ≤ ‖(Q w).val v‖ := by
    rw [dist_comm,dist_eq_norm] at hv
    linarith [norm_le_insert' Complex.I ((Q w).val v)]
  obtain ⟨hv',hv''⟩ := far_time hw ha' hc hy
  have hz := (chart_close (h.simple w) ht hr hra hc hI (hv.trans_le he)).trans_lt
    ((mul_lt_mul_of_pos_left hv (by norm_num : (0:ℝ) < 65)).trans_le hd)
  rw [chart_spot (h.simple w) ht hf' hw hl hr hv' hv'',(scale_pos (h.simple w) ht hr).2,
    dist_comm] at hz
  let k := (L 1 (h.next t w)).val
  let x := aim C g r t w
  let j := resync t (spanAt (drive C g w) t) v
  have h₀ : 0 < d := lt_of_le_of_lt dist_nonneg hz
  refine mem_thickening_iff.mpr ⟨((x.1,(x.1:ℂ)*k j),k),⟨j,rfl⟩,?_⟩
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_lt (max_lt (by simpa [x] using h₀) hz) (by simpa [k] using h₀)

theorem Start.visit_bound (h : Start P C g r Q) (u : Source g L)
    (hr : 0 < r) (hra : r < a) (ha : 64*a ≤ 1) (he : ε ≤ a) (hd : 65*ε ≤ d)
    (hu : ∀ x ∈ window, pathLaw (nearTarget L x d) ≤ η) :
    P (outer Q ∩ {w | (Q w).val ∈ visit ε}) ≤ P (beyond (a/2) Q) * η := by
  have := (h.driver.law.hasLaw_eval 0).isProbabilityMeasure
  refine h.charge hr hra (by linarith) fun t ht S hS => ?_
  refine (measure_mono_ae ?_).trans (h.target_bound u ht hS (h.aim_meas ht) hu)
  filter_upwards [h.visit_transfer u ht hr hra.le ha he hd] with w hw
  exact fun h => ⟨h.1,hw h.2.1 h.2.2⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Avoid.lean
/-! # Uniform marked-point avoidance and regularity of every cluster -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν : ProbabilityMeasure Plane}

theorem small_disks (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ProbabilityTheory.cond P (outer (p r))
      {w | ∃ v, dist ((p r w).val v) Complex.I < ε} ≤ η := by
  obtain ⟨L,u⟩ := source hB hg hg'
  let a : ℝ := 1/64
  have ha : 0 < a := by norm_num [a]
  obtain ⟨K,hK,hK'⟩ := small_ratio_bound hB hg hg' h ha
  obtain ⟨δ,hδ,hb⟩ := budget hK hη
  obtain ⟨d,hd,hu⟩ := u.uniform_target hδ
  refine ⟨min a (d/65),lt_min ha (by positivity),?_⟩
  filter_upwards [hK',self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hM hr hra
  have hi : r ∈ Ioc (0:ℝ) 1 := ⟨hr,(show r < a from hra).le.trans (by norm_num [a])⟩
  obtain ⟨C,hs⟩ := start hB hg hg' h hi
  exact conditional_bound h hi hM (hs.visit_bound u hr hra (by norm_num [a])
    (min_le_left a (d/65)) (by linarith [min_le_right a (d/65)]) hu) hb

theorem avoids (hc : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∀ᵐ f ∂(ν : Measure Plane), ∀ v, f v ≠ Complex.I := by
  refine cluster_ae hc fun η hη => ?_
  obtain ⟨ε,he,hb⟩ := small_disks hB hg hg' h hη
  refine ⟨_,visit_open ε,fun f hf => ?_,?_⟩
  · push Not at hf
    obtain ⟨v,hv⟩ := hf
    exact ⟨v,by rwa [hv,dist_self]⟩
  filter_upwards [hb,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hM hr hr'
  rw [law_apply h (show r ∈ Ioc (0:ℝ) 1 from ⟨hr,hr'⟩) (visit_open ε).measurableSet]
  refine (measure_mono ?_).trans hM
  rintro w ⟨v,hv⟩
  obtain ⟨σ,_,_,hσ⟩ := retimed_same p hr w
  exact ⟨σ.symm v,by rwa [hσ,Homeomorph.apply_symm_apply]⟩

theorem regular_limit (hc : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∀ᵐ f ∂(ν : Measure Plane), Regular f := by
  filter_upwards [avoids hc hB hg hg' h,simple_limit hc hB hg hg' h] with f hf hs
  exact ⟨hf,hs.1⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Band.lean
/-! # A rational entrance while the boundary scale lies in a prescribed interval -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}

theorem mult_cont (hb : Simple b) (ht : 0 ≤ t) (r : ℝ) :
    ContinuousOn (fun s => ‖mult b s r‖) (Icc 0 t) := by
  obtain ⟨n,hn⟩ := one_domain hb ht
  have h₁ : ContinuousOn (fun s => G b s 1) (Icc 0 t) :=
    (solved (one_domain hb ht) hb.cont).cont
  have h₂ : ContinuousOn (fun s => deriv (G b s) 1) (Icc 0 t) := by
    have hc : Continuous (LoewnerFlow.factor n b 1 1) :=
      continuous_iff_continuousAt.mpr fun s => (factor_deriv n hb.cont 1 1 s).continuousAt
    exact hc.continuousOn.congr fun s hs => (hn.derivative hb.cont hs).deriv
  have h₃ : ContinuousOn (spanAt b) (Icc 0 t) :=
    Complex.continuous_re.comp_continuousOn (h₁.sub hb.cont.ofReal.continuousOn)
  exact ((continuousOn_const.mul h₂).div (Complex.continuous_ofReal.comp_continuousOn h₃)
    (fun s hs => Complex.ofReal_ne_zero.mpr (span_pos hb hs.1).ne')).norm

theorem mult_start (hb : Simple b) (hr : 0 < r) : ‖mult b 0 r‖ = r := by
  simp [mult,spanAt,G_zero,hb.start,abs_of_pos hr]

theorem rat_left {f : ℝ → ℝ} (ht : 0 < t) (hf : ContinuousWithinAt f (Ici 0) t)
    {U : Set ℝ} (hu : U ∈ 𝓝 (f t)) :
    ∃ i : ℚ, tick i ≤ t ∧ f (tick i) ∈ U := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp (hf hu)
  obtain ⟨i,hi,hi'⟩ := exists_rat_btwn (max_lt ht (sub_lt_self t hδ))
  obtain ⟨hp,hv⟩ := max_lt_iff.mp hi
  rw [← show tick i = (i:ℝ) from max_eq_right hp.le] at hi' hv
  exact ⟨i,hi'.le,hs ⟨mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith),
    tick_nonneg i⟩⟩

theorem before_iff (hb : Simple b) (r a t : ℝ) :
    Before b r a t ↔ ∀ i : ℚ, tick i ≤ t → ‖spot b r (tick i)‖ ≤ a := by
  refine ⟨fun h i hi => h _ ⟨tick_nonneg i,hi⟩,fun h s hs => ?_⟩
  rcases hs.1.eq_or_lt with e|e
  · have ht : tick 0 = s := by simp [tick,← e]
    exact ht ▸ h 0 (ht.le.trans hs.2)
  by_contra! hx
  have hc : ContinuousOn (fun t => ‖spot b r t‖) (Ici 0) :=
    (continuousOn_const.div (continuousOn_const.sub hb.toGenerated.path)
      (fun _ hu => norm_pos_iff.mp (trace_gap hb hu))).norm
  obtain ⟨i,hi,hv⟩ := rat_left e (hc _ hs.1) (lt_mem_nhds hx)
  exact (h i (hi.trans hs.2)).not_gt hv

theorem enter_band (hb : Simple b) (ht : 0 ≤ t) (hr : 0 < r) (hrd : r < d) (he : 0 < ε)
    (hu : d < ‖mult b t r‖) : ∃ i : ℚ, tick i ≤ t ∧ ‖mult b (tick i) r‖ ∈ Ioo d (d+ε) := by
  let f := fun s => ‖mult b s r‖
  have h₀ : f 0 < d := (mult_start hb hr).trans_lt hrd
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hu (lt_add_of_pos_right d he))
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx'
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht (mult_cont hb ht r)
    (show x ∈ Icc (f 0) (f t) from ⟨(h₀.trans hx).le,hx₁.le⟩)
  have hs₀ : 0 < s := hs.1.lt_of_ne fun h => (h₀.trans hx).ne (h.symm ▸ hs')
  have hs₁ : s < t := hs.2.lt_of_ne fun h => hx₁.ne (h ▸ hs'.symm)
  have hf : ContinuousAt f s := (mult_cont hb ht r).continuousAt (Icc_mem_nhds hs₀ hs₁)
  obtain ⟨i,hi,hh⟩ := rat_left hs₀ hf.continuousWithinAt
    (show Ioo d (d+ε) ∈ 𝓝 (f s) by rw [show f s = x from hs']; exact Ioo_mem_nhds hx hx₂)
  exact ⟨i,hi.trans hs.2,hh⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Gate.lean
/-! # Adapted trials in a narrow scale band -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

def gate (C : ℝ≥0 → Ω → ℝ) (g r a d ε : ℝ) (i : ℚ) :=
  {w | Before (drive C g w) r a (tick i) ∧ multiplier C g r (tick i) w ∈ Ioo d (d+ε)}

def arrived (C : ℝ≥0 → Ω → ℝ) (g r a d ε : ℝ) := ⋃ i, gate C g r a d ε i

theorem Start.gate_past (h : Start P C g r Q) (a d ε : ℝ) (i : ℚ) :
    MeasurableSet[past C h.driver.meas (tick i)] (gate C g r a d ε i) := by
  have he : {w | Before (drive C g w) r a (tick i)} =
      ⋂ j : ℚ, ⋂ (_ : tick j ≤ tick i), {w | SizeAt C g r (tick j) w ≤ a} := by
    ext w
    simp only [mem_ofPred_eq,mem_iInter,before_iff (h.simple w),SizeAt]
  have hm (j : ℚ) := size_past h.driver h.simple (tick_nonneg j) r
  have hu := h.multiplier_meas (tick_nonneg i)
  have hm' (j) (hj : tick j ≤ tick i) := (hm j).mono ((past C h.driver.meas).mono hj) le_rfl
  change MeasurableSet[past C h.driver.meas (tick i)] ({w | Before (drive C g w) r a (tick i)} ∩
    multiplier C g r (tick i) ⁻¹' Ioo d (d+ε))
  rw [he]
  let _ := past C h.driver.meas (tick i)
  refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_).inter (hu measurableSet_Ioo)
  exact measurableSet_le (hm' j hj) measurable_const

theorem Start.first_gate (h : Start P C g r Q) (a d ε : ℝ) (F : Finset ℚ) (i : ℚ) :
    MeasurableSet[past C h.driver.meas (tick i)] (firstSeen (gate C g r a d ε) F i) := by
  have hm := h.gate_past a d ε
  have hle (j) (hj : j < i) : MeasurableSet[past C h.driver.meas (tick i)] (gate C g r a d ε j) :=
    (past C h.driver.meas).mono (tick_mono hj.le) _ (hm j)
  let _ := past C h.driver.meas (tick i)
  apply (hm i).inter
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun hj => (hle j hj).compl

theorem Start.arrived_meas (h : Start P C g r Q) (a d ε : ℝ) :
    MeasurableSet (arrived C g r a d ε) := MeasurableSet.iUnion fun i =>
  (past C h.driver.meas).le _ _ (h.gate_past a d ε i)

theorem Start.gate_bound (h : Start P C g r Q) (u : Source g L)
    (hr : 0 < r) (hra : r ≤ a) (hd : d ∈ Ioc (0:ℝ) 1)
    {U : Set Paths} (hu : MeasurableSet U)
    (hy : ∀ w ∈ Y, ∀ k, (L d k).val = (d:ℂ) • (L 1 k).val →
      ∀ c ∈ Ioo d (d+ε), ∀ τ, Match a c (Q w).val (L 1 k).val τ → k ∈ U) :
    P (arrived C g r a d ε ∩ Y) ≤ P (arrived C g r a d ε) * pathLaw U := by
  have := (h.driver.law.hasLaw_eval 0).isProbabilityMeasure
  rw [show arrived C g r a d ε ∩ Y = ⋃ i, gate C g r a d ε i ∩ Y from iUnion_inter _ _]
  refine countable_trials (D := fun _ => Y) (fun _ _ _ => subset_rfl)
    (fun i => Eventually.of_forall fun _ h => mem_iUnion.mpr ⟨i,h⟩)
    (fun F i => (past C h.driver.meas).le _ _ (h.first_gate a d ε F i)) ?_
  intro F i
  rw [← h.product (tick_nonneg i) (h.first_gate a d ε F i) hu]
  apply measure_mono_ae
  have he := scale_one u.motion u.positive u.small u.chords hd
  filter_upwards [h.matches u (tick_nonneg i) hr hra,
    (h.preserved (tick_nonneg i)).quasiMeasurePreserving.ae he] with w hw hw'
  rintro ⟨hg,hy'⟩
  obtain ⟨τ,hτ⟩ := hw hg.1.1
  exact ⟨hg,hy w hy' _ hw' _ hg.1.2 τ hτ⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Compare.lean
/-! # Approximating the chord by a fixed deterministic multiple of the fresh chord -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {g r d a t s x y c ε δ : ℝ} {z u : ℂ} {v w : Time} {q l : Arc}
variable {f k : Plane} {τ : Time → Time}
variable {R : ℝ}

def lo (a : ℝ) := 1/2-65*a
def hi (a : ℝ) := 1/2+64*a
def width (d a R : ℝ) := d*a/(R+1)

theorem Match.distance (h : Match a c f k τ) :
    dist (quotientPath f) (quotientPath ((c:ℂ) • k)) ≤ 64*a :=
  align_bound h.mono h.onto (dist_nonneg.trans (h.near 0)) h.near

theorem norm_scaled (k : Plane) (hc : 0 ≤ c) : ‖(c:ℂ) • k‖ = c*‖k‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]

theorem Match.up (h : Match a c f k τ) : ‖f‖ ≤ c*‖k‖ + 64*a := by
  have hs := h.distance
  rw [curve_distance] at hs
  have hl := (frechet_norm _ _).trans hs
  rw [norm_scaled k h.scale.1] at hl
  linarith

theorem Match.down (h : Match a c f k τ) : c*‖k‖ ≤ ‖f‖ + 64*a := by
  have hs := h.distance
  rw [dist_comm,curve_distance] at hs
  have hl := (frechet_norm _ _).trans hs
  rw [norm_scaled k h.scale.1] at hl
  linarith

theorem Match.outer (h : Match a c f k τ) (hd : 0 < d) (hc : d ≤ c)
    (hu : hi a < ‖(d:ℂ) • k‖) : 1/2 < ‖f‖ := by
  rw [norm_scaled k hd.le,hi] at hu
  linarith [h.down,mul_le_mul_of_nonneg_right hc (norm_nonneg k)]

theorem Match.approx (h : Match a c f k τ) (ha : 0 < a) (ha' : 64*a ≤ 1)
    (hR : 0 < R) (hc : c ∈ Ioo d (d+width d a R)) (hf : ‖f‖ < R) :
    dist (quotientPath f) (quotientPath ((d:ℂ) • k)) ≤ 65*a := by
  have hn : d*‖k‖ ≤ R+1 := (mul_le_mul_of_nonneg_right hc.1.le (norm_nonneg k)).trans
    (h.down.trans (add_le_add hf.le ha'))
  have hl : (c-d)*‖k‖ ≤ a := by
    refine (mul_le_mul_of_nonneg_right (show c-d ≤ width d a R by linarith [hc.2])
      (norm_nonneg k)).trans ?_
    rw [width,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < R+1)]
    linarith only [mul_le_mul_of_nonneg_left hn ha.le]
  have he : dist ((c:ℂ) • k) ((d:ℂ) • k) ≤ a := by
    rw [dist_eq_norm,show (c:ℂ) • k - (d:ℂ) • k = ((c-d:ℝ):ℂ) • k by
      apply ContinuousMap.ext; intro z; simp only [sub_apply,smul_apply,Complex.ofReal_sub,smul_eq_mul]; ring,
      norm_scaled k (sub_nonneg.mpr hc.1.le)]
    exact hl
  have hl' : dist (quotientPath ((c:ℂ) • k)) (quotientPath ((d:ℂ) • k)) ≤ a := by
    rw [curve_distance]
    exact (frechet_uniform _ _).trans he
  exact (dist_triangle _ _ _).trans ((add_le_add h.distance hl').trans_eq (by ring))

theorem Match.lower (h : Match a c f k τ) (ha : 0 < a) (ha' : 64*a ≤ 1)
    (hR : 0 < R) (hc : c ∈ Ioo d (d+width d a R)) (hf : ‖f‖ < R) (hp : 1/2 < ‖f‖) :
    lo a < ‖(d:ℂ) • k‖ := by
  have hs := h.approx ha ha' hR hc hf
  rw [curve_distance] at hs
  unfold lo
  linarith [(frechet_norm _ _).trans hs]

end Thesis.Bridge

end
end

-- Source: Stage11/Missing.lean
/-! # The conditional cost of failing to reach the comparison band -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {R : ℝ} {U V : Set Curve}

def huge (L : ℝ → Paths → Arc) (d : ℝ) := {k | 1/4 < d*size (L 1 k)}

theorem Source.huge_meas (u : Source g L) (d : ℝ) : MeasurableSet (huge L d) :=
  measurableSet_lt measurable_const (measurable_const.mul
    (size_cont.measurable.comp u.unit.measurable))

theorem Source.huge_small (u : Source g L) (hη : 0 < η) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), pathLaw (huge L d) ≤ η := by
  have := (u.motion.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨n,hn⟩ := ((large_zero (pathLaw.map (L 1))).eventually (gt_mem_nhds hη)).exists
  change pathLaw.map (L 1) (Boundary.large n) < η at hn
  rw [Measure.map_apply u.unit.measurable (show MeasurableSet (Boundary.large n)
    from measurableSet_lt measurable_const size_cont.measurable)] at hn
  have ht : Tendsto (fun d : ℝ => d*n) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (n:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    self_mem_nhdsWithin] with d hd hd'
  refine (measure_mono ?_).trans hn.le
  intro k hk
  exact (lt_of_mul_lt_mul_left ((show d*(n:ℝ) < 1/4 from hd).trans hk)
    (show 0 ≤ d from (show 0 < d from hd').le) : (n:ℝ) < size (L 1 k))

theorem Start.bypass (h : Start P C g r Q) (u : Source g L)
    (hr : 0 < r) (hrd : r < d) (hd : d < a) (ha : 256*a ≤ 1) (he : 0 < ε) :
    P (outer Q ∩ (arrived C g r a d ε)ᶜ) ≤ P (beyond (a/2) Q) * pathLaw (huge L d) := by
  have := (h.driver.law.hasLaw_eval 0).isProbabilityMeasure
  rw [← inter_self (outer Q),inter_assoc]
  refine h.exception u hr (hrd.trans hd) (by linarith) (u.huge_meas d) ?_
  rintro w ⟨ho,hn⟩ t ht hb k τ hm
  have hl : multiplier C g r t w ≤ d := by
    by_contra! hgt
    obtain ⟨i,hi,hi'⟩ := enter_band (h.simple w) ht hr hrd he hgt
    exact hn (mem_iUnion.mpr ⟨i,⟨fun s hs => hb s (Icc_subset_Icc_right hi hs),hi'⟩⟩)
  have hh : 1/2 < ‖(Q w).val‖ := size_iff.mpr ho
  change 1/4 < d*‖(L 1 k).val‖
  linarith [hm.up,mul_le_mul_of_nonneg_right hl (norm_nonneg (L 1 k).val)]

end Thesis.Bridge

end
end

-- Source: Stage11/Events.lean
/-! # Two inequalities for conditioning at a common deterministic scale -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {R : ℝ} {U V : Set Curve}

def screen (R : ℝ) (U : Set Curve) := {f : Plane | ‖f‖ < R ∧ quotientPath f ∈ U}

theorem screen_open (R : ℝ) (hU : IsOpen U) : IsOpen (screen R U) :=
  (isOpen_lt continuous_norm continuous_const).inter (hU.preimage quotient_lipschitz.continuous)

def testSet (L : ℝ → Paths → Arc) (a d : ℝ) (U : Set Curve) :=
  beyond (lo a) (L d) ∩ {k | quotientPath (L d k).val ∈ thickening (66*a) U}

theorem Source.radius_meas (u : Source g L) (hd : d ∈ Ioc (0:ℝ) 1) (a : ℝ) :
    MeasurableSet (beyond a (L d)) :=
  measurableSet_lt measurable_const (size_cont.measurable.comp (u.chords _ hd).measurable)

theorem Source.test_meas (u : Source g L) (hd : d ∈ Ioc (0:ℝ) 1) (a : ℝ) (U : Set Curve) :
    MeasurableSet (testSet L a d U) :=
  (u.radius_meas hd _).inter (isOpen_thickening.measurableSet.preimage
    (quotient_lipschitz.continuous.measurable.comp
      (measurable_subtypeVal.comp (u.chords _ hd).measurable)))

theorem Start.upper_event (h : Start P C g r (p r)) (u : Source g L)
    (hr : 0 < r) (hra : r ≤ a) (ha : 0 < a) (ha' : 64*a ≤ 1) (hd : d ∈ Ioc (0:ℝ) 1)
    (hR : 0 < R) (U : Set Curve) :
    P (arrived C g r a d (width d a R) ∩
      (outer (p r) ∩ {w | (retimed p r w).val ∈ screen R U})) ≤
      P (arrived C g r a d (width d a R)) * pathLaw (testSet L a d U) := by
  refine h.gate_bound u hr hra hd (u.test_meas hd _ _) ?_
  rintro w ⟨ho,hn,hw⟩ k he c hc τ hm
  have hf : ‖(p r w).val‖ < R := (same_size (retimed_same p hr w)).trans_lt hn
  have hp : 1/2 < ‖(p r w).val‖ := size_iff.mpr ho
  refine ⟨?_,mem_thickening_iff.mpr ⟨quotientPath (p r w).val,?_,?_⟩⟩
  · change lo a < ‖(L d k).val‖
    rw [he]
    exact hm.lower ha ha' hR hc hf hp
  · rw [quotient_equal (retimed_same p hr w)]
    exact hw
  rw [dist_comm,he]
  exact (hm.approx ha ha' hR hc hf).trans_lt (by linarith)

theorem Start.lower_event (h : Start P C g r Q) (u : Source g L)
    (hr : 0 < r) (hra : r ≤ a) (hd : d ∈ Ioc (0:ℝ) 1) (ε : ℝ) :
    P (arrived C g r a d ε ∩ (outer Q)ᶜ) ≤
      P (arrived C g r a d ε) * pathLaw (beyond (hi a) (L d))ᶜ := by
  refine h.gate_bound u hr hra hd (u.radius_meas hd _).compl ?_
  intro w hw k he c hc τ hm hh
  apply hw
  apply size_iff.mp
  apply hm.outer hd.1 hc.1.le
  rw [← he]
  exact hh

end Thesis.Bridge

end
end

-- Source: Stage11/Normalize.lean
/-! # Normalizing the restart bounds by the rare outer event -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

theorem normalize [IsProbabilityMeasure P] (hL : IsProbabilityMeasure pathLaw)
    {O A : Set Ω} {T D : Set Paths} (hO : MeasurableSet O) (hp : 0 < P O)
    (hd : MeasurableSet D) (hd' : 0 < pathLaw.real D) (hx : 0 < x)
    (hu : P (A ∩ (O ∩ Y)) ≤ P A * pathLaw T)
    (hl : P (A ∩ Oᶜ) ≤ P A * pathLaw Dᶜ)
    (hb : ProbabilityTheory.cond P O Aᶜ ≤ ENNReal.ofReal x) :
    (ProbabilityTheory.cond P O).real Y ≤ pathLaw.real T / pathLaw.real D + x := by
  have := cond_isProbabilityMeasure hp.ne'
  have real_product {F : Set Ω} {K : Set Paths} (he : P F ≤ P A * pathLaw K) :
      P.real F ≤ P.real A * pathLaw.real K := by
    simpa only [measureReal_def,ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) he
  have h₁ := real_product hl
  rw [probReal_compl_eq_one_sub hd] at h₁
  have h₂ : P.real A ≤ P.real (A ∩ Oᶜ) + P.real O := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    exact fun w hw => or_iff_not_imp_right.mpr fun hn => ⟨hw,hn⟩
  have h₃ : P.real A * pathLaw.real D ≤ P.real O := by linarith
  have h₄ : 0 < P.real O := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  refine (measureReal_mono (show Y ⊆ (A ∩ Y) ∪ Aᶜ from
    fun w hw => or_iff_not_imp_right.mpr fun hn => ⟨not_not.mp hn,hw⟩)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [measureReal_def,ProbabilityTheory.cond_apply hO,inter_left_comm,ENNReal.toReal_mul,
      ENNReal.toReal_inv,← measureReal_def,← measureReal_def,← div_eq_inv_mul]
    rw [div_le_div_iff₀ h₄ hd']
    refine (mul_le_mul_of_nonneg_right (real_product hu) hd'.le).trans ?_
    rw [mul_right_comm,mul_comm _ (pathLaw.real T)]
    exact mul_le_mul_of_nonneg_left h₃ measureReal_nonneg
  simpa only [measureReal_def,ENNReal.toReal_ofReal hx.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

variable {R : ℝ} {U : Set Curve}

theorem eventual_screen (u : Source g L) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (ha : 0 < a) (ha' : 256*a ≤ 1)
    (hd : 0 < d) (hda : d < a) (hd' : 0 < pathLaw.real (beyond (hi a) (L d))) (hx : 0 < x)
    {K : ℝ≥0∞} (hK : ∀ᶠ r in 𝓝[>] (0:ℝ), (P (outer (p r)))⁻¹ * P (beyond (a/2) (p r)) ≤ K)
    (hk : K * pathLaw (huge L d) ≤ ENNReal.ofReal x) (hU : IsOpen U) (hR : 0 < R) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (planarLaw P p r).real (screen R U) ≤
      pathLaw.real (testSet L a d U) / pathLaw.real (beyond (hi a) (L d)) + x := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hi' : d ∈ Ioc (0:ℝ) 1 := ⟨hd,by linarith⟩
  filter_upwards [hK,Ioo_mem_nhdsGT hd] with r hk' hr
  have hi : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le.trans hi'.2⟩
  obtain ⟨C,hs⟩ := start hB hg hg' h hi
  have hra := (hr.2.trans hda).le
  rw [measureReal_def,law_apply h hi (screen_open R hU).measurableSet]
  exact normalize (u.motion.hasLaw_eval 0).isProbabilityMeasure (h _ hi).outer_meas
    ((h _ hi).outer_pos hB hg hg' hr.1) (u.radius_meas hi' _) hd' hx
    (hs.upper_event u hr.1 hra ha (by linarith) hi' hR U)
    (hs.lower_event u hr.1 hra hi' _)
    (conditional_bound h hi hk' (hs.bypass u hr.1 hr.2 hda ha' (by unfold width; positivity)) hk)

end Thesis.Bridge

end
end

-- Source: Stage11/Ratio.lean
/-! # Using the power law to bound the cost of shifting the cutoff -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

theorem choose_radius (u : Source g L) (ht : 0 < t) (hx : 0 < x) :
    ∃ a : ℝ, 0 < a ∧ 256*a ≤ 1 ∧ 132*a < t ∧
      cutoffMass g (lo a) / cutoffMass g (hi a) < 1+x := by
  have hp := cutoff_pos u.motion u.positive u.small (show (0:ℝ) < hi 0 by norm_num [hi])
  have hc : ContinuousAt (fun a => cutoffMass g (lo a) / cutoffMass g (hi a)) 0 := by
    refine ContinuousAt.div ?_ ?_ hp.ne'
    · unfold cutoffMass lo
      fun_prop (disch := norm_num)
    unfold cutoffMass hi
    fun_prop (disch := norm_num)
  have he : Tendsto (fun a => cutoffMass g (lo a) / cutoffMass g (hi a)) (𝓝[>] 0)
      (𝓝 (1:ℝ)) := by
    have hl := hc.continuousWithinAt (s := Ioi 0)
    rw [ContinuousWithinAt,show lo 0 = hi 0 by norm_num [lo,hi],div_self hp.ne'] at hl
    exact hl
  have hf : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 (min (1/256) (t/132)) :=
    Ioo_mem_nhdsGT (lt_min (by norm_num) (by positivity))
  obtain ⟨a,ha,he'⟩ := (hf.and
    (he.eventually (gt_mem_nhds (show (1:ℝ) < 1+x by linarith)))).exists
  exact ⟨a,ha.1,by linarith [(lt_min_iff.mp ha.2).1],by linarith [(lt_min_iff.mp ha.2).2],he'⟩

theorem Source.ratio (u : Source g L) (ha : 0 < a) (ha' : 256*a ≤ 1)
    (hc : cutoffMass g (lo a) / cutoffMass g (hi a) < 1+x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < pathLaw.real (beyond (hi a) (L d)) ∧
      pathLaw.real (beyond (lo a) (L d)) / pathLaw.real (beyond (hi a) (L d)) ≤ 1+x := by
  have hl : 0 < lo a := by unfold lo; linarith
  have hh : 0 < hi a := by unfold hi; linarith
  have hp := cutoff_pos u.motion u.positive u.small hh
  have hn := cutoff_limit u.motion u.positive u.small u.chords hl
  have hd := cutoff_limit u.motion u.positive u.small u.chords hh
  filter_upwards [self_mem_nhdsWithin,hd.eventually (lt_mem_nhds hp),
    (hn.div hd hp.ne').eventually (gt_mem_nhds hc)] with d hpos hp' he
  have hd' : 0 < d := hpos
  have hm : 0 < d ^ (-shape g) := by positivity
  refine ⟨pos_of_mul_pos_right hp' hm.le,?_⟩
  rw [← mul_div_mul_left _ _ hm.ne']
  exact le_of_lt he

end Thesis.Bridge

end
end

-- Source: Stage11/Separate.lean
/-! # Separated tests for any two subsequential laws -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν ρ : ProbabilityMeasure Plane}
variable {R : ℝ} {U V : Set Curve}

theorem cluster_bound (hc : Cluster P p ν) {W : Set Plane} (hw : IsOpen W)
    (hx : 0 ≤ x) (he : ∀ᶠ r in 𝓝[>] (0:ℝ), (planarLaw P p r).real W ≤ x) :
    (ν : Measure Plane).real W ≤ x := by
  obtain ⟨v,μ,h⟩ := hc
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.weak hw
  refine ENNReal.toReal_le_of_le_ofReal hx (hl.trans (liminf_le_of_frequently_le ?_))
  apply Eventually.frequently
  filter_upwards [h.zero.eventually he] with n hn
  have hm : (μ n : Measure Plane).real W ≤ x := by rw [h.law]; exact hn
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal hm

theorem Source.separate (u : Source g L) (hd : d ∈ Ioc (0:ℝ) 1) (ha : 132*a < t)
    (hs : ∀ y ∈ U, ∀ z ∈ V, t ≤ dist y z) :
    pathLaw.real (testSet L a d U) + pathLaw.real (testSet L a d V) ≤
      pathLaw.real (beyond (lo a) (L d)) := by
  have := (u.motion.hasLaw_eval 0).isProbabilityMeasure
  have he : Disjoint (testSet L a d U) (testSet L a d V) := by
    apply Set.disjoint_left.mpr
    intro k hk hl
    obtain ⟨y,hy,hy'⟩ := mem_thickening_iff.mp hk.2
    obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp hl.2
    linarith [hs _ hy _ hz,dist_triangle_left y z (quotientPath (L d k).val)]
  rw [← measureReal_union he (u.test_meas hd _ _)]
  exact measureReal_mono (union_subset (inter_subset_left) (inter_subset_left))

theorem screen_sum (hν : Cluster P p ν) (hρ : Cluster P p ρ) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (hU : IsOpen U) (hV : IsOpen V)
    (hR : 0 < R) (ht : 0 < t) (hs : ∀ y ∈ U, ∀ z ∈ V, t ≤ dist y z) :
    (ν : Measure Plane).real (screen R U) + (ρ : Measure Plane).real (screen R V) ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε he
  have hx : 0 < ε/3 := by positivity
  obtain ⟨L,u⟩ := source hB hg hg'
  obtain ⟨a,ha,ha',ht',hc⟩ := choose_radius u ht hx
  obtain ⟨K,hK,hK'⟩ := small_ratio_bound hB hg hg' h ha
  obtain ⟨δ,hδ,hb⟩ := budget hK (ENNReal.ofReal_pos.mpr hx)
  have hf : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 a := Ioo_mem_nhdsGT ha
  obtain ⟨d,hd,hf',hp,hr⟩ := (hf.and ((u.huge_small hδ).and (u.ratio ha ha' hc))).exists
  have hk := (mul_le_mul_of_nonneg_left hf' (show 0 ≤ K from bot_le)).trans hb
  have hb' {W} (hW : IsOpen W) := eventual_screen u hB hg hg' h ha ha' hd.1 hd.2 hp hx hK' hk hW hR
  have hv := cluster_bound hν (screen_open R hU) (by positivity) (hb' hU)
  have hw := cluster_bound hρ (screen_open R hV) (by positivity) (hb' hV)
  have hl := u.separate (d := d) ⟨hd.1,by linarith [hd.2]⟩ ht' hs
  have hh := (div_le_div_of_nonneg_right hl hp.le).trans hr
  rw [add_div] at hh
  linarith

end Thesis.Bridge

end
end

-- Source: Stage11/Exhaust.lean
/-! # Removing the auxiliary radius and separating closed sets -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν ρ : ProbabilityMeasure Plane}
variable {R : ℝ} {U V : Set Curve}

theorem exhaust {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {S : ℕ → Set α} {K : Set α} (hm : Monotone S) (he : ⋃ n, S n = K) :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 (μ.real K)) := by
  rw [← he]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hm)

theorem remove_screen (ν : ProbabilityMeasure Plane) (hU : IsOpen U) :
    Tendsto (fun n : ℕ => (ν : Measure Plane).real (screen (n+1) U)) atTop
      (𝓝 (((ν : Measure Plane).map quotientPath).real U)) := by
  rw [measureReal_def,Measure.map_apply quotient_lipschitz.continuous.measurable hU.measurableSet]
  refine exhaust _ ?_ ?_
  · exact fun i j hij f hf => ⟨hf.1.trans_le (by gcongr),hf.2⟩
  ext f
  simp only [mem_iUnion,screen,mem_ofPred_eq,mem_preimage]
  refine ⟨fun ⟨_,_,hf⟩ => hf,fun hf => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ‖f‖
  exact ⟨n,by linarith,hf⟩

theorem open_sum (hν : Cluster P p ν) (hρ : Cluster P p ρ) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (hU : IsOpen U) (hV : IsOpen V)
    (ht : 0 < t) (hs : ∀ y ∈ U, ∀ z ∈ V, t ≤ dist y z) :
    ((ν : Measure Plane).map quotientPath).real U + ((ρ : Measure Plane).map quotientPath).real V
      ≤ 1 := by
  apply le_of_tendsto ((remove_screen ν hU).add (remove_screen ρ hV))
  exact Eventually.of_forall fun n => screen_sum hν hρ hB hg hg' h hU hV (by positivity) ht hs

def outside (U : Set Curve) (n : ℕ) := (cthickening (2*layer n) U)ᶜ

theorem outside_mono (U : Set Curve) : Monotone (outside U) := by
  intro i j hij
  apply compl_subset_compl.mpr
  apply cthickening_mono
  unfold layer
  gcongr

theorem outside_union (hu : IsClosed U) : ⋃ n, outside U n = Uᶜ := by
  refine subset_antisymm (iUnion_subset fun _ => compl_subset_compl.mpr
    (self_subset_cthickening _)) ?_
  intro x hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hu.isOpen_compl x hx
  obtain ⟨n,hn⟩ := exists_ix (ε/2) (by positivity)
  refine mem_iUnion.mpr ⟨n,?_⟩
  intro hc
  obtain ⟨y,hy,hy'⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' hε (by linarith : 2*layer n < ε) U hc)
  rw [dist_comm] at hy'
  exact hball (mem_ball.mpr hy') hy

theorem outside_gap (U : Set Curve) (n : ℕ) :
    ∀ y ∈ thickening (layer n) U, ∀ z ∈ outside U n, layer n ≤ dist y z := by
  intro y hy z hz
  obtain ⟨x,hx,hx'⟩ := mem_thickening_iff.mp hy
  by_contra! hl
  apply hz
  apply thickening_subset_cthickening
  exact mem_thickening_iff.mpr ⟨x,hx,by linarith [dist_triangle_left z x y]⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Identify.lean
/-! # Uniqueness after forgetting the clock -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν ρ : ProbabilityMeasure Plane}
variable {R : ℝ} {U V : Set Curve}

theorem map_prob (ν : ProbabilityMeasure Plane) :
    IsProbabilityMeasure ((ν : Measure Plane).map quotientPath) :=
  (Measure.isProbabilityMeasure_map_iff quotient_lipschitz.continuous.measurable.aemeasurable).mpr
    inferInstance

theorem closed_le (hν : Cluster P p ν) (hρ : Cluster P p ρ) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (hu : IsClosed U) :
    (ν : Measure Plane).map quotientPath U ≤ (ρ : Measure Plane).map quotientPath U := by
  have := map_prob ν
  have := map_prob ρ
  have hl := exhaust ((ρ : Measure Plane).map quotientPath) (outside_mono U) (outside_union hu)
  have hs : ((ν : Measure Plane).map quotientPath).real U +
      ((ρ : Measure Plane).map quotientPath).real Uᶜ ≤ 1 := by
    apply le_of_tendsto (tendsto_const_nhds.add hl)
    refine Eventually.of_forall fun n => ?_
    exact (add_le_add_left (measureReal_mono (self_subset_thickening (layer_pos n) U)) _).trans
      (open_sum hν hρ hB hg hg' h isOpen_thickening isClosed_cthickening.isOpen_compl
        (layer_pos n) (outside_gap U n))
  rw [probReal_compl_eq_one_sub hu.measurableSet] at hs
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simp only [measureReal_def] at hs
  linarith

theorem identified (hν : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) : Identified P p ν := by
  intro ρ hρ
  have := map_prob ν
  have := map_prob ρ
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun K hk => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := Curve),borel_eq_generateFrom_isClosed]
  exact le_antisymm (closed_le hρ hν hB hg hg' h hk) (closed_le hν hρ hB hg hg' h hk)

end Thesis.Bridge

end
end

-- Source: Stage11/Gaussian.lean
/-! # A Gaussian process on the product space and its dyadic increments -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

open BrownianReal

theorem pre_motion : ∃ μ : Measure (ℝ≥0 → ℝ),
    IsPreBrownianReal (fun t w => w t) μ := by
  have h := isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily
  exact ⟨_,⟨fun I => ⟨I.measurable_restrict.aemeasurable,h I⟩⟩⟩

theorem gaussian_step (h : IsPreBrownianReal B P) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∃ U, HasLaw U (gaussianReal 0 1) P ∧ ∀ w,
      dist (raw B s w) (raw B t w) = √(t-s) * ‖U w‖ := by
  rcases ht.eq_or_lt with rfl|hlt
  · exact ⟨_,h.hasLaw_eval 1,fun w => by simp⟩
  let c := (t-s).toNNReal
  have hc : 0 < c := Real.toNNReal_pos.mpr (sub_pos.mpr hlt)
  have hl := ((h.shift s.toNNReal).smul hc.ne').hasLaw_eval 1
  have he : s.toNNReal + c = t.toNNReal := by
    ext
    rw [NNReal.coe_add,Real.coe_toNNReal _ hs,show (c:ℝ) = t-s from
      Real.coe_toNNReal _ (sub_nonneg.mpr ht),Real.coe_toNNReal _ (hs.trans ht)]
    ring
  simp only [mul_one,he,show (c:ℝ) = t-s from Real.coe_toNNReal _ (sub_nonneg.mpr ht)] at hl
  refine ⟨_,hl,fun w => ?_⟩
  have hp := Real.sqrt_pos_of_pos (sub_pos.mpr hlt)
  nth_rw 1 [← Real.norm_of_nonneg hp.le]
  rw [← norm_mul,dist_comm,dist_eq_norm, mul_inv_cancel_left₀ hp.ne']
  rfl

theorem gaussian_tail (h : IsPreBrownianReal B P) (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ mesh n →
      P.real {w | a*r^n ≤ dist (raw B s w) (raw B t w)} ≤
        C * (((1/2)/r^2)^2)^n := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let f := fun x : ℝ => ‖x‖^4
  let μ := gaussianReal 0 1
  let c := ∫ x, f x ∂μ
  have hm : MemLp (id : ℝ → ℝ) (↑(4:ℕ)) μ :=
    (HasLaw.id (μ := μ)).hasGaussianLaw.memLp (by finiteness)
  have hf : Integrable f μ := hm.integrable_norm_pow (by decide)
  refine ⟨c / a^4,fun n s t hs ht hst => ?_⟩
  obtain ⟨U,hu,he⟩ := gaussian_step h hs ht
  have hi := (hu.integrable_comp hf).const_mul ((mesh n)^2)
  have hn : 0 ≤ᵐ[P] fun w => (mesh n)^2 * f (U w) :=
    Eventually.of_forall fun _ => by unfold f; positivity
  have hh := mul_meas_ge_le_integral_of_nonneg hn hi ((a*r^n)^4)
  rw [integral_const_mul,show (∫ w, f (U w) ∂P) = c from hu.integral_comp hf.aestronglyMeasurable] at hh
  apply (measureReal_mono (μ := P) (s₂ := {w | (a*r^n)^4 ≤ (mesh n)^2 * f (U w)}) ?_).trans
  · apply (le_div_iff₀' (by positivity : 0 < (a*r^n)^4)).mpr hh |>.trans
    change (mesh n)^2 * c / (a*r^n)^4 ≤ _
    unfold mesh
    simp only [mul_pow a,div_pow,← pow_mul,mul_comm n 2,show n*4 = 2*(2*n) from by ring]
    exact le_of_eq (by ring)
  intro w hw
  rw [mem_ofPred_eq,he] at hw
  have hw' := pow_le_pow_left₀ (by positivity) hw 4
  rw [mul_pow (√(t-s)),show √(t-s)^4 = (t-s)^2 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (sub_nonneg.mpr ht)]] at hw'
  exact hw'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr ht) hst 2) (by positivity))

end Thesis.Bridge

end
end

-- Source: Stage11/Continuous.lean
/-! # Continuous paths reconstructed from successive dyadic meshes -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {b : ℝ → ℝ} {r s t : ℝ} {M n : ℕ}

def dyadicLimit (b : ℝ → ℝ) (t : ℝ) :=
  limUnder atTop (fun n => b (TraceFlow.lower t n))

theorem gap_to_limit (ht : t ∈ Icc 0 (M:ℝ)) (hr : 0 < r) (hr' : r < 1)
    (hq : ∀ j ≥ n, Quiet b M r j) :
    dist (b (TraceFlow.lower t n)) (dyadicLimit b t) ≤ r^n := by
  have ha (i : ℕ) :
      dist (b (TraceFlow.lower t (i+n))) (b (TraceFlow.lower t (i+1+n))) ≤ ((1-r)*r^n)*r^i := by
    rw [show i+1+n = i+n+1 by omega]
    have hl : TraceFlow.lower t (i+n) = TraceFlow.node (i+n+1) (2*idx t (i+n)) := by
      simp only [TraceFlow.lower,TraceFlow.node,Nat.cast_mul,Nat.cast_ofNat,mesh,pow_succ]; ring
    rw [hl]
    rcases child ht.1 (i+n) with h|h
    · rw [TraceFlow.lower,h,dist_self]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr'.le) (by positivity)) (by positivity)
    · have hh := idx_lt ht (i+n+1)
      rw [h] at hh
      rw [TraceFlow.lower,h]
      apply (hq (i+n+1) (by omega) _ (by omega)).le.trans
      rw [pow_succ,pow_add]
      rw [← mul_assoc, mul_comm (r^i)]
      exact (mul_le_of_le_one_right (by have := sub_pos.mpr hr'; positivity) hr'.le).trans
        ((mul_assoc _ _ _).symm.le)
  have hu := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr' ha)
  obtain ⟨x,hx⟩ := hu
  have hs : Tendsto (fun j => b (TraceFlow.lower t j)) atTop (𝓝 x) :=
    (tendsto_add_atTop_iff_nat n).mp hx
  rw [dyadicLimit, (limUnder_eq_iff ⟨_,hs⟩).mpr hs]
  have hd := dist_le_of_le_geometric_of_tendsto r _ hr' ha hx 0
  simpa only [zero_add,pow_zero,mul_one,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hr'.ne')] using hd

theorem adjacent (hs : s ∈ Icc 0 (M:ℝ)) (ht : s ≤ t) (hd : t-s < mesh n)
    (hr : 0 < r) (hq : Quiet b M r n) :
    dist (b (TraceFlow.lower s n)) (b (TraceFlow.lower t n)) ≤ r^n := by
  have hp := mesh_pos n
  have h₁ : idx s n ≤ idx t n := Nat.floor_mono (div_le_div_of_nonneg_right ht hp.le)
  have h₂ : idx t n < idx s n + 2 := by
    rw [idx,Nat.floor_lt (div_nonneg (hs.1.trans ht) hp.le),div_lt_iff₀ hp]
    push_cast
    have hh := upper_gt s n
    unfold TraceFlow.lower TraceFlow.node at hh
    linarith
  rcases (show idx t n = idx s n ∨ idx t n = idx s n + 1 by omega) with e|e
  · rw [TraceFlow.lower,TraceFlow.lower,e,dist_self]
    positivity
  rw [TraceFlow.lower,TraceFlow.lower,e]
  exact (hq _ (idx_lt hs n)).le.trans (mul_le_of_le_one_left (by positivity) (by linarith))

theorem dyadic_continuous (hr : 0 < r) (hr' : r < 1)
    (hq : ∀ M, ∀ᶠ j in atTop, Quiet b M r j) :
    Continuous (fun t : ℝ≥0 => dyadicLimit b t) := by
  apply Metric.continuous_iff.mpr
  intro t ε he
  obtain ⟨M,hM⟩ := exists_nat_gt ((t:ℝ)+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hq M)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually
      (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity)))).exists
  refine ⟨min 1 (mesh n),lt_min one_pos (mesh_pos n),fun s hs => ?_⟩
  rw [NNReal.dist_eq] at hs
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hs
  have h₁ : (s:ℝ) ∈ Icc 0 (M:ℝ) := ⟨s.2,by linarith [(abs_lt.mp hl).2]⟩
  have h₂ : (t:ℝ) ∈ Icc 0 (M:ℝ) := ⟨t.2,by linarith⟩
  have h₃ : ∀ j ≥ n, Quiet b M r j := fun j hj => hN j (hn.trans hj)
  have h₄ : dist (b (TraceFlow.lower s n)) (b (TraceFlow.lower t n)) ≤ r^n := by
    rcases le_total (s:ℝ) (t:ℝ) with e|e
    · exact adjacent h₁ e (by linarith [(abs_lt.mp hu).1]) hr (h₃ n le_rfl)
    rw [dist_comm]
    exact adjacent h₂ e (abs_lt.mp hu).2 hr (h₃ n le_rfl)
  have h₅ : r^n < ε/3 := hn'
  refine (dist_triangle _ (b (TraceFlow.lower s n)) _).trans_lt ?_
  rw [dist_comm (dyadicLimit b s)]
  linarith [gap_to_limit h₁ hr hr' h₃,gap_to_limit h₂ hr hr' h₃,
    dist_triangle (b (TraceFlow.lower s n)) (b (TraceFlow.lower t n)) (dyadicLimit b t)]

end Thesis.Bridge

end
end

-- Source: Stage11/Wiener.lean
/-! # Existence of Brownian motion on the common continuous path space -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}

theorem mesh_steps (h : IsPreBrownianReal B P)
    (s t : ℕ → ℕ → ℝ) (hs : ∀ n k, 0 ≤ s n k) (ht : ∀ n k, s n k ≤ t n k)
    (hd : ∀ n k, t n k - s n k ≤ mesh n) (M : ℕ) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ k < TraceFlow.count M n,
      dist (raw B (s n k) w) (raw B (t n k) w) < (1-7/8)*(7/8:ℝ)^n := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hC⟩ := gaussian_tail h (by norm_num : (0:ℝ) < 1-7/8) (by norm_num : (0:ℝ) < 7/8)
  have hb := fun n k => hC n _ _ (hs n k) (ht n k) (hd n k)
  have he := eventual_grid (P := P) M (by norm_num) (by norm_num) hb
  exact he.mono fun w hw => hw.mono fun n hn k hk => lt_of_not_ge (hn k hk)

def version (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) :=
  dyadicLimit (fun s => raw B s w) t

theorem version_eq (h : IsPreBrownianReal B P) (t : ℝ≥0) : B t =ᵐ[P] version B t := by
  have he := mesh_steps h (fun n _ => TraceFlow.lower t n) (fun _ _ => t)
    (fun n _ => node_pos n _) (fun n _ => lower_le t.2 n)
    (fun n _ => by linarith [upper_gt t n]) 0
  filter_upwards [he] with w hw
  have ht : Tendsto (fun n => raw B (TraceFlow.lower t n) w) atTop (𝓝 (B t w)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz : Tendsto (fun n : ℕ => (1-7/8)*(7/8:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 7/8)
        (by norm_num)).const_mul (1-7/8)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
    filter_upwards [hw] with n hn
    simpa only [raw,Real.toNNReal_coe] using (hn 0 (by unfold TraceFlow.count; positivity)).le
  exact ((limUnder_eq_iff ⟨_,ht⟩).mpr ht).symm

theorem version_brownian (h : IsPreBrownianReal B P) : IsBrownianReal (version B) P := by
  have he : ∀ᵐ w ∂P, ∀ M, ∀ᶠ n in atTop, Quiet (fun s => raw B s w) M (7/8) n := by
    apply ae_all_iff.mpr
    intro M
    have hd (n k : ℕ) : TraceFlow.node n (k+1) - TraceFlow.node n k = mesh n := by
      simp [TraceFlow.node,add_mul]
    exact mesh_steps h TraceFlow.node (fun n k => TraceFlow.node n (k+1)) node_pos
      (fun n k => sub_nonneg.mp ((hd n k).symm ▸ (mesh_pos n).le))
      (fun n k => (hd n k).le) M
  exact ⟨h.congr (version_eq h),he.mono fun _ hw =>
    dyadic_continuous (by norm_num) (by norm_num) hw⟩

theorem canonical : IsBrownianReal Transience.coord pathLaw := by
  obtain ⟨μ,hμ⟩ := pre_motion
  obtain ⟨C,hC,-⟩ := continuous_version (version_brownian hμ)
  rw [pathLaw_eq hC]
  exact coord_brownian hC

end Thesis.Bridge

end
end

-- Source: Stage11/Convergence.lean
/-! # Full conditional convergence and existence of the ordered bubble -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν : ProbabilityMeasure Plane}

theorem conditional_limit (hc : Cluster P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (F : BoundedContinuousFunction Curve ℝ) :
    Tendsto (curveMean P p F) (𝓝[>] (0:ℝ))
      (𝓝 (∫ f, F (quotientPath f) ∂(ν : Measure Plane))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm := cutoff_pos hB hg hg' (by norm_num : (0:ℝ) < 1/2)
  have ht := weight_limit hB hg hg' h
  have hv := ((identified hc hB hg hg' h).limit hB hg hg' h F).div ht hm.ne'
  rw [mul_div_cancel_left₀ _ hm.ne'] at hv
  apply hv.congr'
  filter_upwards [ht.eventually (lt_mem_nhds hm),Ioc_mem_nhdsGT one_pos] with r hr hi
  have hp := h r hi
  rw [Pi.div_apply,weight_times (hp.outer_pos hB hg hg' hi.1) hp.measurable
    (Eventually.of_forall fun _ => ⟨Homeomorph.refl _,rfl,rfl,fun _ => rfl⟩) (curve_test F),
    mul_div_cancel_left₀ _ (ne_of_gt hr)]
  rfl

theorem ordered_bubble (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∃ μ : Measure Root, Bubble g P p μ ∧
      ∀ (q : ℝ → Ω → Arc) (μ' : Measure Root), PlanarChords P B g q →
        Bubble g P q μ' → ordered μ = ordered μ' := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ν,hc,-⟩ := exists_cluster hB hg hg' h
  obtain ⟨μ,hm⟩ := hc.construct hB hg hg' h (regular_limit hc hB hg hg' h)
    (identified hc hB hg hg' h)
  exact ⟨μ,hm,fun _ _ hq hm' => hm.unique hm' h hq⟩

end Thesis.Bridge

end
end

-- Source: Stage11/Universal.lean
/-! # Independence of the Brownian realization and the chord versions -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν : ProbabilityMeasure Plane}

instance path_probability : IsProbabilityMeasure pathLaw :=
  (canonical.hasLaw_eval 0).isProbabilityMeasure

theorem chord_law (hB : IsBrownianReal B P)
    (hp : PlanarChord P B g r Q) {l : Paths → Arc}
    (hl : PlanarChord pathLaw Transience.coord g r l) :
    P.map (Rooted.observation Q) = pathLaw.map (Rooted.observation l) := by
  obtain ⟨C,hC,he⟩ := continuous_version hB
  have hf := hl.formula
  rw [pathLaw_eq hC] at hf
  rw [pathLaw_eq hC,Measure.map_map (observation_meas hl.measurable) (sample_meas hC)]
  apply Measure.map_congr
  filter_upwards [hp.formula,he,ae_of_ae_map (sample_meas hC).aemeasurable hf]
    with w hw he' hf'
  have hq : Q w = l (sample hC w) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rw [hw t,hf' t,same_driver he' g,coord_drive]
  simp only [Function.comp_apply,Rooted.observation,hq]

theorem canonical_endpoint [IsFiniteMeasure P] (hB : IsBrownianReal B P)
    (hp : PlanarChords P B g p) (hl : PlanarChords pathLaw Transience.coord g L)
    {μ : Measure Curve} (he : WeakEndpoint g P p μ) :
    WeakEndpoint g pathLaw L μ := by
  intro s hs
  obtain ⟨hf,ht⟩ := he _ hs
  refine ⟨hf,ht.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  apply FiniteMeasure.toMeasure_injective
  change ENNReal.ofReal (r ^ (-shape g)) • (P.map (Rooted.observation (p r))).restrict (regionAbove s) =
    ENNReal.ofReal (r ^ (-shape g)) • (pathLaw.map (Rooted.observation (L r))).restrict (regionAbove s)
  rw [chord_law hB (hp r hr) (hl r hr)]

theorem universal (hB : IsBrownianReal B P)
    (hp : PlanarChords P B g p) (hl : PlanarChords pathLaw Transience.coord g L)
    {μ μ' : Measure Root} (hμ : Bubble g P p μ) (hμ' : Bubble g pathLaw L μ') :
    ordered μ = ordered μ' := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (canonical_endpoint hB hp hl (hμ.weak hp)).unique (hμ'.weak hl) hl hl
    (ordered_positive hμ.simple) (ordered_positive hμ'.simple)

end Thesis.Bridge

end
end

-- Source: Stage11/Proposition.lean
/-! # Revised Proposition 1.1.5 for ordinary SLE bubbles -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
namespace Thesis.Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r d a t s x y c ε δ : ℝ} {q l : Arc}
variable {C : ℝ≥0 → Ω → ℝ} {Q : Ω → Arc} {L : ℝ → Paths → Arc} {Y S : Set Ω} {η : ℝ≥0∞}
variable {ν : ProbabilityMeasure Plane}

/-- The full endpoint limit and the radius formula on any Brownian probability space. -/
theorem for_motion [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ p, PlanarChords P B (√κ) p ∧
      ∃ μ : Measure Root, Bubble (√κ) P p μ ∧ SigmaFinite (ordered μ) ∧
        ordered μ univ = ∞ ∧ WeakEndpoint (√κ) P p (ordered μ) ∧
        (∀ s > 0, μ.real (above s) = cutoffMass (√κ) s) ∧
        μ.real encloses = massConstant (shape (√κ)) ∧ 0 < μ encloses ∧ μ encloses < ∞ ∧
        NullMeasurableSet encloses μ ∧ IsProbabilityMeasure (ProbabilityTheory.cond μ encloses) ∧
        Formula κ μ := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨p,h,-,⟨ν,hc,-⟩,finish⟩ := Compactness.proposition_1_1_5 hB hk hk'
  exact ⟨p,h,finish (.inl ⟨ν,hc,regular_limit hc hB hg hg' h,identified hc hB hg hg' h⟩)⟩

/-- The Brownian motion, chord family and ordered bubble measure are constructed.
The two inequalities on κ are the only hypotheses. -/
theorem proposition_1_1_5 {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ p, PlanarChords pathLaw Transience.coord (√κ) p ∧
      ∃ μ : Measure Root, Bubble (√κ) pathLaw p μ ∧ SigmaFinite (ordered μ) ∧
        ordered μ univ = ∞ ∧ WeakEndpoint (√κ) pathLaw p (ordered μ) ∧
        (∀ s > 0, μ.real (above s) = cutoffMass (√κ) s) ∧
        μ.real encloses = massConstant (shape (√κ)) ∧ 0 < μ encloses ∧ μ encloses < ∞ ∧
        NullMeasurableSet encloses μ ∧ IsProbabilityMeasure (ProbabilityTheory.cond μ encloses) ∧
        Formula κ μ :=
  for_motion canonical hk hk'

/-- Uniqueness on ordered curves. Different choices of speed may give different lifts. -/
theorem unique_ordered {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃! M : Measure Curve, ∃ p, PlanarChords pathLaw Transience.coord (√κ) p ∧
      ∃ μ, Bubble (√κ) pathLaw p μ ∧ ordered μ = M := by
  obtain ⟨p,h,μ,hμ,-⟩ := proposition_1_1_5 hk hk'
  refine ⟨ordered μ,⟨p,h,μ,hμ,rfl⟩,?_⟩
  rintro _ ⟨q,hq,ν,hν,rfl⟩
  exact hν.unique hμ hq h

end Thesis.Bridge

end
end
