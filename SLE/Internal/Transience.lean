module
public import SLE.Internal.SimpleTrace

-- Source: Stage7/Scaling.lean
/-! # Covariance of the tip under dilations and reflection -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {b : ℝ → ℝ} {a t y : ℝ} {z : ℂ}

theorem solution_tip {u : ℝ → ℂ} (hb : Continuous b) (ht : 0 ≤ t) (hz : 0 < z.im)
    (h : Solution b z t u) (he : u t = (b t:ℂ) + pole y) : tipAt b t y = z := by
  obtain ⟨hd,hu⟩ := h.unique_on hb ht
  rw [tipAt,← he,hu (right_mem_Icc.mpr ht)]
  exact (conformal hb ht).left ⟨hz,hd⟩

def zoom (b : ℝ → ℝ) (a t : ℝ) := b (a^2*t)/a

theorem zoom_tip (hb : Continuous b) (ha : 0 < a) (ht : 0 ≤ t) (hy : 0 < y) :
    tipAt (zoom b a) t y = tipAt b (a^2*t) (a*y) / (a:ℂ) := by
  let z := tipAt b (a^2*t) (a*y)
  have h₀ : 0 < a^2 := sq_pos_of_pos ha
  have h := tip_mem hb (mul_nonneg h₀.le ht) (mul_pos ha hy)
  have hz : 0 < z.im := h.1.1
  have hu := solved h.1.2 hb
  have hc : Continuous (zoom b a) :=
    (hb.comp (continuous_const.mul continuous_id)).div_const _
  have hm : MapsTo (fun v : ℝ => a^2*v) (Icc 0 t) (Icc 0 (a^2*t)) := fun v hv =>
    ⟨mul_nonneg h₀.le hv.1,mul_le_mul_of_nonneg_left hv.2 h₀.le⟩
  have hn : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hh : 0 < (z/(a:ℂ)).im := by simpa using div_pos hz ha
  apply solution_tip (u := fun v => G b (a^2*v) z / (a:ℂ)) hc ht hh
  · refine ⟨by simp [G_zero],(hu.cont.comp (continuous_const.mul continuous_id).continuousOn hm).div_const _,?_,?_⟩
    · intro s hs
      rw [zoom,Complex.ofReal_div,← sub_div]
      exact div_ne_zero (hu.avoids _ (hm hs)) hn
    intro s hs
    have hd := hu.ode (a^2*s) ⟨mul_nonneg h₀.le hs.1,mul_lt_mul_of_pos_left hs.2 h₀⟩
    have hd' := (hd.scomp s ((hasDerivAt_id' s).const_mul (a^2)).hasDerivWithinAt
      (show MapsTo (fun v => a^2*v) (Ici s) (Ici (a^2*s)) from
        fun _ hv => mul_le_mul_of_nonneg_left hv h₀.le)).div_const (a:ℂ)
    convert! hd' using 1
    simp only [zoom,Complex.ofReal_div,← sub_div,Complex.real_smul,Complex.ofReal_pow,mul_one,z]
    rw [div_div_eq_mul_div]
    ring_nf
    field_simp
  rw [show G b (a^2*t) z = _ from h.2,zoom,pole,pole,Complex.ofReal_div,Complex.ofReal_mul]
  field_simp

theorem zoom_trace (h : Simple b) (ha : 0 < a) (ht : 0 ≤ t) :
    trace (zoom b a) t = trace b (a^2*t) / (a:ℂ) := by
  have he : Tendsto (fun y : ℝ => a*y) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin
      (fun _ hy => mul_pos ha hy)⟩
    have hc : Continuous (fun y : ℝ => a*y) := by fun_prop
    simpa only [mul_zero] using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply Tendsto.limUnder_eq
  exact (((h.extends_tip.limit (mul_nonneg (sq_nonneg _) ht)).comp he).div_const (a:ℂ)).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ hy => (zoom_tip h.cont ha ht hy).symm)

theorem flip_tip (hb : Continuous b) (ht : 0 ≤ t) (hy : 0 < y) :
    tipAt (-b) t y = -conj (tipAt b t y) := by
  let z := tipAt b t y
  have h := tip_mem hb ht hy
  have hz : 0 < z.im := h.1.1
  have hu := solved h.1.2 hb
  apply solution_tip (u := fun s => -conj (G b s z)) hb.neg ht (by simpa using hz)
  · refine ⟨by simp [G_zero,z],(Complex.continuous_conj.comp_continuousOn hu.cont).neg,?_,?_⟩
    · intro v hv
      have he : conj (G b v z - (b v:ℂ)) ≠ 0 := by
        intro e
        apply hu.avoids v hv
        simpa [z] using congrArg (starRingEnd ℂ) e
      simp only [Pi.neg_apply,Complex.ofReal_neg,neg_sub_neg]
      simpa only [map_sub,Complex.conj_ofReal,neg_sub] using neg_ne_zero.mpr he
    intro s hs
    have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
      (hu.ode s hs)).neg
    change HasDerivWithinAt (fun v => -conj (G b v z)) (-conj (2 / (G b s z - b s))) (Ici s) s at hd
    simp only [Pi.neg_apply,Complex.ofReal_neg,neg_sub_neg,← neg_sub (conj (G b s z)),div_neg]
    simpa only [map_div₀,map_sub,map_ofNat,Complex.conj_ofReal] using hd
  rw [show G b t z = _ from h.2]
  simp [pole,add_comm]

theorem flip_trace (h : Simple b) (ht : 0 ≤ t) : trace (-b) t = -conj (trace b t) := by
  apply Tendsto.limUnder_eq
  exact (Complex.continuous_conj.continuousAt.tendsto.comp (h.extends_tip.limit ht)).neg.congr'
    (Eventually.mono self_mem_nhdsWithin fun _ hy => (flip_tip h.cont ht hy).symm)

end Thesis.Transience

end
end

-- Source: Stage7/Motion.lean
/-! # Scaling a real Brownian driver on its given sample space -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {a : ℝ}

def rescale (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) (w : Ω) :=
  a⁻¹ * B ((a^2).toNNReal * t) w

theorem brownian_rescale (hB : IsBrownianReal B P) (ha : 0 < a) :
    IsBrownianReal (rescale B a) P := by
  have hp : 0 < (a^2).toNNReal := Real.toNNReal_pos.mpr (sq_pos_of_pos ha)
  have h := hB.smul hp.ne'
  rw [Real.coe_toNNReal _ (sq_nonneg a),Real.sqrt_sq ha.le] at h
  exact h

omit [MeasurableSpace Ω] in
theorem rescale_drive (B : ℝ≥0 → Ω → ℝ) (a g : ℝ) (w : Ω) :
    drive (rescale B a) g w = zoom (drive B g w) a := by
  funext t
  simp only [drive,Sampling.raw,zoom,rescale,Real.toNNReal_mul (sq_nonneg a),div_eq_mul_inv]
  ring

omit [MeasurableSpace Ω] in
theorem neg_drive (B : ℝ≥0 → Ω → ℝ) (g : ℝ) (w : Ω) :
    drive (-B) g w = -(drive B g w) := by
  funext t
  simp [drive,Sampling.raw]

end Thesis.Transience

end
end

-- Source: Stage7/Barrier.lean
/-! # A comparison principle for the angle equation -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Angle Thesis.Chordal
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {g x p C : ℝ} {F : ℝ → ℝ}

theorem curvature {f v : ℝ → ℝ} {a : ℝ} (hm : IsLocalMin f x)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (v t) t) (hv : HasDerivAt v a x) :
    v x = 0 ∧ 0 ≤ a := by
  have hx := hm.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨hx,?_⟩
  by_contra! hn
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), v (x+t) < 0 := by
    filter_upwards [hv.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
      self_mem_nhdsWithin] with t ht hp
    rw [smul_eq_mul,hx,sub_zero] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt hp))
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨l,r,hx',hh'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hd
    (show ∀ᶠ t in 𝓝 x, f x ≤ f t from hm))
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx'.2 (lt_add_of_pos_right x hδ))
  have hs (t) (ht : t ∈ Icc x y) := hh' (show t ∈ Ioo l r from
    ⟨hx'.1.trans_le ht.1,ht.2.trans_lt (lt_min_iff.mp hy').1⟩)
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f v hy
    (fun t ht => (hs t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hs t (Ioo_subset_Icc_self ht)).1)
  have hneg := hh (show t - x ∈ Ioo 0 δ from
    ⟨sub_pos.mpr ht.1,by linarith [ht.2,(lt_min_iff.mp hy').2]⟩)
  change v (x + (t-x)) < 0 at hneg
  rw [add_sub_cancel,ht'] at hneg
  exact hneg.not_ge (div_nonneg (sub_nonneg.mpr (hs y (right_mem_Icc.mpr hy.le)).2)
    (sub_pos.mpr hy).le)

theorem both_test (hg : 0 < g) (hg' : g < 2) : Test g 1 (both g 1) := by
  have h := profile_test hg hg' (le_of_lt (one_pos : (0:ℝ) < 1))
  have h' := mirrored h
  let f := profile g 1
  let u := fun t => f (π-t)
  have hd (x) (hx : x ∈ Ioo 0 π) :
      HasDerivAt (both g 1) (deriv f x + deriv u x) x := (h.d1 _ hx).add (h'.d1 _ hx)
  have hv (x) (hx : x ∈ Ioo 0 π) :
      HasDerivAt (deriv (both g 1)) (deriv (deriv f) x + deriv (deriv u) x) x := by
    apply ((h.d2 _ hx).add (h'.d2 _ hx)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hd t ht).deriv
  refine ⟨h.cont.add h'.cont,fun t ht => (hd t ht).differentiableAt.hasDerivAt,
    fun t ht => (hv t ht).differentiableAt.hasDerivAt,?_⟩
  intro t ht
  rw [(hd t ht).deriv,(hv t ht).deriv]
  change _ = 1 * (f t + u t)
  rw [mul_add,mul_add,add_add_add_comm, mul_add (1:ℝ)]
  exact congrArg₂ (· + ·) (h.eqn t ht) (h'.eqn t ht)

theorem drift_bound (hg : 0 < g) (hg' : g < 2) (hx : x ∈ Ioo (0:ℝ) (1/2)) :
    drift g x * x ≤ -(4-g^2)/8 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,two_le_pi])
  have hc : 1/2 ≤ cos x := by
    rw [← Real.cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [pi_pos]) (by linarith [hx.2,two_le_pi])
  have he : 1/2 ≤ cos x / sin x * x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    nlinarith [Real.sin_le hx.1.le,hx.1]
  rw [drift,mul_assoc]
  exact (mul_le_mul_of_nonpos_left he (by nlinarith : (g^2-4)/4 ≤ 0)).trans_eq (by ring)

end Thesis.Transience

end
end

-- Source: Stage7/Power.lean
/-! # Superlinear decay of the expected loss in conformal radius -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Angle Thesis.Chordal
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {g x p C : ℝ} {F : ℝ → ℝ}

theorem penalty (hg : 0 < g) (hg' : g < 2) (hx : x ∈ Ioo (0:ℝ) (1/2))
    (hp : 1 < p) (hp' : p ≤ 2) (hd : p - 1 = (4-g^2)/8)
    (hC : 0 < C) (hb : 1 ≤ C * p * ((p-1) * (1 - (g/2)^2/2))) :
    drift g x * (C * (p * x^(p-1))) +
      (g/2)^2/2 * (C * (p * ((p-1)*x^(p-1-1)))) ≤ -1 := by
  have ht : 1 ≤ x^(p-1-1) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx.1 (by linarith [hx.2])
      (show p-1-1 ≤ 0 by linarith)
  have h := drift_bound hg hg' hx
  have hu := mul_le_mul_of_nonneg_right h
    (show 0 ≤ C*p*x^(p-1-1) from mul_nonneg (mul_nonneg hC.le (by linarith)) (by linarith))
  have hv := one_le_mul_of_one_le_of_one_le hb ht
  have he : x^(p-1) = x * x^(p-1-1) := by
    rw [Real.rpow_sub_one hx.1.ne' (p-1),mul_div_cancel₀ _ hx.1.ne']
  rw [he]
  rw [show -(4-g^2)/8 = -(p-1) by linarith] at hu
  linarith

theorem comparison (hg : 0 < g) (hg' : g < 2) (h : Test g 1 F) (h₀ : F 0 = 1) :
    ∃ p > (1:ℝ), ∃ C > (0:ℝ), ∀ x ∈ Icc (0:ℝ) (1/2), 1 - F x ≤ C*x^p := by
  let p := 1 + (4-g^2)/8
  have hp : 1 < p := by unfold p; nlinarith
  have hp' : p ≤ 2 := by unfold p; nlinarith [sq_nonneg g]
  let d := p * ((p-1) * (1 - (g/2)^2/2))
  have hd : 0 < d := mul_pos (by linarith) (mul_pos (by linarith) (by nlinarith))
  have hr : 0 < (1/2:ℝ)^p := by positivity
  let C := max (1/d) ((1-F (1/2))/(1/2:ℝ)^p)
  have hC : 0 < C := lt_of_lt_of_le (one_div_pos.mpr hd) (le_max_left _ _)
  have hb : 1 ≤ C * p * ((p-1) * (1 - (g/2)^2/2)) := by
    rw [mul_assoc]
    exact (div_le_iff₀ hd).mp (le_max_left _ _)
  have hr' : 1-F (1/2) ≤ C*(1/2:ℝ)^p := (div_le_iff₀ hr).mp (le_max_right _ _)
  let W := fun x : ℝ => F x + C*x^p
  let v := fun x : ℝ => deriv F x + C*(p*x^(p-1))
  have hc : Continuous W := h.cont.add (continuous_const.mul
    (continuous_id.rpow_const fun _ => Or.inr (by linarith)))
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2)) hc.continuousOn
  refine ⟨p,hp,C,hC,fun y hy => ?_⟩
  suffices 1 ≤ W x by linarith [show W x ≤ W y from hmin hy,show W y = F y + C*y^p from rfl]
  by_contra! hn
  have hi : x ∈ Ioo (0:ℝ) (1/2) := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
    · rintro rfl
      simp [W,h₀,Real.zero_rpow (show p ≠ 0 by linarith)] at hn
    · rintro rfl
      unfold W at hn
      linarith
  have hu : x ∈ Ioo (0:ℝ) π := ⟨hi.1,by linarith [hi.2,two_le_pi]⟩
  have hv : ∀ᶠ t in 𝓝 x, HasDerivAt W (v t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    exact (h.d1 _ ht).add ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul C)
  have he : HasDerivAt v (deriv (deriv F) x + C*(p*((p-1)*x^(p-1-1)))) x :=
    (h.d2 _ hu).add (((Real.hasDerivAt_rpow_const (Or.inl hi.1.ne')).const_mul p).const_mul C)
  obtain ⟨h₁,h₂⟩ := curvature (hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2)) hv he
  have hs := penalty hg hg' hi hp hp' (by unfold p; ring) hC hb
  have ht := mul_nonneg (by positivity : 0 ≤ (g/2)^2/2) h₂
  have hf : F x < 1 := (le_add_of_nonneg_right
    (mul_nonneg hC.le (Real.rpow_nonneg hi.1.le p))).trans_lt hn
  unfold v at h₁
  linarith [h.eqn x hu,congrArg (fun z => drift g x * z) h₁]

theorem expected_loss (hg : 0 < g) (hg' : g < 2) :
    ∃ p > (1:ℝ), ∃ C > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) (1/2), 1-both g 1 (arctan r) ≤ C*r^p := by
  obtain ⟨p,hp,C,hC,h⟩ := comparison hg hg' (both_test hg hg') (both_ends hg hg' zero_le_one).1
  refine ⟨p,hp,C,hC,fun r hr => ?_⟩
  have ha := arctan_le_self hr.1.le
  have hb := (arctan_pos.mpr hr.1).le
  exact (h _ ⟨hb,ha.trans hr.2⟩).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb ha (by linarith)) hC.le)

end Thesis.Transience

end
end

-- Source: Stage7/Visit.lean
/-! # An all-time hitting bound from the terminal conformal radius -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Chordal
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {g r : ℝ} {z : ℂ}

def Visits (b : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ t ≥ 0, ‖trace b t - mark r‖ ≤ r/64

theorem pinned_small (hr : 0 < r) (hz : 0 ≤ z.im) (hd : ‖z - mark r‖ ≤ r/64) :
    4 * √‖unmove r z‖ ≤ 1/2 := by
  have h₁ : r ≤ ‖z - conj (mark r)‖ := by
    apply le_trans _ (Complex.im_le_norm _)
    simp [mark,hz]
  have h₂ : ‖unmove r z‖ ≤ 1/64 := by
    rw [unmove,norm_neg,cayley,norm_div,div_le_iff₀ (hr.trans_le h₁)]
    linarith
  nlinarith [Real.sq_sqrt (norm_nonneg (unmove r z))]

theorem small_ratio (h : Simple b) (hr : 0 < r) (hm : Survives b (mark r))
    (hv : Visits b r) :
    (⨅ n : ℕ, cr (segment h hr hm n)) ≤ 1/2 := by
  obtain ⟨t,ht,hd⟩ := hv
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have ht' : unmove r (trace b t) ∈ hull (segment h hr hm n) :=
    Or.inr ⟨t,⟨ht,hn.le⟩,rfl⟩
  have he : BddBelow (range fun n : ℕ => cr (segment h hr hm n)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (cr_unit _).1
  exact (ciInf_le he n).trans ((omitted_bound ht').trans
    (pinned_small hr (h.extends_tip.closed_upper h.cont ht) hd))

theorem visit_bound (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hr : 0 < r) :
    P.real {w | Visits (drive B g w) r} ≤ 2 * (1-both g 1 (arctan r)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,h⟩ := exists_version hB hg hg' hr
  let R := terminal r ((flow C g).chain r)
  have hm : Measurable R := h.system.terminal_meas
  have hu := h.system.terminal_unit hr
  have hi : Integrable R P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [hu] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    exact hw.2
  have he : (∫ w, R w ∂P) = both g 1 (arctan r) := by
    simpa only [Real.rpow_one] using h.system.transform hg hg' hr zero_le_one
  have hle : P.real {w | Visits (drive B g w) r} ≤ P.real {w | 1/2 ≤ 1-R w} := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [h.same,h.system.equation,simple_ae h.driver.law hg hg'] with w hw ho hs
    intro hv
    rw [same_driver hw g] at hv
    have hl := small_ratio hs hr (h.good w) hv
    rw [infimum_eq hr w hs (h.good w) ho] at hl
    exact show (1:ℝ)/2 ≤ 1-R w from by unfold R; linarith
  have hn : 0 ≤ᵐ[P] (fun w => 1-R w) := hu.mono fun _ hw => sub_nonneg.mpr hw.2
  have hd := mul_meas_ge_le_integral_of_nonneg hn ((integrable_const _).sub hi) (1/2)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he] at hd
  linarith

end Thesis.Transience

end
end

-- Source: Stage7/Net.lean
/-! # Summable probabilities along horizontal rows -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {g x y a : ℝ}

def Hit (b : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∃ t ≥ 0, ‖trace b t - ((x:ℂ) + pole y)‖ ≤ y/64

theorem hit_zoom (hb : Simple b) (hx : 0 < x) (hh : Hit b x y) :
    Visits (zoom b x) (y/x) := by
  obtain ⟨t,ht,hh⟩ := hh
  have hp := div_nonneg ht (sq_nonneg x)
  refine ⟨_,hp,?_⟩
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : mark (y/x) = ((x:ℂ) + pole y) / (x:ℂ) := by
    rw [mark,pole,Complex.ofReal_div]
    field_simp
  rw [zoom_trace hb hx hp,mul_div_cancel₀ _ (sq_pos_of_pos hx).ne',he,
    ← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx]
  exact hh.trans_eq (by field_simp)

theorem hit_bound (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hx : 0 < x) (hy : 0 < y) :
    P.real {w | Hit (drive B g w) x y} ≤ 2 * (1-Chordal.both g 1 (arctan (y/x))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply le_trans _ (visit_bound (brownian_rescale hB hx) hg hg' (div_pos hy hx))
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [simple_ae hB hg hg'] with w hw
  intro hh
  rw [rescale_drive]
  exact hit_zoom hw hx hh

theorem row (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (ha : 0 < a) (M j : ℕ) (hj : 0 < j) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ k < count M n, a ≤ node n k →
      ¬ Hit (drive B g w) (node n k) (node n j) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,hp,C,hC,h⟩ := expected_loss hg hg'
  let q := (1/2:ℝ)^p
  have hq : 0 < q := by unfold q; positivity
  have hq' : 2*q < 1 := by
    have he := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) hp
    rw [Real.rpow_one] at he
    unfold q
    linarith
  let S := fun n k => {w | a ≤ node n k ∧ node n j ≤ a/2 ∧
    Hit (drive B g w) (node n k) (node n j)}
  have hs (n k : ℕ) : P.real (S n k) ≤ (2*C*((j:ℝ)/a)^p)*q^n := by
    by_cases hb : a ≤ node n k ∧ node n j ≤ a/2
    · have hx := ha.trans_le hb.1
      have hy : 0 < node n j := mul_pos (by exact_mod_cast hj) (mesh_pos n)
      have hr : node n j / node n k ∈ Ioc (0:ℝ) (1/2) :=
        ⟨div_pos hy hx,(div_le_iff₀ hx).mpr (by linarith [hb.1,hb.2])⟩
      have hu : node n j / node n k ≤ (j:ℝ)/a * mesh n :=
        (div_le_div_of_nonneg_left hy.le ha hb.1).trans_eq (by rw [node,div_mul_eq_mul_div])
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (fun _ hw => hw.2.2))) ((hit_bound hB hg hg' hx hy).trans ?_)
      have hpow : ((j:ℝ)/a * mesh n)^p = ((j:ℝ)/a)^p*q^n := by
        rw [Real.mul_rpow (by positivity) (mesh_pos _).le,mesh,
          ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ),
          Real.rpow_mul_natCast (by norm_num)]
      have hle := (h _ hr).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr.1.le hu (by linarith)) hC.le)
      rw [hpow] at hle
      linarith
    have he : S n k = ∅ := eq_empty_of_forall_notMem fun _ hw => hb ⟨hw.1,hw.2.1⟩
    rw [he,measureReal_empty]
    positivity
  have ht : Tendsto (fun n => node n j) atTop (𝓝 0) := by
    simpa only [node,mesh,mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (j:ℝ))
  filter_upwards [eventual_grid M hq.le hq' hs] with w hw
  filter_upwards [hw,ht.eventually (ge_mem_nhds (half_pos ha))] with n hn hh
  exact fun k hk hx he => hn k hk ⟨hx,hh,he⟩

end Thesis.Transience

end
end

-- Source: Stage7/Cover.lean
/-! # A dyadic covering of a strip above a real interval -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {b : ℝ → ℝ} {z : ℂ} {a y : ℝ} {M N : ℕ}

theorem scale_for_height (hy : 0 < y) (hy' : y < mesh N) :
    ∃ n ≥ N, idx y n ∈ Finset.Icc 256 512 := by
  have hm : mesh N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one
    (by positivity : 0 < y/512) (by linarith) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [pow_succ] at h₁
  change mesh n * (1/2) < y/512 at h₁
  change y/512 ≤ mesh n at h₂
  have hn : N ≤ n := by
    by_contra! hh
    have h : mesh N ≤ mesh n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hh.le
    linarith
  refine ⟨n,hn,Finset.mem_Icc.mpr ⟨Nat.le_floor ?_,?_⟩⟩
  · rw [le_div_iff₀ (mesh_pos n)]
    norm_num
    linarith
  · have h : (idx y n:ℝ) ≤ 512 := by
      apply (Nat.floor_le (div_nonneg hy.le (mesh_pos n).le)).trans
      rw [div_le_iff₀ (mesh_pos n)]
      linarith
    exact_mod_cast h

theorem grid_hit {t : ℝ} {n : ℕ} (ht : 0 ≤ t)
    (he : z = trace b t) (hx : 0 ≤ z.re) (hy : 0 ≤ z.im)
    (hj : 256 ≤ idx z.im n) :
    Hit b (lower z.re n) (lower z.im n) := by
  have hp := mesh_pos n
  have h₁ := lower_le hx n
  have h₂ := lower_le hy n
  have h₃ := upper_gt z.re n
  have h₄ := upper_gt z.im n
  have hm : 256 * mesh n ≤ lower z.im n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp.le
  refine ⟨t,ht,?_⟩
  rw [← he]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,pole,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,add_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂)]
  linarith

def ClearRow (b : ℝ → ℝ) (a : ℝ) (M n j : ℕ) :=
  ∀ k < count M n, a ≤ node n k → ¬ Hit b (node n k) (node n j)

theorem strip_clear (h : Simple b) (ha : 0 < a)
    (hh : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc 256 512, ClearRow b a M n j) :
    ∃ δ > 0, ∀ t ≥ 0, (trace b t).re ∈ Icc (2*a) (M:ℝ) → δ ≤ (trace b t).im := by
  have hl : Tendsto mesh atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (hl.eventually (gt_mem_nhds ha)))
  refine ⟨mesh N,mesh_pos N,fun t ht hx => ?_⟩
  have ht' : 0 < t := ht.lt_of_ne (by
    rintro rfl
    rw [h.toGenerated.zero,Complex.zero_re] at hx
    linarith [hx.1])
  have hy : 0 < (trace b t).im := h.interior _ ht'
  by_contra! he
  obtain ⟨n,hn,hj⟩ := scale_for_height hy he
  have hx' : 0 ≤ (trace b t).re := by linarith [hx.1]
  have hlow : a ≤ lower (trace b t).re n :=
    by linarith [upper_gt (trace b t).re n,hx.1, (hN n hn).2]
  exact (hN n hn).1 _ hj _ (idx_lt ⟨hx',hx.2⟩ n) hlow
    (grid_hit ht rfl hx' hy.le (Finset.mem_Icc.mp hj).1)

end Thesis.Transience

end
end

-- Source: Stage7/Shore.lean
/-! # Uniform clearance from every compact boundary interval away from zero -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g : ℝ} {b : ℝ → ℝ}

def RightClear (b : ℝ → ℝ) :=
  ∀ ε > 0, ∀ M : ℕ, ∃ δ > 0, ∀ t ≥ 0,
    (trace b t).re ∈ Icc ε (M:ℝ) → δ ≤ (trace b t).im

theorem right_clear (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, RightClear (drive B g w) := by
  have h (l M : ℕ) : ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc 256 512,
      ClearRow (drive B g w) (Angle.layer l) M n j := by
    have he : ∀ᵐ w ∂P, ∀ j : ℕ, j ∈ Finset.Icc 256 512 →
        ∀ᶠ n in atTop, ClearRow (drive B g w) (Angle.layer l) M n j := by
      apply ae_all_iff.mpr
      intro j
      by_cases hj : j ∈ Finset.Icc 256 512
      · have hp := (Finset.mem_Icc.mp hj).1
        exact (row hB hg hg' (layer_pos l) M j (by omega)).mono fun _ hw _ => hw
      exact Eventually.of_forall fun _ hj' => (hj hj').elim
    filter_upwards [he] with w hw
    exact (eventually_all_finset _).mpr hw
  filter_upwards [simple_ae hB hg hg',ae_all_iff.mpr fun l => ae_all_iff.mpr (h l)] with w hw he
  intro ε hε M
  obtain ⟨l,hl⟩ := exists_ix _ (half_pos hε)
  obtain ⟨δ,hδ,hh⟩ := strip_clear hw (layer_pos l) (he l M)
  exact ⟨δ,hδ,fun t ht hx => hh _ ht ⟨by linarith [hx.1],hx.2⟩⟩

def Shore (b : ℝ → ℝ) :=
  ∀ ε > 0, ∀ M : ℕ, ∃ δ > 0, ∀ t ≥ 0, |(trace b t).re| ≤ M →
    (trace b t).im < δ → |(trace b t).re| < ε

theorem shore_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Shore (drive B g w) := by
  filter_upwards [simple_ae hB hg hg',right_clear hB hg hg',right_clear hB.neg hg hg']
    with w hs hp hn
  rw [neg_drive] at hn
  intro ε hε M
  obtain ⟨a,ha,ha'⟩ := hp ε hε M
  obtain ⟨d,hd,hd'⟩ := hn ε hε M
  refine ⟨min a d,lt_min ha hd,fun t ht hx hy => ?_⟩
  rw [abs_le] at hx
  rw [lt_min_iff] at hy
  rw [abs_lt]
  constructor
  · by_contra! h
    specialize hd' t ht
    rw [flip_trace hs ht,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,
      neg_neg] at hd'
    exact hy.2.not_ge (hd' ⟨by linarith,by linarith [hx.1]⟩)
  · exact lt_of_not_ge fun h => hy.1.not_ge (ha' _ ht ⟨h,hx.2⟩)

theorem boundary_gap (h : Shore b) {x : ℝ} (hx : x ≠ 0) :
    ∃ δ > 0, ∀ t ≥ 0, δ ≤ ‖trace b t - (x:ℂ)‖ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*|x|)
  have he := half_pos (abs_pos.mpr hx)
  obtain ⟨δ,hδ,h'⟩ := h _ he M
  refine ⟨min δ (|x|/2),lt_min hδ he,fun t ht => ?_⟩
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hn
  have hi := (Complex.im_le_norm _).trans_lt h₁
  have hr := (Complex.abs_re_le_norm _).trans_lt h₂
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  have hm : |(trace b t).re| ≤ M :=
    by linarith [abs_sub_abs_le_abs_sub (trace b t).re x]
  have hv := h' _ ht hm hi
  linarith [abs_sub_abs_le_abs_sub x (trace b t).re,abs_sub_comm (trace b t).re x]

end Thesis.Transience

end
end

-- Source: Stage7/Bound.lean
/-! # A finite-horizon bound independent of the starting height -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {b : ℝ → ℝ} {z : ℂ} {T : ℝ}

theorem slow_outside {x y : ℝ} (hx : 1 ≤ |x|) :
    |2*x/(x^2+y^2)| ≤ 2 := by
  have hh : 0 < x^2 + y^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero
      (abs_pos.mp (one_pos.trans_le hx))) (sq_nonneg _)
  rw [abs_div,abs_of_pos hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ hh]
  nlinarith [sq_abs x,sq_nonneg y]

theorem finite_bound (hb : Continuous b) (hT : 0 ≤ T) :
    ∃ M : ℕ, ∀ z ∈ Domain b T, ‖z‖ ≤ 1 → |offset b z T| ≤ M := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn : ContinuousOn b (Icc 0 T))
  have hm (s) (hs : s ∈ Icc 0 T) : |b s| ≤ B := by simpa using hB s hs
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hm _ (left_mem_Icc.mpr hT))
  obtain ⟨M,hM⟩ := exists_nat_gt (2*B+1+2*T)
  refine ⟨M,fun z hz hu => ?_⟩
  have hd := solved hz hb
  obtain ⟨n,hn⟩ := hz
  let S := Icc 0 T ∩ {s | |(sol n b z s).re| ≤ B+1}
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (sol_cont _ hb _).re.abs continuous_const)
  have hz : z ∈ Domain b T := ⟨n,hn⟩
  have he (s) (hs : s ∈ Icc 0 T) : s ∈ S ↔ |(G b s z).re| ≤ B+1 := by
    rw [hn.eq_sol hb hs]
    exact and_iff_right hs
  have h0 := left_mem_Icc.mpr hT
  have hs : 0 ∈ S := (he 0 h0).mpr (by
    rw [G_zero,id_eq]
    linarith [Complex.abs_re_le_norm z])
  obtain ⟨l,hl,hl'⟩ := hc.exists_isGreatest ⟨0,hs⟩
  have ha := (he _ hl.1).mp hl
  have h₁ := hm T (right_mem_Icc.mpr hT)
  apply (abs_sub _ _).trans
  rcases hl.1.2.eq_or_lt with h|h
  · rw [h] at ha
    linarith
  have ht : ContinuousOn (fun s => (G b s z).re) (Icc l T) :=
    hd.cont.re.mono (Icc_subset_Icc_left hl.1.1)
  obtain ⟨s,hss,hv⟩ := exists_hasDerivAt_eq_slope _ _ h ht
    (fun s h' => along_deriv hb hz ⟨hl.1.1.trans_lt h'.1,h'.2⟩)
  have hh : s ∈ Icc 0 T := ⟨hl.1.1.trans hss.1.le,hss.2.le⟩
  have hlb : B+1 < |(G b s z).re| :=
    lt_of_not_ge fun h' => hss.1.not_ge (hl' ((he s hh).mpr h'))
  have ho : 1 ≤ |offset b z s| :=
    by unfold offset; linarith [hm s hh,abs_sub_abs_le_abs_sub (G b s z).re (b s)]
  have hs' := slow_outside (y := (G b s z).im) ho
  rw [hv,abs_div,abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)] at hs'
  linarith [abs_sub_abs_le_abs_sub (G b T z).re (G b l z).re,hl.1.1]

end Thesis.Transience

end
end

-- Source: Stage7/Restart.lean
/-! # Images of late tips that approach the starting point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {b : ℝ → ℝ} {t s : ℝ} {z : ℂ}

theorem restart_value (h : Simple b) (hs : 0 ≤ s) (ht : s < t)
    (hf : Simple (fresh b s)) :
    G b s (trace b t) = (b s:ℂ) + trace (fresh b s) (t-s) := by
  have hm := (open_domain h.cont s).mem_nhds (h.later s hs t ht).2
  have hc := (holomorphic h.cont hs).continuousOn.continuousAt hm
  exact tendsto_nhds_unique (hc.tendsto.comp (h.extends_tip.limit (hs.trans ht.le)))
    (pull_limit h.toGenerated ⟨hs,ht.le⟩ hf.toGenerated)

theorem height_bound (hb : Continuous b) (hs : 0 ≤ s) (hz : z ∈ surviving b s) :
    (G b s z).im ≤ ‖z‖ := by
  have h := decreasing_height hb hz.2 (le_of_lt hz.1) (left_mem_Icc.mpr hs)
    (right_mem_Icc.mpr hs)
  rw [G_zero,id_eq] at h
  exact h.trans (Complex.im_le_norm _)

theorem restart_small (h : Simple b) (hs : 0 ≤ s) (hf : Simple (fresh b s))
    (hc : Shore (fresh b s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t > s, ‖trace b t‖ < δ → |offset b (trace b t) s| < ε := by
  obtain ⟨M,hM⟩ := finite_bound h.cont hs
  obtain ⟨d,hd,hh⟩ := hc _ hε M
  refine ⟨min d 1,lt_min hd one_pos,fun t ht he => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have hz := h.later s hs t ht
  have hl := (height_bound h.cont hs hz).trans_lt h₁
  have hq := hM _ hz.2 h₂.le
  rw [restart_value h hs ht hf,Complex.add_im,Complex.ofReal_im,zero_add] at hl
  rw [offset,restart_value h hs ht hf,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left] at hq ⊢
  exact hh _ (sub_pos.mpr ht).le hq hl

theorem wide_if_small (h : Simple b) (hc : Cones b) {a d : ℝ} (ha : 0 < a) (had : a < d) :
    ∃ δ > 0, ∀ z ∈ surviving b d, ‖z‖ < δ →
      ∀ s ∈ Icc a d, |(G b s z).im| < |offset b z s| := by
  have hpath := h.toGenerated.path.mono (show Icc a d ⊆ Ici 0 from
    fun _ hs => ha.le.trans hs.1)
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr had.le) hpath.norm
  have hp : 0 < ‖trace b u‖ := lt_of_lt_of_le (h.interior _ (ha.trans_le hu.1))
    (Complex.im_le_norm _)
  obtain ⟨M,hM⟩ := exists_nat_gt (max d (1:ℝ))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hM
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc M _ (half_pos hp))
  refine ⟨min δ (‖trace b u‖/2),lt_min hδ (half_pos hp),fun z hz he s hs => ?_⟩
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  have hs₀ := ha.le.trans hs.1
  have hv : z ∈ surviving b s := ⟨hz.1,earlier hz.2 hs.2⟩
  have hi := forward_upper h.cont hs₀ hv
  rw [abs_of_pos hi]
  by_contra! hn
  have ht : dist (trace b s) (target b s (offset b z s) (G b s z).im) < ‖trace b u‖/2 :=
    hh ⟨hi,(height_bound h.cont hs₀ hv).trans_lt he₁⟩ _ ⟨hs₀,hs.2.trans h₁.le⟩ _
      (hn.trans (le_mul_of_one_le_left hi.le h₂.le))
  rw [target_G h.cont hs₀ hv] at ht
  have hd := dist_triangle (trace b s) z 0
  rw [dist_zero_right,dist_zero_right] at hd
  linarith [show ‖trace b u‖ ≤ ‖trace b s‖ from hmin hs]

end Thesis.Transience

end
end

-- Source: Stage7/Origin.lean
/-! # A positive distance from the starting point after any positive time -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {g : ℝ}

def Separated (b : ℝ → ℝ) : Prop :=
  ∀ T > 0, ∃ δ > 0, ∀ t ≥ T, δ ≤ ‖trace b t‖

theorem separation (h : Simple b) (hc : Cones b)
    (hf : ∀ q : ℚ, 0 ≤ (q:ℝ) → Simple (fresh b q) ∧ Shore (fresh b q)) :
    Separated b := by
  intro T hT
  obtain ⟨a,d,ha,had,hd⟩ : ∃ a d, 0 < a ∧ a < d ∧ d < T :=
    ⟨T/4,T/2,by linarith,by linarith,by linarith⟩
  obtain ⟨δ,hδ,hh⟩ := wide_if_small h hc ha had
  by_contra! hn
  have he (y : ℝ) : ∃ t, T ≤ t ∧ (0 < y → ‖trace b t‖ < y) := by
    by_cases hy : 0 < y
    · obtain ⟨t,ht,ht'⟩ := hn _ hy
      exact ⟨t,ht,fun _ => ht'⟩
    exact ⟨T,le_rfl,fun h' => (hy h').elim⟩
  choose t ht ht' using he
  let Z := fun y => trace b (t y)
  have hs : ∀ᶠ y in 𝓝[>] (0:ℝ), Z y ∈ Domain b d ∧
      ∀ s ∈ Icc a d, |(G b s (Z y)).im| < |offset b (Z y) s| := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with y hy hy'
    have hz := h.later d (ha.trans had).le _ (hd.trans_le (ht y))
    exact ⟨hz.2,hh _ hz ((ht' y hy).trans hy')⟩
  refine cannot_follow h.cont ha.le le_rfl had hs ?_
  intro q hq
  have hq₀ := (ha.trans hq.1).le
  obtain ⟨hs,hc'⟩ := hf q hq₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u,hu,hu'⟩ := restart_small h hq₀ hs hc' hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with y hy hy'
  rw [Real.dist_eq]
  exact hu' _ ((hq.2.trans hd).trans_le (ht y)) ((ht' y hy).trans hy')

theorem separated_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Separated (drive B g w) := by
  have hr := rational_restarts hB g (F := fun u => Simple u ∧ Shore u)
    (fun _ h => (simple_ae h hg hg').and (shore_ae h hg hg'))
  filter_upwards [simple_ae hB hg hg',cones_ae hB hg hg',hr] with w hs hc hf
  exact separation hs hc hf

end Thesis.Transience

end
end

-- Source: Stage7/Law.lean
/-! # Brownian law on continuous paths and equality at every scale -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

abbrev Paths := C(ℝ≥0,ℝ)
def coord (t : ℝ≥0) (x : Paths) := x t

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B A : ℝ≥0 → Ω → ℝ}

def sample (h : Driver P B) (w : Ω) : Paths := ⟨fun t => B t w,h.paths w⟩

theorem sample_meas (h : Driver P B) : Measurable (sample h) :=
  ContinuousMap.measurable_iff_eval.mpr h.meas

theorem coord_brownian (h : Driver P B) : IsBrownianReal coord (P.map (sample h)) := by
  refine ⟨⟨fun I => ?_⟩,Eventually.of_forall fun x => x.continuous⟩
  have hm : Measurable (fun x : Paths => I.restrict (fun t => coord t x)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
  refine ⟨hm.aemeasurable,?_⟩
  rw [Measure.map_map hm (sample_meas h)]
  exact (h.law.hasLaw I).map_eq

def observations (x : Paths) : ℝ≥0 → ℝ := fun t => x t

theorem observations_meas : Measurable observations :=
  Measurable.of_eval fun t => ContinuousMap.measurable_eval t

theorem observation_law (h : Driver P B) :
    IsProjectiveLimit ((P.map (sample h)).map observations) BrownianReal.projectiveFamily := by
  intro I
  rw [Measure.map_map (Finset.measurable_restrict _) observations_meas]
  exact ((coord_brownian h).hasLaw I).map_eq

theorem same_law (h : Driver P B) (h' : Driver P A) :
    P.map (sample h) = P.map (sample h') := by
  have he := (observation_law h).unique (observation_law h')
  have heq : (inferInstance : MeasurableSpace Paths) =
      MeasurableSpace.comap observations inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    exact (MeasurableSpace.comap_process_pi coord).symm
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet[MeasurableSpace.comap observations inferInstance] s := heq ▸ hs
  obtain ⟨u,hu,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply observations_meas hu,← Measure.map_apply observations_meas hu,he]

theorem scaled_driver (h : Driver P B) {a : ℝ} (ha : 0 < a) :
    Driver P (rescale B a) := by
  refine ⟨fun t => measurable_const.mul (h.meas _),brownian_rescale h.law ha,fun w => ?_,?_⟩
  · exact continuous_const.mul ((h.paths w).comp (continuous_const.mul continuous_id))
  intro w
  simp [rescale,h.starts]

theorem coord_drive (h : Driver P B) (g : ℝ) (w : Ω) :
    drive coord g (sample h w) = drive B g w := rfl

end Thesis.Transience

end
end

-- Source: Stage7/Tail.lean
/-! # The probability of a late approach to zero -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {g : ℝ} {μ : Measure Paths}

def small (n : ℕ) : Set C(ℝ≥0,ℂ) :=
  {η | ∃ t : ℝ, 1 ≤ t ∧ ‖η t.toNNReal‖ < Angle.layer n}

theorem small_open (n : ℕ) : IsOpen (small n) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro η ⟨t,ht,he⟩
  have hc : Continuous (fun γ : C(ℝ≥0,ℂ) => ‖γ t.toNNReal‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with γ hγ
  exact ⟨t,ht,hγ⟩

theorem small_anti : Antitone small := by
  rintro m n h f ⟨t,ht,he⟩
  refine ⟨t,ht,he.trans_le ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast add_le_add_left h 1)

def Late (b : ℝ → ℝ) (n : ℕ) := ∃ t ≥ 1, ‖trace b t‖ < Angle.layer n

theorem late_events (hB : IsBrownianReal coord μ) (hg : 0 < g) (hg' : g < 2) :
    ∃ S : ℕ → Set Paths, (∀ n, MeasurableSet (S n)) ∧
      (∀ᵐ x ∂μ, ∀ n, x ∈ S n ↔ Late (drive coord g x) n) ∧
      Tendsto (fun n => μ (S n)) atTop (𝓝 0) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨η,hm,-,he⟩ := random_trace hB (sq_pos_of_pos hg) (by nlinarith)
  rw [Real.sqrt_sq hg.le] at he
  let S := fun n => η ⁻¹' small n
  have hS (n) : MeasurableSet (S n) := (small_open n).measurableSet.preimage hm
  have ha : Antitone S := fun _ _ h => preimage_mono (small_anti h)
  have hv : ∀ᵐ x ∂μ, ∀ n, x ∈ S n ↔ Late (drive coord g x) n := by
    filter_upwards [he] with x hx n
    change (∃ t : ℝ, 1 ≤ t ∧ ‖η x t.toNNReal‖ < Angle.layer n) ↔ _
    unfold Late
    apply exists_congr
    intro t
    refine and_congr_right fun ht => ?_
    rw [hx.2,Real.coe_toNNReal _ (zero_le_one.trans ht)]
  refine ⟨S,hS,hv,?_⟩
  have hz : μ (⋂ n, S n) = 0 := by
    apply measure_mono_null (t := {x | ¬((∀ n, x ∈ S n ↔ Late (drive coord g x) n) ∧
      Separated (drive coord g x))}) _ (ae_iff.mp (hv.and (separated_ae hB hg hg')))
    intro x hx
    rintro ⟨hq,hs⟩
    obtain ⟨δ,hδ,hh⟩ := hs 1 one_pos
    obtain ⟨n,hn⟩ := exists_ix δ hδ
    obtain ⟨t,ht,ht'⟩ := (hq n).mp (mem_iInter.mp hx n)
    exact (ht'.trans hn).not_ge (hh _ ht)
  rw [← hz]
  exact tendsto_measure_iInter_atTop (fun n => (hS n).nullMeasurableSet) ha
    ⟨0,measure_ne_top _ _⟩

end Thesis.Transience

end
end

-- Source: Stage7/Escape.lean
/-! # Escape to infinity for Brownian chordal Loewner traces -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a R κ : ℝ} {b : ℝ → ℝ}

def Returns (b : ℝ → ℝ) (R T : ℝ) : Prop := ∃ t ≥ T, ‖trace b t‖ < R

theorem late_zoom (h : Simple b) (ha : 0 < a) (n : ℕ) :
    Late (zoom b a) n ↔ Returns b (Angle.layer n * a) (a^2) := by
  have he (t : ℝ) (ht : 1 ≤ t) :
      ‖trace (zoom b a) t‖ < Angle.layer n ↔ ‖trace b (a^2*t)‖ < Angle.layer n * a := by
    rw [zoom_trace h ha (zero_le_one.trans ht),norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha,div_lt_iff₀ ha]
  constructor
  · rintro ⟨t,ht,hh⟩
    exact ⟨_,le_mul_of_one_le_right (sq_nonneg a) ht,(he _ ht).mp hh⟩
  rintro ⟨t,ht,hh⟩
  have hp := sq_pos_of_pos ha
  have hv := (one_le_div hp).mpr ht
  exact ⟨_,hv,(he _ hv).mpr (by rwa [mul_div_cancel₀ _ hp.ne'])⟩

theorem late_probability (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hR : 0 < R) :
    Tendsto (fun T => P {w | Returns (drive B g w) R T}) atTop (𝓝 0) := by
  obtain ⟨C,hc,hs⟩ := continuous_version hB
  let μ := P.map (sample hc)
  obtain ⟨S,hS,hv,hl⟩ := late_events (coord_brownian hc) hg hg'
  have hf := simple_ae hB hg hg'
  have he (n : ℕ) :
      P {w | Returns (drive B g w) R ((R / Angle.layer n)^2)} = μ (S n) := by
    let a := R / Angle.layer n
    have ha := div_pos hR (layer_pos n)
    have hd := scaled_driver hc ha
    have hlaw : μ = P.map (sample hd) := same_law hc hd
    have he' := hv
    rw [show P.map (sample hc) = _ from hlaw] at he'
    rw [hlaw,Measure.map_apply (sample_meas hd) (hS n)]
    apply measure_congr
    filter_upwards [hs,hf,ae_of_ae_map (sample_meas hd).aemeasurable he'] with w hw hs' hh
    change Returns (drive B g w) R (a^2) ↔ sample hd w ∈ S n
    rw [hh n,coord_drive,rescale_drive,← same_driver hw g]
    rw [late_zoom hs' ha n,mul_div_cancel₀ _ (layer_pos n).ne']
  apply tendsto_order.mpr
  constructor
  · exact fun x hx => (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ x) hx).elim
  intro x hx
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hx)).exists
  filter_upwards [eventually_ge_atTop ((R / Angle.layer n)^2)] with T hT
  refine lt_of_le_of_lt (measure_mono ?_) ((he n).trans_lt hn)
  rintro w ⟨t,ht,ht'⟩
  exact ⟨t,hT.trans ht,ht'⟩

theorem disk_exit (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hR : 0 < R) :
    ∀ᵐ w ∂P, ∀ᶠ t in atTop, R ≤ ‖trace (drive B g w) t‖ := by
  apply ae_iff.mpr
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (late_probability hB hg hg' hR) (Eventually.of_forall fun T => measure_mono ?_)) bot_le
  intro w hw
  by_contra hn
  exact hw (eventually_atTop.mpr ⟨T,fun t ht => le_of_not_gt fun he => hn ⟨t,ht,he⟩⟩)

theorem escapes_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Escapes (drive B g w) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    disk_exit hB hg hg' (show 0 < (n:ℝ)+1 by positivity)] with w hw
  refine tendsto_atTop.mpr fun x => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact (hw n).mono fun _ ht => (hn.le.trans (le_add_of_nonneg_right zero_le_one)).trans ht

theorem transience (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4) :
    ∀ᵐ w ∂P, Tendsto (fun t => ‖trace (drive B (√κ) w) t‖) atTop atTop :=
  escapes_ae hB (sqrt_pos_of_pos hk) (by nlinarith [sq_sqrt hk.le])

end Thesis.Transience

end
end

-- Source: Stage7/Extension.lean
/-! # Extending a periodic logarithm across a simple closed curve -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {p L : unitInterval → ℂ} {a : ℂ}

theorem same_parameter (hc : p 0 = p 1) (hi : InjOn p (Iio 1)) (hl : L 0 = L 1)
    {s t : unitInterval} (h : p s = p t) : L s = L t := by
  have h₀ : (0:unitInterval) ∈ Iio 1 := zero_lt_one
  rcases (show s ≤ 1 from le_top).eq_or_lt with hs|hs <;>
    rcases (show t ≤ 1 from le_top).eq_or_lt with ht|ht
  · rw [hs,ht]
  · rw [hs,← hl]
    exact congrArg L (hi h₀ ht (hc.trans (hs ▸ h)))
  · rw [ht,← hl]
    exact congrArg L (hi hs h₀ ((show p s = p 1 by rwa [← ht]).trans hc.symm))
  exact congrArg L (hi hs ht h)

theorem log_extension (hp : Continuous p) (hc : p 0 = p 1) (hi : InjOn p (Iio 1))
    (h : Lift fun t => p t - a) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, f z ≠ 0) ∧ ∀ z ∈ range p, f z = z-a := by
  obtain ⟨L,hL,hl,he⟩ := h
  choose u hu using fun z : range p => z.2
  let v := L ∘ u
  have hv : v ∘ rangeFactorization p = L := by
    funext t
    exact same_parameter hc hi hl (hu (rangeFactorization p t))
  have hq := Topology.IsQuotientMap.of_surjective_continuous
    rangeFactorization_surjective hp.rangeFactorization
  have hcont : Continuous v := hq.continuous_iff.mpr (by rw [hv]; exact hL)
  have hcl := (isCompact_range hp).isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨f,hf⟩ := ContinuousMap.exists_extension' hcl
    (⟨fun z => (v z).re,hcont.re⟩ : C(range p,ℝ))
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' hcl
    (⟨fun z => (v z).im,hcont.im⟩ : C(range p,ℝ))
  refine ⟨fun z => Complex.exp ((f z:ℂ)+g z*Complex.I),by fun_prop,
    fun z => Complex.exp_ne_zero _,?_⟩
  intro z hz
  have hr : f z = (v ⟨z,hz⟩).re := congrFun hf ⟨z,hz⟩
  have hm : g z = (v ⟨z,hz⟩).im := congrFun hg ⟨z,hz⟩
  dsimp only
  rw [hr,hm,Complex.re_add_im]
  exact (he (u ⟨z,hz⟩)).trans (congrArg (· - a) (hu ⟨z,hz⟩))

/-- In a bounded component the identity on its frontier cannot be extended
to a continuous map missing the marked value. -/
theorem bounded_obstruction (hp : Continuous p) (hc : p 0 = p 1) (hi : InjOn p (Iio 1))
    (ha : a ∉ range p) (hb : Bornology.IsBounded (connectedComponentIn (range p)ᶜ a)) :
    ¬ Lift (fun t => p t - a) := by
  classical
  intro h
  obtain ⟨f,hf,hn,he⟩ := log_extension hp hc hi h
  let U := connectedComponentIn (range p)ᶜ a
  have ho : IsOpen U := (isCompact_range hp).isClosed.isOpen_compl.connectedComponentIn
  have h₀ : a ∈ U := mem_connectedComponentIn ha
  have hsub : U ⊆ (range p)ᶜ := connectedComponentIn_subset _ _
  have hfr : ∀ z ∈ frontier U, f z = (fun w => w-a) z := by
    rw [ho.frontier_eq]
    rintro z ⟨hz,hz'⟩
    apply he z
    by_contra hu
    have hconn : IsPreconnected (insert z U) := isPreconnected_connectedComponentIn.subset_closure
      (subset_insert _ _) (insert_subset hz subset_closure)
    exact hz' (hconn.subset_connectedComponentIn (F := (range p)ᶜ) (mem_insert_of_mem z h₀)
      (insert_subset hu hsub) (mem_insert _ _))
  let H := U.piecewise f (fun z => z-a)
  have hh : Continuous H := hf.piecewise hfr (continuous_id.sub continuous_const)
  have hm (z) : H z ≠ 0 := by
    by_cases hz : z ∈ U
    · rw [show H z = f z from piecewise_eq_of_mem _ _ _ hz]
      exact hn _
    rw [show H z = z-a from piecewise_eq_of_notMem _ _ _ hz]
    exact sub_ne_zero.mpr (fun he => hz (he.symm ▸ h₀))
  obtain ⟨R,hR⟩ := hb.subset_ball a
  have hr : 0 < R := by simpa using mem_ball.mp (hR h₀)
  have hne : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine no_filling (F := fun z => H (a+(R:ℂ)*z) / (R:ℂ))
    ((hh.comp (by fun_prop)).div_const _) (fun z => div_ne_zero (hm _) hne) ?_
  intro z hz
  have hu : a+(R:ℂ)*z ∉ U := by
    intro he
    have ht := mem_ball.mp (hR he)
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,hz,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr] at ht
    exact ht.false
  rw [show H (a+(R:ℂ)*z) = a+(R:ℂ)*z-a from piecewise_eq_of_notMem _ _ _ hu,
    add_sub_cancel_left,mul_div_cancel_left₀ _ hne]

end Thesis.Transience

end
end

-- Source: Stage7/Interior.lean
/-! # Nonzero winding characterizes the bounded side of a simple closed curve -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {p q : unitInterval → ℂ} {a : ℂ}

theorem perturb (hp : Continuous p) (hq : Continuous q) (h₁ : p 0 = p 1)
    (h₂ : q 0 = q 1) (he : ∀ t, ‖q t - p t‖ < ‖p t‖) : Lift p ↔ Lift q := by
  have hn (t) : p t ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (he t))
  let v := fun t => q t / p t
  have hv : Continuous v := hq.div hp hn
  have hl (t) : v t ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,show v t - 1 = (q t - p t)/p t by
      rw [sub_div,div_self (hn t)],norm_div,div_lt_one (norm_pos_iff.mpr (hn t))]
    exact he t
  apply lift_change (hv.clog hl) (by simp [v,h₁,h₂])
  intro t
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (hl _))]
  exact mul_div_cancel₀ _ (hn t)

theorem lift_near (hp : Continuous p) (hc : p 0 = p 1) (ha : a ∉ range p) :
    ∀ᶠ z in 𝓝 a, Lift (fun t => p t - a) ↔ Lift (fun t => p t - z) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp
    ((isCompact_range hp).isClosed.isOpen_compl.mem_nhds ha)
  filter_upwards [ball_mem_nhds a hδ] with z hz
  refine perturb (hp.sub continuous_const) (hp.sub continuous_const) (by rw [hc]) (by rw [hc]) ?_
  intro t
  rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm]
  apply (mem_ball.mp hz).trans_le
  exact le_of_not_gt fun he => hh (mem_ball.mpr (by rwa [dist_eq_norm])) (mem_range_self t)

theorem lift_far (hp : Continuous p) (hc : p 0 = p 1) (hh : ∀ t, ‖p t‖ < ‖a‖) :
    Lift (fun t => p t - a) := by
  have hn := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hh 0))
  apply (perturb (p := fun _ => -a) continuous_const (hp.sub continuous_const)
    rfl (by simp [hc]) (fun t => by simpa using hh t)).mp
  exact ⟨fun _ => Complex.log (-a),continuous_const,rfl,fun _ => Complex.exp_log (neg_ne_zero.mpr hn)⟩

def Inside (p : unitInterval → ℂ) (a : ℂ) :=
  a ∉ range p ∧ Bornology.IsBounded (connectedComponentIn (range p)ᶜ a)

theorem winding_inside (hp : Continuous p) (hc : p 0 = p 1) (ha : a ∉ range p)
    (h : ¬ Lift (fun t => p t - a)) : Inside p a := by
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨ha,isBounded_iff_forall_norm_le.mpr ⟨R,fun z hz => ?_⟩⟩
  by_contra! hn
  have he : Lift (fun t => p t - a) ↔ Lift (fun t => p t - z) := by
    refine isPreconnected_connectedComponentIn.induction₂
      (fun x y => Lift (fun t => p t - x) ↔ Lift (fun t => p t - y)) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_connectedComponentIn ha) hz
    exact fun _ hx => (lift_near hp hc (connectedComponentIn_subset _ _ hx)).filter_mono
      nhdsWithin_le_nhds
  exact h (he.mpr (lift_far hp hc (fun t => (hR _ (mem_univ t)).trans_lt hn)))

theorem jordan_winding (hp : Continuous p) (hc : p 0 = p 1) (hi : InjOn p (Iio 1))
    (ha : a ∉ range p) : (¬ Lift (fun t => p t - a)) ↔ Inside p a :=
  ⟨winding_inside hp hc ha,fun h => bounded_obstruction hp hc hi ha h.2⟩

end Thesis.Transience

end
end

-- Source: Stage7/Enclosure.lean
/-! # The bounded Jordan interior at i in the original coordinates -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {c : Loop} {z w : ℂ}

/-- The path is simple apart from its two endpoints and avoids the Cayley pole. -/
def Jordan (c : Loop) := InjOn c.path (Iio 1) ∧ ∀ t, c.path t ≠ 1

/-- The component of i in the plane minus the original loop is bounded. -/
def Surrounds (c : Loop) := Inside (original ∘ c.path) Complex.I

theorem original_inj (hz : z ≠ 1) (hw : w ≠ 1) (he : original z = original w) : z = w := by
  have h := (div_eq_div_iff (sub_ne_zero.mpr hz.symm) (sub_ne_zero.mpr hw.symm)).mp he
  rw [mul_assoc,mul_assoc] at h
  replace h := mul_left_cancel₀ Complex.I_ne_zero h
  linear_combination h / 2

theorem one_sub_slit (hz : z ≠ 1) (hn : ‖z‖ ≤ 1) : 1-z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  by_cases hi : z.im = 0
  · exact .inl (sub_pos.mpr (((Complex.re_le_norm _).trans hn).lt_of_ne
      (fun he => hz (Complex.ext he hi))))
  exact .inr (sub_ne_zero.mpr (Ne.symm hi))

theorem original_lift (h : Jordan c) :
    Lift c.path ↔ Lift (fun t => original (c.path t) - Complex.I) := by
  have hs (t) := one_sub_slit (h.2 t) (c.trace.2.2 _ (show c.path t ∈ hull c.trace by
    rw [← c.image]; exact mem_range_self _))
  let L := fun t => Complex.log (2*Complex.I) - Complex.log (1-c.path t)
  have hc : Continuous L := continuous_const.sub
    ((continuous_const.sub c.continuous).clog hs)
  apply lift_change hc (by simp [L,c.closed])
  intro t
  have hn := Complex.slitPlane_ne_zero (hs t)
  unfold L
  rw [Complex.exp_sub,Complex.exp_log (by simp : (2:ℂ)*Complex.I ≠ 0),
    Complex.exp_log hn,original]
  field_simp
  ring

theorem surrounds_iff (h : Jordan c) : Surrounds c ↔ Winds c := by
  have hc : Continuous (original ∘ c.path) :=
    (continuous_const.mul (continuous_const.add c.continuous)).div
      (continuous_const.sub c.continuous) (fun t => sub_ne_zero.mpr (h.2 t).symm)
  have hi : InjOn (original ∘ c.path) (Iio 1) := fun s hs t ht he =>
    h.1 hs ht (original_inj (h.2 s) (h.2 t) he)
  have hm : Complex.I ∉ range (original ∘ c.path) := by
    rintro ⟨t,he⟩
    exact c.away t (original_inj (h.2 t) zero_ne_one (he.trans at_zero.symm))
  exact ((not_congr (original_lift h)).trans
    (jordan_winding hc (by simp [c.closed]) hi hm)).symm

end Thesis.Transience

end
end

-- Source: Stage7/Jordan.lean
/-! # The chord and its closing interval form a simple loop -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {b : ℝ → ℝ} {r : ℝ}

theorem walk_injective (h : Marked b r) : InjOn (walk b r) (Iio 1) := by
  have aux (s t : unitInterval) (hst : s < t) (ht : t < 1) :
      walk b r s ≠ walk b r t := by
    have hl : (s:ℝ) < (t:ℝ) := hst
    have ht' : (t:ℝ) < 1 := ht
    intro he
    by_cases huv : 2*(t:ℝ) < 1
    · let u : unitInterval := ⟨2*(s:ℝ),by constructor <;> linarith [s.2.1]⟩
      let v : unitInterval := ⟨2*(t:ℝ),by constructor <;> linarith [t.2.1]⟩
      have hh := chord_injective h (show chord b r u = chord b r v from he)
      have hh' : 2*(s:ℝ) = 2*(t:ℝ) := congrArg Subtype.val hh
      linarith
    rw [walk,walk,joinPath,joinPath,ite_eq_right huv] at he
    by_cases hs : 2*(s:ℝ) < 1
    · rw [ite_eq_left hs] at he
      exact pin_ne h (ne_of_gt (mul_lt_of_lt_one_left h.pos
        (by linarith : 2*(t:ℝ)-1 < 1))) (toTime_pos hs) he
    rw [ite_eq_right hs] at he
    have hl' := mul_right_cancel₀ h.pos.ne' (boundary_injective he)
    linarith
  intro s hs t ht he
  exact le_antisymm (le_of_not_gt fun hn => aux _ _ hn hs he.symm)
    (le_of_not_gt fun hn => aux _ _ hn ht he)

theorem walk_avoids_pole (h : Marked b r) (t : unitInterval) : walk b r t ≠ 1 := by
  intro ht
  have he : (1:ℂ) ∈ range (walk b r) := ⟨t,ht⟩
  rw [walk_image h] at he
  rcases he with ⟨x,-,he⟩|⟨s,hs,he⟩
  · exact boundary_ne x he
  rcases (show 0 ≤ s from hs).eq_or_lt with rfl|hs'
  · rw [pin_start h.path h.pos] at he
    exact boundary_ne r he
  have hu := mem_ball_zero_iff.mp (pin_disk h.path h.pos hs')
  simp [he] at hu

theorem jordan_loop (h : Marked b r) (he : Escapes b) : Jordan (loop h he) :=
  ⟨walk_injective h,walk_avoids_pole h⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Ω → Loop}

def enclosesI (l : Ω → Loop) := {w | Surrounds (l w)}

theorem enclosure_eq (h : ∀ᵐ w ∂P, Jordan (l w)) : enclosesI l =ᵐ[P] winds l :=
  h.mono fun _ hw => surrounds_iff hw

omit [MeasurableSpace Ω] in
theorem enclosure_event (h : ∀ w, Jordan (l w)) : enclosesI l = winds l :=
  Set.ext fun w => surrounds_iff (h w)

theorem parametrized_loop (hm : Measurable (fun w => curve (l w))) : RandomLoop l := by
  refine ⟨by_distance hm (fun w v => ?_),winding_measurable hm,large_measurable hm⟩
  change hausdorffDist (hull (l w).trace) (hull (l v).trace) ≤ _
  rw [← (l w).image,← (l v).image]
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,mem_range_self t,ContinuousMap.dist_apply_le_dist (f := curve (l w)) (g := curve (l v)) t⟩
  rintro _ ⟨t,rfl⟩
  rw [dist_comm (curve (l w))]
  exact ⟨_,mem_range_self t,ContinuousMap.dist_apply_le_dist (f := curve (l v)) (g := curve (l w)) t⟩

end Thesis.Transience

end
end

-- Source: Stage7/Sample.lean
/-! # Brownian construction of measurable Jordan loops and the geometric event -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Chordal
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g r : ℝ} {l : Ω → Loop}

structure ChordSample (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g r : ℝ) (c : Ω → Loop) : Prop where
  closed : ClosedSample P B g r c
  measurable : Measurable (fun w => curve (c w))
  jordan : ∀ w, Jordan (c w)

theorem chord_sample (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hr : r ∈ Ioc (0:ℝ) 1) : ∃ c, ChordSample P B g r c := by
  obtain ⟨C,hc,hw,h⟩ := nice_version hB g (F := fun b => Marked b r ∧ Escapes b)
    ((marked_ae hB hg hg' hr.1).and (escapes_ae hB hg hg'))
  let c := fun w => loop (h w).1 (h w).2
  have hm : Measurable (fun w => curve (c w)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w => walk (drive C g w) r t)
    by_cases ht : 2*(t:ℝ) < 1
    · simp only [walk,joinPath,ite_eq_left ht]
      exact pinned_measurable hc (fun w => (h w).1.path) (toTime_pos ht) _
    simp only [walk,joinPath,ite_eq_right ht]
    exact measurable_const
  refine ⟨c,⟨⟨⟨parametrized_loop hm,Eventually.of_forall fun w =>
    closing (h w).1 (h w).2 hr.2,?_⟩,?_⟩,hm,fun w => jordan_loop (h w).1 (h w).2⟩⟩
  · filter_upwards [hw] with w hh
    rw [same_driver hh g]
    exact ⟨_,(h w).1.slits (h w).2⟩
  filter_upwards [hw] with w hh
  rw [same_driver hh g]
  rfl

def Chords (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g : ℝ) (c : ℝ → Ω → Loop) :=
  ∀ r ∈ Ioc (0:ℝ) 1, ChordSample P B g r (c r)

theorem chords (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∃ c, Chords P B g c := by
  classical
  obtain ⟨d,-⟩ := chord_sample hB hg hg' (right_mem_Ioc.mpr one_pos)
  have he (r : ℝ) : ∃ l, r ∈ Ioc (0:ℝ) 1 → ChordSample P B g r l := by
    by_cases hr : r ∈ Ioc (0:ℝ) 1
    · obtain ⟨c,hc⟩ := chord_sample hB hg hg' hr
      exact ⟨c,fun _ => hc⟩
    exact ⟨d,fun h => (hr h).elim⟩
  choose c hc using he
  exact ⟨c,hc⟩

theorem Chords.data {c : ℝ → Ω → Loop} (h : Chords P B g c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), TraceData P B g r (c r) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr'
  exact (h r ⟨hr,hr'⟩).closed.1

theorem ChordSample.event_meas (h : ChordSample P B g r l) : MeasurableSet (enclosesI l) := by
  rw [enclosure_event h.jordan]
  exact h.closed.1.random.meas

theorem ChordSample.side (h : ChordSample P B g r l)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    enclosesI l =ᵐ[P] left g ((flow B g).chain r) := by
  rw [enclosure_event h.jordan]
  exact winding_eq hB hg hg' hr h.closed

theorem ChordSample.probability (h : ChordSample P B g r l)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    P.real (enclosesI l) = scale g (arctan r) / scale g π ∧ 0 < P (enclosesI l) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc⟩ := exists_version hB hg hg' hr
  rw [measureReal_def,measure_congr ((h.side hB hg hg' hr).trans hc.left_eq)]
  exact hc.system.scale_mass hg hg' hr

end Thesis.Transience

end
end

-- Source: Stage7/Radius.lean
/-! # The radius law conditioned on enclosing i, with no curve limit hypothesis -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Chordal Thesis.Angle Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g r : ℝ} {l : Ω → Loop} {c : ℝ → Ω → Loop}

def enclosedLaw (P : Measure Ω) (l : Ω → Loop) :=
  (ProbabilityTheory.cond P (enclosesI l)).map (fun w => Rad (l w).trace / 2)

theorem ChordSample.radius (h : ChordSample P B g r l) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∀ᵐ w ∂P, Rad (l w).trace / 2 = terminal r ((flow B g).chain r) w := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc⟩ := exists_version hB hg hg' hr
  have hd := (h.closed.1.chordal hc hr).flow.chord
  filter_upwards [identify hg hg' hr hd.system hd.paths,hc.points] with w hw hp
  simp only [terminal,hp]
  exact hw.2

theorem ChordSample.law (h : ChordSample P B g r l) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    enclosedLaw P l = family P g (flow B g).chain r := by
  have he := h.side hB hg hg' hr
  rw [enclosedLaw,family,Chordal.law,ProbabilityTheory.cond,ProbabilityTheory.cond,
    Measure.restrict_congr_set he,measure_congr he]
  apply Measure.map_congr
  exact (h.radius hB hg hg' hr).filter_mono
    (cond_absolutelyContinuous (s := left g ((flow B g).chain r)) (μ := P)).ae_le

theorem ChordSample.moment (h : ChordSample P B g r l) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) (k : ℕ) :
    (∫ y, y^k ∂enclosedLaw P l) = Exit.F (shape g/2) (Exit.param g k) (start r) /
      Exit.F (shape g/2) (Exit.param g 0) (start r) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc⟩ := exists_version hB hg hg' hr
  rw [h.law hB hg hg' hr,family,hc.law_eq]
  exact hc.system.nth hg hg' hr k

theorem Chords.mass (h : Chords P B g c) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) :
    Tendsto (fun r => r ^ (-shape g) * P.real (enclosesI (c r))) (𝓝[>] (0:ℝ))
      (𝓝 (massConstant (shape g))) := by
  apply (brownian_mass hB hg hg').congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr'
  rw [measureReal_def,measure_congr ((h _ ⟨hr,hr'⟩).side hB hg hg' hr)]

theorem Chords.limit (h : Chords P B g c) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) :
    ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1) ∧
      Weak (fun r => enclosedLaw P (c r)) ρ ∧ ∀ a : ℝ,
      (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta g a - 2)) ∂ρ) =
        if g / 2 < a ∧ a < Q g + 2/g then
          ENNReal.ofReal (Real.Gamma (2*a/g-1) * Real.Gamma (8/g^2+1-2*a/g) /
            Real.Gamma (8/g^2-1))
        else ∞ := by
  have hw (ρ) : Weak (fun r => enclosedLaw P (c r)) ρ ↔
      Weak (family P g (flow B g).chain) ρ := by
    have he (f : ℝ → ℝ) : (fun r => ∫ x, f x ∂enclosedLaw P (c r)) =ᶠ[𝓝[>] (0:ℝ)]
        fun r => ∫ x, f x ∂family P g (flow B g).chain r := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
        with r hr hr'
      rw [(h _ ⟨hr,hr'⟩).law hB hg hg' hr]
    exact ⟨fun hd f hf => (hd f hf).congr' (he f),fun hd f hf => (hd f hf).congr' (he f).symm⟩
  simp_rw [hw]
  exact brownian_radius hB hg hg'

/-- The conditional scalar limit is constructed without assuming any convergence of curves. -/
theorem enclosed_radius (hB : IsBrownianReal B P) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ c, Chords P B (√κ) c ∧
      ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1) ∧
        Weak (fun r => enclosedLaw P (c r)) ρ ∧ ∀ α : ℝ,
        (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta (√κ) α - 2)) ∂ρ) =
          if √κ/2 < α ∧ α < Q (√κ) + 2/√κ then
            ENNReal.ofReal (Real.Gamma (2*α/√κ-1) * Real.Gamma (8/κ+1-2*α/√κ) /
              Real.Gamma (8/κ-1))
          else ∞ := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨c,hc⟩ := chords hB hg hg'
  refine ⟨c,hc,?_⟩
  simpa only [sq_sqrt hk.le] using hc.limit hB hg hg'

end Thesis.Transience

end
end

-- Source: Stage7/Transfer.lean
/-! # Restricting bounded continuous curve tests to enclosure -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

open Classical
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
  {B : ℝ≥0 → Ω → ℝ} {g : ℝ} {c : ℝ → Ω → Loop} {b : Ξ → Loop} {f : Loop → ℝ}

theorem test_measurable (hm : Measurable (fun w => curve (b w))) (hf : CurveTest f) :
    Measurable (fun w => f (b w)) := by
  apply measurable_of_isOpen
  intro S hS
  let U : Set C(unitInterval,ℂ) := ⋃ l : Loop, ⋃ δ > (0:ℝ),
    ⋃ (_ : ∀ d, Near l d δ → f d ∈ S), ball (curve l) δ
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have he : (fun w => f (b w)) ⁻¹' S = (fun w => curve (b w)) ⁻¹' U := by
    ext w
    simp only [mem_preimage,U,mem_iUnion,mem_ball]
    constructor
    · intro hw
      obtain ⟨ε,hε,hε'⟩ := Metric.isOpen_iff.mp hS _ hw
      obtain ⟨δ,hδ,hδ'⟩ := hf.2 (b w) ε hε
      refine ⟨b w,δ,hδ,fun d hd => hε' (mem_ball.mpr ?_),by simpa using hδ⟩
      rw [dist_comm]
      exact hδ' d hd
    rintro ⟨l,δ,-,hh,hd⟩
    rw [dist_comm] at hd
    exact hh _ ⟨Homeomorph.refl _,rfl,rfl,fun t =>
      (ContinuousMap.dist_apply_le_dist (f := curve l) (g := curve (b w)) t).trans_lt hd⟩
  rw [he]
  exact ho.measurableSet.preimage hm

theorem test_integrable [IsFiniteMeasure ν] (hm : Measurable (fun w => curve (b w)))
    (hf : CurveTest f) : Integrable (fun w => f (b w)) ν := by
  obtain ⟨C,hC⟩ := hf.1
  exact (integrable_const C).mono' (test_measurable hm hf).aestronglyMeasurable
    (Eventually.of_forall fun w => hC (b w))

def keep (f : Loop → ℝ) (l : Loop) := if Winds l then f l else 0

theorem keep_test (hf : CurveTest f) : CurveTest (keep f) := by
  obtain ⟨C,hC⟩ := hf.1
  refine ⟨⟨|C|,fun l => ?_⟩,fun l ε hε => ?_⟩
  · unfold keep
    split
    · exact (hC l).trans (le_abs_self _)
    · simp
  obtain ⟨a,ha,ha'⟩ := stable_winding l
  obtain ⟨d,hd,hd'⟩ := hf.2 l ε hε
  refine ⟨min a d,lt_min ha hd,fun k hk => ?_⟩
  obtain ⟨σ,h₀,h₁,hσ⟩ := hk
  have h₁' : Near l k a := ⟨σ,h₀,h₁,fun t => (hσ t).trans_le (min_le_left _ _)⟩
  have h₂' : Near l k d := ⟨σ,h₀,h₁,fun t => (hσ t).trans_le (min_le_right _ _)⟩
  simp only [keep,ha' k h₁']
  split
  · exact hd' k h₂'
  · simpa using hε

theorem integral_keep (ν : Measure Ξ) (hb : RandomLoop b) (f : Loop → ℝ) :
    (∫ w, keep f (b w) ∂ν) = ∫ w in winds b, f (b w) ∂ν := by
  rw [← integral_indicator hb.meas]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    by_cases hw : Winds (b w) <;> simp [keep,indicator,winds,hw]

theorem restrict_enclosure (hc : Chords P B g c) (hb : RandomLoop b)
    (hj : ∀ᵐ w ∂ν, Jordan (b w)) (hl : Coalesces g P c ν b) (hf : CurveTest f) :
    Tendsto (fun r => r ^ (-shape g) * ∫ w in enclosesI (c r), f (c r w) ∂P)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ w in enclosesI b, f (b w) ∂ν)) := by
  have ht := hl _ (keep_test hf)
  rw [integral_keep ν hb,← Measure.restrict_congr_set (enclosure_eq hj)] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr'
  have h := hc r ⟨hr,hr'⟩
  have hs : winds (c r) ⊆ large (c r) := fun _ hw => Winds.large hw
  rw [integral_keep _ h.closed.1.random,Measure.restrict_restrict_of_subset hs,enclosure_event h.jordan]

end Thesis.Transience

end
end

-- Source: Stage7/Limit.lean
/-! # Enclosure mass and conditional convergence from the unconditioned endpoint limit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Radius Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
  {B : ℝ≥0 → Ω → ℝ} {g : ℝ} {c : ℝ → Ω → Loop} {b : Ξ → Loop}

theorem enclosure_mass (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hc : Chords P B g c) (hb : RandomLoop b) (hj : ∀ᵐ w ∂ν, Jordan (b w))
    (hl : Coalesces g P c ν b) :
    ν.real (enclosesI b) = massConstant (shape g) ∧ 0 < ν.real (enclosesI b) := by
  have he : ν.real (enclosesI b) = massConstant (shape g) := by
    rw [measureReal_def,measure_congr (enclosure_eq hj)]
    exact winding_mass hB hg hg' hc.data hb hl
  refine ⟨he,?_⟩
  rw [he,massConstant]
  have hs : 0 < shape g := by linarith [shape_gt hg hg']
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))

theorem conditioned_integral (ν : Measure Ξ) (b : Ξ → Loop) (f : Loop → ℝ) :
    (∫ w, f (b w) ∂(ProbabilityTheory.cond ν (enclosesI b))) =
      (∫ w in enclosesI b, f (b w) ∂ν) / ν.real (enclosesI b) := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mul_comm,
    ← div_eq_mul_inv,measureReal_def]

theorem conditional_curves (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hc : Chords P B g c) (hb : RandomLoop b) (hj : ∀ᵐ w ∂ν, Jordan (b w))
    (hl : Coalesces g P c ν b) {f : Loop → ℝ} (hf : CurveTest f) :
    Tendsto (fun r => ∫ w, f (c r w) ∂(ProbabilityTheory.cond P (enclosesI (c r))))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ w, f (b w) ∂(ProbabilityTheory.cond ν (enclosesI b)))) := by
  obtain ⟨he,hp⟩ := enclosure_mass hB hg hg' hc hb hj hl
  have hm := hc.mass hB hg hg'
  rw [← he] at hm
  rw [conditioned_integral]
  apply ((restrict_enclosure hc hb hj hl hf).div hm hp.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Pi.div_apply,conditioned_integral,mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr _).ne']

theorem conditioned_probability [IsFiniteMeasure ν]
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hc : Chords P B g c) (hb : RandomLoop b) (hj : ∀ᵐ w ∂ν, Jordan (b w))
    (hl : Coalesces g P c ν b) :
    NullMeasurableSet (enclosesI b) ν ∧ IsProbabilityMeasure (ProbabilityTheory.cond ν (enclosesI b)) := by
  have hp := (enclosure_mass hB hg hg' hc hb hj hl).2
  exact ⟨hb.meas.nullMeasurableSet.congr (enclosure_eq hj).symm,
    cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hp).1.ne'⟩

end Thesis.Transience

end
end

-- Source: Stage7/Proposition.lean
/-! # Proposition 1.1.5 with only the limiting loop model as input -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Transience

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
  {B : ℝ≥0 → Ω → ℝ} {κ : ℝ} {c : ℝ → Ω → Loop} {l : Ξ → Loop}

/-- The winding version applies even when the limiting loops are not known to be simple. -/
theorem Chords.winding_radius [IsFiniteMeasure ν]
    (h : Chords P B (√κ) c) (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4)
    (hl : RandomLoop l) (hc : Coalesces (√κ) P c ν l) (α : ℝ) :
    (∫⁻ w, ENNReal.ofReal ((Rad (l w).trace / 2) ^ (2 * delta (√κ) α - 2))
      ∂(ProbabilityTheory.cond ν (winds l))) =
      if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
        ENNReal.ofReal (Real.Gamma (2*α/√κ - 1) * Real.Gamma (8/κ+1-2*α/√κ) /
          Real.Gamma (8/κ-1))
      else ∞ :=
  LoewnerFlow.proposition_1_1_5 hB hk hk' h.data hl hc α

theorem Chords.bubble_radius [IsFiniteMeasure ν]
    (h : Chords P B (√κ) c) (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4)
    (hm : Measurable (fun w => curve (l w))) (hj : ∀ᵐ w ∂ν, Jordan (l w))
    (hc : Coalesces (√κ) P c ν l) (α : ℝ) :
    (∫⁻ w, ENNReal.ofReal ((Rad (l w).trace / 2) ^ (2 * delta (√κ) α - 2))
      ∂(ProbabilityTheory.cond ν (enclosesI l))) =
      if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
        ENNReal.ofReal (Real.Gamma (2*α/√κ - 1) * Real.Gamma (8/κ+1-2*α/√κ) /
          Real.Gamma (8/κ-1))
      else ∞ := by
  have he : ProbabilityTheory.cond ν (enclosesI l) = ProbabilityTheory.cond ν (winds l) := by
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr (enclosure_eq hj),
      Measure.restrict_congr_set (enclosure_eq hj)]
  rw [he]
  exact h.winding_radius hB hk hk' (parametrized_loop hm) hc α

/-- The same Brownian family works for any finite endpoint limit represented by
measurable simple closed curves. Enclosure is defined in the original plane. -/
theorem proposition_1_1_5 (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4) :
    ∃ c : ℝ → Ω → Loop, Chords P B (√κ) c ∧
    ∀ (Ξ : Type*) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsFiniteMeasure ν] (l : Ξ → Loop),
      Measurable (fun w => curve (l w)) → (∀ᵐ w ∂ν, Jordan (l w)) →
      Coalesces (√κ) P c ν l → ∀ α : ℝ,
      (∫⁻ w, ENNReal.ofReal ((Rad (l w).trace / 2) ^ (2 * delta (√κ) α - 2))
        ∂(ProbabilityTheory.cond ν (enclosesI l))) =
        if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
          ENNReal.ofReal (Real.Gamma (2*α/√κ - 1) * Real.Gamma (8/κ+1-2*α/√κ) /
            Real.Gamma (8/κ-1))
        else ∞ := by
  obtain ⟨c,h⟩ := chords hB (sqrt_pos_of_pos hk) (by nlinarith [sq_sqrt hk.le])
  exact ⟨c,h,fun _ _ _ _ _ => h.bubble_radius hB hk hk'⟩

end Thesis.Transience

end
end
