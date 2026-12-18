module
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import SLE.Internal.Construction

-- Source: Stage12/Chart.lean
/-! # The real Möbius maps fixing zero and their action on paths -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}

open Classical

def den (b : ℝ) (z : ℂ) := 1 + (b:ℂ)*z
def twist (a b : ℝ) (z : ℂ) := (a:ℂ)*z / den b z

theorem den_cont (b : ℝ) : Continuous (den b) := continuous_const.add (continuous_const.mul continuous_id)

theorem twist_cont (a : ℝ) (hz : den b z ≠ 0) : ContinuousAt (twist a b) z :=
  (continuous_const.mul continuous_id).continuousAt.div (den_cont b).continuousAt hz

theorem twist_zero (a b : ℝ) : twist a b 0 = 0 := by simp [twist]

theorem den_ne (b : ℝ) (hz : 0 < z.im) : den b z ≠ 0 := by
  intro e
  have h := congrArg Complex.im e
  simp [den] at h
  rcases h with rfl|he
  · simp [den] at e
  exact hz.ne' he

theorem difference (a : ℝ) (hz : den b z ≠ 0) (hw : den b w ≠ 0) :
    twist a b z - twist a b w = (z-w) * ((a:ℂ) / den b w / den b z) := by
  unfold twist
  field_simp
  unfold den
  ring

theorem reverse_den (ha : 0 < a) (hz : den b z ≠ 0) :
    den (-b/a) (twist a b z) = (den b z)⁻¹ := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [den,Complex.ofReal_div,Complex.ofReal_neg,twist]
  field_simp
  unfold den
  ring

def Clear (b : ℝ) (f : Plane) := ∀ v, den b (f v) ≠ 0

theorem clear_open (b : ℝ) : IsOpen {f : Plane | Clear b f} := by
  have hc : IsClosed {x : Plane × Time | den b (x.1 x.2) = 0} :=
    isClosed_eq ((den_cont b).comp (continuous_fst.eval continuous_snd)) continuous_const
  have he : {f : Plane | Clear b f} =
      (Prod.fst '' {x : Plane × Time | den b (x.1 x.2) = 0})ᶜ := by
    ext f
    simp [Clear]
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

/-- Exceptional paths are sent to zero. They will be proved null for the bubble law. -/
def transform (a b : ℝ) (f : Plane) : Plane :=
  if h : Clear b f then
    ⟨fun v => twist a b (f v),continuous_iff_continuousAt.mpr
      fun v => (twist_cont a (h v)).comp f.continuous.continuousAt⟩
  else 0

theorem transform_eval (a : ℝ) (hf : Clear b f) (v : Time) :
    transform a b f v = twist a b (f v) := by rw [transform,dite_eq_left hf]; rfl

theorem transform_bad (a : ℝ) (hf : ¬ Clear b f) : transform a b f = 0 := dite_eq_right hf

theorem transform_cont (a : ℝ) (hf : Clear b f) : ContinuousAt (transform a b) f := by
  have hc : ContinuousOn (transform a b) {x | Clear b x} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : {x | Clear b x} × Time => transform a b x.1.val x.2)
    have heq (x : {x | Clear b x} × Time) :
        transform a b x.1.val x.2 = twist a b (x.1.val x.2) := transform_eval a x.1.2 _
    simp_rw [heq]
    have he : Continuous (fun x : {x | Clear b x} × Time => x.1.val x.2) :=
      (continuous_subtypeVal.comp continuous_fst).eval continuous_snd
    exact continuous_iff_continuousAt.mpr fun x =>
      (twist_cont a (x.1.2 x.2)).comp (f := fun y : {x | Clear b x} × Time => y.1.val y.2) he.continuousAt
  exact hc.continuousAt ((clear_open b).mem_nhds hf)

theorem transform_meas (a b : ℝ) : Measurable (transform a b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro v
  have hm : Measurable (fun f : Plane => twist a b (f v)) :=
    (measurable_const.mul (ContinuousMap.measurable_eval _)).div
      ((den_cont b).measurable.comp (ContinuousMap.measurable_eval _))
  have he : (fun f => transform a b f v) =
      {f | Clear b f}.piecewise (fun f => twist a b (f v)) (fun _ => 0) := by
    funext f
    by_cases h : Clear b f <;> simp [transform,h]
  rw [he]
  exact hm.piecewise (clear_open b).measurableSet measurable_const

end Thesis.Enclosure

end
end

-- Source: Stage12/Support.lean
/-! # Cutoff tests remain continuous across exceptional paths -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

def observed (a b : ℝ) (f : Plane) := quotientPath (transform a b f)

theorem observed_meas (a b : ℝ) : Measurable (observed a b) :=
  quotient_lipschitz.continuous.measurable.comp (transform_meas a b)

theorem small (a b : ℝ) (ht : 0 < t) : ∃ s > 0, ∀ f : Plane, ‖f‖ ≤ s → ‖transform a b f‖ ≤ t := by
  have hc : Clear b 0 := fun v => by simp [den]
  have he : transform a b 0 = 0 := ContinuousMap.ext fun v =>
    (transform_eval a hc v).trans (twist_zero _ _)
  have hl := (transform_cont a hc).norm
  rw [ContinuousAt,he,norm_zero] at hl
  obtain ⟨s,hs,hv⟩ := Metric.mem_nhds_iff.mp (hl.eventually (gt_mem_nhds ht))
  exact ⟨s/2,half_pos hs,fun f hf => le_of_lt (hv (mem_ball.mpr
    (by rw [dist_zero_right]; exact hf.trans_lt (half_lt_self hs))))⟩

theorem blows_up (ha : 0 < a) (hf : ¬ Clear b f) (R : ℝ) :
    ∀ᶠ k in 𝓝 f, Clear b k → R < ‖transform a b k‖ := by
  obtain ⟨v,hv⟩ := not_forall.mp hf
  have he := not_not.mp hv
  have hn : f v ≠ 0 := fun hh => by simp [den,hh] at he
  have h₀ : R * ‖den b (f v)‖ < ‖(a:ℂ)*f v‖ := by
    rw [he,norm_zero,mul_zero]
    exact norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hn)
  have ev : Continuous (fun k : Plane => k v) := continuous_id.eval continuous_const
  filter_upwards [((continuous_const.mul ((den_cont b).comp ev).norm).continuousAt.eventually_lt
    (continuous_const.mul ev).norm.continuousAt h₀)] with k hk hc
  refine lt_of_lt_of_le ?_ ((transform a b k).norm_coe_le_norm v)
  rw [transform_eval a hc,twist,norm_div,lt_div_iff₀ (norm_pos_iff.mpr (hc _))]
  exact hk

structure Test (F : Curve → ℝ) : Prop where
  cont : Continuous F
  bound : ∃ C, ∀ x, ‖F x‖ ≤ C
  low : ∃ l > 0, ∀ x, extent x ≤ l → F x = 0
  high : ∃ R, ∀ x, R ≤ extent x → F x = 0

variable {F : Curve → ℝ}

theorem Test.pull (h : Test F) (ha : 0 < a) (b : ℝ) :
    Continuous (fun k => F (observed a b k)) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  by_cases hc : Clear b f
  · exact h.cont.continuousAt.comp (quotient_lipschitz.continuous.continuousAt.comp
      (transform_cont a hc))
  obtain ⟨R,hR⟩ := h.high
  obtain ⟨l,hl,hL⟩ := h.low
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [blows_up ha hc R] with k hk
  simp only [observed]
  symm
  by_cases hm : Clear b k
  · exact hR _ (by rw [extent_eq]; exact (hk hm).le)
  exact hL _ (by rw [extent_eq,transform_bad a hm,norm_zero]; exact hl.le)

theorem observed_eq (a b : ℝ) (he : SameArc x y) : observed a b x.val = observed a b y.val := by
  obtain ⟨σ,h₀,h₁,hσ⟩ := he
  have hh : Clear b x.val ↔ Clear b y.val := by
    constructor
    · intro hx v
      simpa only [hσ,σ.apply_symm_apply] using hx (σ.symm v)
    exact fun hy v => by rw [hσ]; exact hy _
  by_cases hx : Clear b x.val
  · apply dist_le_zero.mp
    apply align_bound (clock_order σ |>.mp ⟨h₀,h₁⟩).monotone σ.surjective le_rfl
    intro v
    rw [transform_eval a hx,transform_eval a (hh.mp hx),hσ,dist_self]
  rw [observed,observed,transform_bad a hx,transform_bad a (mt hh.mpr hx)]

theorem Test.arc (h : Test F) (ha : 0 < a) (b : ℝ) :
    ArcTest (fun x => F (observed a b x.val)) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨(h.pull ha b).comp continuous_subtypeVal,⟨C,fun _ => hC _⟩,
    fun _ _ he => congrArg _ (observed_eq a b he)⟩

end Thesis.Enclosure

end
end

-- Source: Stage12/Chord.lean
/-! # Exact transformation of the finite chord law -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}
variable {l : ℝ → ℝ}

def step (a b r : ℝ) := a*r/(1+b*r)

theorem trace_gap (h : Simple l) (ht : 0 ≤ t) (hs : 0 < s) : (s:ℂ) - trace l t ≠ 0 := by
  apply sub_ne_zero.mpr
  rcases ht.eq_or_lt with e|e
  · rw [← e,h.toGenerated.zero]
    exact Complex.ofReal_ne_zero.mpr hs.ne'
  intro he
  have hv : 0 < (trace l t).im := h.interior t e
  rw [← he,Complex.ofReal_im] at hv
  exact hv.false

theorem twist_spot (h : Simple l) (ht : 0 ≤ t) (hs : 0 < 1+b*r) :
    den b (spot l r t) ≠ 0 ∧
    twist a b (spot l r t) = spot (zoom l (1+b*r)) (step a b r) (t/(1+b*r)^2) := by
  have hn : 1 - trace l t ≠ 0 := by simpa using trace_gap h ht one_pos
  have hc := Complex.ofReal_ne_zero.mpr hs.ne'
  have hu := trace_gap h ht hs
  have he : den b (spot l r t) = ((↑(1+b*r:ℝ):ℂ) - trace l t)/(1 - trace l t) := by
    rw [den,spot]; push_cast; field_simp; ring
  refine ⟨he.symm ▸ div_ne_zero hu hn,?_⟩
  rw [twist,he,spot,spot,zoom_trace h hs (div_nonneg ht (sq_nonneg _)),
    mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'),step,Complex.ofReal_div,Complex.ofReal_mul,
    show 1 - trace l t/↑(1+b*r:ℝ) =
      ((↑(1+b*r:ℝ):ℂ) - trace l t)/↑(1+b*r:ℝ) by rw [sub_div,div_self hc]]
  field_simp

theorem twist_path (h : Simple l) (hx : Follows x l r) (hs : 0 < 1+b*r)
    (hy : Follows y (zoom l (1+b*r)) (step a b r)) :
    observed a b x.val = quotientPath y.val := by
  have hc : Clear b x.val := by
    intro v
    rcases v.2.2.eq_or_lt with e|e
    · have h₁ : v = 1 := Subtype.ext e
      simp [h₁,x.2.2.1,den]
    rw [hx v e]
    exact (twist_spot (a := a) h (toTime_pos e) hs).1
  apply dist_le_zero.mp
  apply align_bound (resync_mono 0 (1+b*r)) (resync_onto le_rfl hs) le_rfl
  intro v
  rw [transform_eval a hc]
  rcases v.2.2.eq_or_lt with e|e
  · have h₁ : v = 1 := Subtype.ext e
    rw [h₁,x.2.2.1,twist_zero,resync_one,y.2.2.1,dist_self]
  rw [hx v e,resync,ite_eq_left e,sub_zero,hy _ (stamp_lt _),
    time_stamp (div_nonneg (toTime_pos e) (sq_nonneg _)),(twist_spot h (toTime_pos e) hs).2,dist_self]

theorem exact_law (hg : 0 < g) (hg' : g < 2) (h : PlanarChords pathLaw Transience.coord g p)
    (hr : r ∈ Ioc (0:ℝ) 1) (hs : 0 < 1+b*r) (hv : step a b r ∈ Ioc (0:ℝ) 1) :
    pathLaw.map (fun w => observed a b (p r w).val) =
      pathLaw.map (Rooted.observation (p (step a b r))) := by
  have hz := brownian_rescale canonical hs
  obtain ⟨y,hy⟩ := planar_chord hz hg hg' hv
  rw [← chord_law hz hy (h _ hv)]
  apply Measure.map_congr
  filter_upwards [simple_ae canonical hg hg',simple_ae hz hg hg',
    (h _ hr).formula,hy.formula] with w hl hl' hx hy'
  have hu := follows hl' hv.1 hy'
  rw [rescale_drive] at hu
  exact twist_path hl (follows hl hr.1 hx) hs hu

end Thesis.Enclosure

end
end

-- Source: Stage12/Limit.lean
/-! # Taking the small separation limit with its derivative factor -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}
variable {F : Curve → ℝ}

theorem unrestricted (hb : Bubble g pathLaw p μ) {G : Arc → ℝ}
    (hG : ArcTest G) (hs : 0 < s) (hz : ∀ x, size x ≤ s → G x = 0) :
    Tendsto (fun r => r ^ (-shape g) * ∫ w, G (p r w) ∂pathLaw)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, G x.val ∂μ)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := above s)
    (fun x hx => hz x.val (le_of_not_gt hx))]
  apply ((hb.limit s hs).2 G hG).congr'
  filter_upwards with r
  rw [scaleTest,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => hz (p r w) (le_of_not_gt hw))]

theorem step_limit (ha : 0 < a) (b : ℝ) :
    Tendsto (step a b) (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (fun r => a/(1+b*r)) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < 1+b*r := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun r : ℝ => 1+b*r) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hi.const_mul b).const_add 1
  have he := hd.eventually (lt_mem_nhds one_pos)
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,?_,he⟩
  · simpa using! (hi.const_mul a).div hd one_ne_zero
  · filter_upwards [self_mem_nhdsWithin,he] with r hr hu
    exact div_pos (mul_pos ha hr) hu
  simpa using! (tendsto_const_nhds (x := a)).div hd one_ne_zero

def imageLaw (a b : ℝ) (μ : Measure Root) :=
  μ.map (fun x => observed a b x.val.val)

theorem meas_path : Measurable (fun x : Root => x.val.val) :=
  measurable_subtypeVal.comp measurable_subtypeVal

theorem covariance_test (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (ha : 0 < a) (b : ℝ) (hf : Test F) :
    (∫ x, F x ∂imageLaw a b μ) = a ^ (shape g) * ∫ x, F x ∂ordered μ := by
  rw [imageLaw,integral_map (show Measurable (fun x : Root => observed a b x.val.val) from (observed_meas a b).comp meas_path).aemeasurable
    hf.cont.measurable.aestronglyMeasurable,ordered,integral_map forget_cont.measurable.aemeasurable
      hf.cont.measurable.aestronglyMeasurable]
  obtain ⟨l,hl,hL⟩ := hf.low
  obtain ⟨s,hs,hS⟩ := small a b hl
  have hu := unrestricted hb (hf.arc ha b) hs
    (fun x hx => hL _ (by rw [observed,extent_eq]; exact hS _ hx))
  have h₀ : ArcTest (fun x => F (quotientPath x.val)) :=
    ⟨hf.cont.comp (quotient_lipschitz.continuous.comp continuous_subtypeVal),
      ⟨_,fun _ => hf.bound.choose_spec _⟩,fun _ _ he => congrArg F (quotient_equal he)⟩
  have hv := unrestricted hb h₀ hl (fun x hx => hL _ (by rw [extent_eq]; exact hx))
  obtain ⟨hr,hd,he⟩ := step_limit ha b
  have ht := (hd.rpow_const (p := shape g) (.inl ha.ne')).mul (hv.comp hr)
  refine tendsto_nhds_unique hu (ht.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos,hr.eventually (Ioc_mem_nhdsGT one_pos),he]
    with r h₁ h₂ h₃
  have hi := congrArg (fun m : Measure Curve => ∫ x, F x ∂m) (exact_law hg hg' h h₁ h₃ h₂)
  rw [integral_map (show Measurable (fun w => observed a b (p r w).val) from (observed_meas _ _).comp
    (measurable_subtypeVal.comp (h _ h₁).measurable)).aemeasurable
      hf.cont.measurable.aestronglyMeasurable,integral_map
    (observation_meas (h _ h₂).measurable).aemeasurable hf.cont.measurable.aestronglyMeasurable] at hi
  simp only [Function.comp_apply,Rooted.observation] at hi ⊢
  rw [hi,← mul_assoc]
  congr 1
  rw [show step a b r = a/(1+b*r)*r by rw [step,div_mul_eq_mul_div],
    Real.mul_rpow (div_pos ha h₃).le h₁.1.le,← mul_assoc,Real.rpow_neg (div_pos ha h₃).le,
    mul_inv_cancel₀ (by positivity),one_mul]

end Thesis.Enclosure

end
end

-- Source: Stage12/Annulus.lean
/-! # Recover finite restrictions from tests supported in radial annuli -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}
variable {F : Curve → ℝ}
variable {ν : Measure Curve}

def clip (s : ℝ) (n : ℕ) (x : Curve) :=
  min 1 (max 0 (min ((extent x - s) / layer n) ((n:ℝ) - extent x)))

theorem clip_unit (s : ℝ) (n : ℕ) (x : Curve) : clip s n x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_off (n : ℕ) {x : Curve} (hx : extent x ≤ s) : clip s n x = 0 := by
  have hl := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (layer_pos n).le
  rw [clip,max_eq_left ((min_le_left _ _).trans hl),min_eq_right zero_le_one]

theorem clip_on {x : Curve} (hx : s < extent x) :
    ∀ᶠ n in atTop, clip s n x = 1 := by
  have hz : Tendsto layer atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hz.eventually (gt_mem_nhds (sub_pos.mpr hx)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (extent x + 1))] with n hn hn'
  have h₁ := (one_le_div (layer_pos n)).mpr (show layer n ≤ extent x - s from le_of_lt hn)
  exact min_eq_left (le_max_of_le_right (le_min h₁
    (by linarith : 1 ≤ (n:ℝ) - extent x)))

theorem clipped (hs : 0 < s) (n : ℕ) (F : BoundedContinuousFunction Curve ℝ) :
    Test (fun x => clip s n x * F x) := by
  have hc := extent_cont
  refine ⟨?_,⟨‖F‖,fun x => ?_⟩,⟨s,hs,fun x hx => by rw [clip_off _ hx,zero_mul]⟩,
    ⟨n,fun x hx => ?_⟩⟩
  · exact (continuous_const.min (continuous_const.max
      (((hc.sub continuous_const).div_const _).min
      (continuous_const.sub hc)))).mul F.continuous
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (clip_unit s n x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (clip_unit s n x).2).trans (F.norm_coe_le_norm x)
  rw [clip,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx)),
    min_eq_right zero_le_one,zero_mul]

theorem clip_limit (hs : 0 < s) (hf : IsFiniteMeasure (ν.restrict (regionAbove s)))
    (F : BoundedContinuousFunction Curve ℝ) :
    Tendsto (fun n => ∫ x, clip s n x * F x ∂ν) atTop
      (𝓝 (∫ x in regionAbove s, F x ∂ν)) := by
  have he (n : ℕ) : (∫ x in regionAbove s, clip s n x * F x ∂ν) = ∫ x, clip s n x * F x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [clip_off n (show extent x ≤ s from le_of_not_gt hx),zero_mul])
  simp_rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun n => (clipped hs n F).cont.measurable.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (clip_unit s n x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (clip_unit s n x).2).trans (F.norm_coe_le_norm _)
  filter_upwards [ae_restrict_mem (regionAbove_open s).measurableSet] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [clip_on (show s < extent x from hx)] with n hn
  rw [hn,one_mul]

end Thesis.Enclosure

end
end

-- Source: Stage12/Slices.lean
/-! # Covariance on sets bounded away from the constant loop -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

theorem image_meas (a b : ℝ) : Measurable (fun x : Root => observed a b x.val.val) :=
  (observed_meas a b).comp meas_path

theorem image_finite (hb : Bubble g pathLaw p μ) (a b : ℝ) (hs : 0 < s) :
    IsFiniteMeasure ((imageLaw a b μ).restrict (regionAbove s)) := by
  apply isFiniteMeasure_restrict.mpr
  rw [imageLaw,Measure.map_apply (image_meas a b) (regionAbove_open _).measurableSet]
  obtain ⟨t,ht,hv⟩ := small a b hs
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (isFiniteMeasure_restrict.mp (hb.limit _ ht).1).lt_top)
  intro x hx
  change s < extent (quotientPath (transform a b x.val.val)) at hx
  rw [extent_eq] at hx
  exact lt_of_not_ge (fun hle => hx.not_ge (hv _ hle))

theorem slice_eq (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (ha : 0 < a) (b : ℝ) (hs : 0 < s) :
    (imageLaw a b μ).restrict (regionAbove s) =
      ENNReal.ofReal (a ^ shape g) • (ordered μ).restrict (regionAbove s) := by
  have ho := hb.finite_ordered hs
  have hi := image_finite hb a b hs
  have : IsFiniteMeasure (ENNReal.ofReal (a ^ shape g) • (ordered μ).restrict (regionAbove s)) :=
    ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  refine tendsto_nhds_unique (clip_limit hs hi F) (((clip_limit hs ho F).const_mul _).congr' ?_)
  exact Eventually.of_forall (fun n => (covariance_test hg hg' h hb ha b (clipped hs n F)).symm)

theorem covariance_off (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (ha : 0 < a) (b : ℝ) :
    (imageLaw a b μ).restrict (regionAbove 0) =
      ENNReal.ofReal (a ^ shape g) • ordered μ := by
  have hr : regionAbove 0 = ⋃ n, regionAbove (Rooted.level n) := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr (Rooted.level_small (show 0 < extent x from hx)),
      fun hx => by obtain ⟨n,hn⟩ := mem_iUnion.mp hx; exact (Rooted.level_pos n).trans hn⟩
  rw [hr,← positive_cover (ordered_positive hb.simple),← Measure.restrict_smul,
    Measure.restrict_iUnion_congr]
  intro n
  rw [Measure.restrict_smul]
  exact slice_eq hg hg' h hb ha b (Rooted.level_pos n)

end Thesis.Enclosure

end
end

-- Source: Stage12/Covariance.lean
/-! # Nullity of the pole and full covariance of the ordered law -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

theorem aligned (hd : dist (quotientPath f) (quotientPath k) < r) :
    ∃ σ : Clock, dist f (k.comp σ.val.toContinuousMap) < r := by
  rw [curve_distance] at hd
  exact exists_lt_of_ciInf_lt hd

def chartDomain (b : ℝ) : Set Curve :=
  (closure (quotientPath '' {f : Plane | ¬ Clear b f}))ᶜ

theorem chart_iff (b : ℝ) (f : Plane) :
    quotientPath f ∈ chartDomain b ↔ Clear b f := by
  constructor
  · exact fun hm => by_contra fun hn => hm (subset_closure ⟨f,hn,rfl⟩)
  intro hf hx
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp ((clear_open b).mem_nhds hf)
  obtain ⟨_,⟨k,hk,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hx δ hδ
  obtain ⟨σ,hσ⟩ := aligned hd
  have he : Clear b (k.comp σ.val.toContinuousMap) := hh (mem_ball.mpr (by rwa [dist_comm]))
  apply hk
  intro t
  obtain ⟨v,rfl⟩ := σ.val.surjective t
  exact he v

theorem no_pole (b : ℝ) (f : Plane) : observed 1 (-b) f ∈ chartDomain b := by
  apply (chart_iff _ _).mpr
  by_cases hf : Clear (-b) f
  · intro v
    rw [transform_eval _ hf]
    simpa using (show den (-(-b)/1) (twist 1 (-b) (f v)) ≠ 0 from
      (reverse_den one_pos (hf v)).symm ▸ inv_ne_zero (hf v))
  rw [transform_bad _ hf]
  simp [Clear,den]

theorem clear_ae (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (b : ℝ) : ∀ᵐ x ∂μ, Clear b x.val.val := by
  have he := covariance_off hg hg' h hb one_pos (-b)
  simp only [Real.one_rpow,ENNReal.ofReal_one,one_smul] at he
  have hm : MeasurableSet (chartDomain b) := isClosed_closure.isOpen_compl.measurableSet
  have hu : ∀ᵐ k ∂ordered μ, k ∈ chartDomain b := by
    rw [← he]
    apply ae_restrict_of_ae
    exact (ae_map_iff (image_meas 1 (-b)).aemeasurable hm).mpr
      (Eventually.of_forall (fun x => no_pole b x.val.val))
  filter_upwards [(ae_map_iff forget_cont.measurable.aemeasurable hm).mp hu] with x hx
  exact (chart_iff _ _).mp hx

theorem covariance (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (ha : 0 < a) (b : ℝ) :
    imageLaw a b μ = ENNReal.ofReal (a ^ shape g) • ordered μ := by
  rw [← covariance_off hg hg' h hb ha b]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (image_meas a b).aemeasurable (regionAbove_open 0).measurableSet).mpr
  filter_upwards [clear_ae hg hg' h hb b,hb.simple] with x hx hi
  change 0 < extent (quotientPath (transform a b x.val.val))
  rw [extent_eq,norm_pos_iff]
  intro he
  apply (norm_pos_iff.mp hi.pos)
  ext1 v
  have hv := congrArg (fun f : Plane => f v) he
  change transform a b x.val.val v = 0 at hv
  rw [transform_eval _ hx,twist,div_eq_zero_iff] at hv
  exact (mul_eq_zero.mp (hv.resolve_right (hx v))).resolve_left
    (Complex.ofReal_ne_zero.mpr ha.ne')

end Thesis.Enclosure

end
end

-- Source: Stage12/Event.lean
/-! # Jointly open winding events in the ordered curve completion -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}

def Turn (f : Plane) (z : ℂ) : Prop := z ∉ range f ∧ ¬ Lift (fun t => f t - z)

theorem turn_iff (hc : f 0 = f 1) (hi : InjOn f (Iio 1)) (z : ℂ) :
    Turn f z ↔ Inside f z :=
  ⟨fun h => (jordan_winding f.continuous hc hi h.1).mp h.2,
    fun h => ⟨h.1,(jordan_winding f.continuous hc hi h.1).mpr h⟩⟩

theorem clearance (ha : z ∉ range f) : ∃ δ > 0, ∀ v, δ ≤ ‖f v - z‖ := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp
    ((isCompact_range f.continuous).isClosed.isOpen_compl.mem_nhds ha)
  refine ⟨δ,hδ,fun v => le_of_not_gt fun hv => ?_⟩
  rw [← dist_eq_norm] at hv
  exact hh (mem_ball.mpr hv) ⟨v,rfl⟩

theorem turn_stable (hc : f 0 = f 1) (ht : Turn f z) :
    ∃ δ > 0, ∀ k : Plane, k 0 = k 1 → ∀ w : ℂ,
    dist (quotientPath f,z) (quotientPath k,w) < δ → Turn k w := by
  obtain ⟨δ,hδ,he⟩ := clearance ht.1
  refine ⟨δ/2,half_pos hδ,fun k hk w hd => ?_⟩
  rw [Prod.dist_eq,max_lt_iff] at hd
  obtain ⟨σ,hσ⟩ := aligned hd.1
  have hu (v : Time) : ‖k (σ.val v) - w - (f v - z)‖ < ‖f v - z‖ := by
    have hv : dist (k (σ.val v)) (f v) < δ/2 := by
      rw [dist_comm]
      exact (ContinuousMap.dist_apply_le_dist v).trans_lt hσ
    have hw : dist w z < δ/2 := by rw [dist_comm]; exact hd.2
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans_lt (lt_of_lt_of_le ?_ (he v))
    rw [← dist_eq_norm,← dist_eq_norm]
    linarith
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨v,rfl⟩ := σ.val.surjective t
    simpa only [sub_self,zero_sub,norm_neg,lt_self_iff_false] using hu v
  rintro ⟨L,hL,hcL,hE⟩
  apply ht.2
  apply (perturb (f.continuous.sub continuous_const)
    ((k.continuous.comp σ.val.continuous).sub continuous_const)
    (by simp [hc]) (by simp [σ.property.1,σ.property.2,hk]) hu).mpr
  exact ⟨L ∘ σ.val,hL.comp σ.val.continuous,by simp [σ.property.1,σ.property.2,hcL],
    fun t => hE _⟩

/-- The extension away from closed representatives is immaterial to the loop law. -/
def openWind : Set (Curve × ℂ) :=
  (closure {x | ∃ f : Plane, f 0 = f 1 ∧ quotientPath f = x.1 ∧ ¬ Turn f x.2})ᶜ

theorem wind_open : IsOpen openWind := isClosed_closure.isOpen_compl

def E (q : ℂ) : Set Curve := {x | (x,q) ∈ openWind}

theorem E_open (q : ℂ) : IsOpen (E q) :=
  wind_open.preimage (continuous_id.prodMk continuous_const)

theorem E_iff (hc : f 0 = f 1) (z : ℂ) : quotientPath f ∈ E z ↔ Turn f z := by
  constructor
  · exact fun hm => by_contra fun hn => hm (subset_closure ⟨f,hc,rfl,hn⟩)
  intro ht hx
  obtain ⟨δ,hδ,hh⟩ := turn_stable hc ht
  obtain ⟨⟨x,w⟩,⟨k,hk,he,hn⟩,hd⟩ := Metric.mem_closure_iff.mp hx δ hδ
  change quotientPath k = x at he
  subst x
  exact hn (hh k hk w hd)

end Thesis.Enclosure

end
end

-- Source: Stage12/Increment.lean
/-! # The continuous logarithmic increment of an open arc about a point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}

def Along (f : Plane) (z : ℂ) (G : Time → ℂ) :=
  Continuous G ∧ ∀ t, Complex.exp (G t) = f t - z

theorem along_exists (ha : z ∉ range f) : ∃ G, Along f z G := by
  have hn (t) : f t - z ≠ 0 := sub_ne_zero.mpr fun e => ha ⟨t,e⟩
  let γ : C(Time,{z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t - z,hn t⟩,
    (f.continuous.sub continuous_const).subtype_mk _⟩
  obtain ⟨G,hG,-⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ (Complex.log (f 0-z))
    (Subtype.ext (Complex.exp_log (hn 0)).symm)
  exact ⟨G,G.continuous,fun t => congrArg Subtype.val (congrFun hG t)⟩

open Classical in
def inc (f : Plane) (z : ℂ) :=
  if h : z ∉ range f then (along_exists h).choose 1 - (along_exists h).choose 0 else 0

theorem inc_eq (ha : z ∉ range f) {G : Time → ℂ} (hG : Along f z G) :
    inc f z = G 1 - G 0 := by
  have h := (along_exists ha).choose_spec
  have he := constant_log isPreconnected_univ (h.1.sub hG.1).continuousOn (k := 1)
    (fun v _ => by rw [Pi.sub_apply,Complex.exp_sub,h.2,hG.2,
      div_self (sub_ne_zero.mpr (fun e => ha ⟨v,e⟩))]) (mem_univ 1) (mem_univ 0)
  rw [inc,dite_eq_left ha]
  simp only [Pi.sub_apply] at he
  linear_combination he

theorem exp_inc (ha : z ∉ range f) :
    Complex.exp (inc f z) = (f 1 - z)/(f 0 - z) := by
  obtain ⟨G,hG⟩ := along_exists ha
  rw [inc_eq ha hG,Complex.exp_sub,hG.2,hG.2]

theorem inc_cont (ha : z ∉ range f) : ContinuousAt (inc f) z := by
  obtain ⟨G,hG⟩ := along_exists ha
  obtain ⟨δ,hδ,hh⟩ := clearance ha
  let R := fun w t => (f t - w) / (f t - z)
  have hn (t) : f t-z ≠ 0 := sub_ne_zero.mpr fun e => ha ⟨t,e⟩
  have hr (t) : ContinuousAt (fun w => Complex.log (R w t)) z := by
    apply ContinuousAt.clog (by unfold R; fun_prop)
    simp [R,div_self (hn t)]
  let V := fun w t => G t + Complex.log (R w t)
  apply ContinuousAt.congr (f := fun w => V w 1 - V w 0)
    ((continuousAt_const.add (hr 1)).sub (continuousAt_const.add (hr 0)))
  filter_upwards [ball_mem_nhds z hδ,
    (isCompact_range f.continuous).isClosed.isOpen_compl.mem_nhds ha] with w hw hw'
  have hs (t) : R w t ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,show R w t - 1 = (z-w)/(f t-z) by
      unfold R; rw [← div_self (hn t),← sub_div,sub_sub_sub_cancel_left],
      norm_div,div_lt_one (norm_pos_iff.mpr (hn t)),← dist_eq_norm,dist_comm]
    exact (mem_ball.mp hw).trans_le (hh t)
  symm
  apply inc_eq hw' (G := V w)
  refine ⟨hG.1.add (((f.continuous.sub continuous_const).div
    (f.continuous.sub continuous_const) hn).clog hs),fun t => ?_⟩
  rw [show V w t = G t + Complex.log (R w t) from rfl,Complex.exp_add,hG.2,Complex.exp_log
    (Complex.slitPlane_ne_zero (hs t))]
  exact mul_div_cancel₀ _ (hn t)

end Thesis.Enclosure

end
end

-- Source: Stage12/Circle.lean
/-! # A logarithm of the ratio of two linear factors cannot exist globally -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}

def angle (t : Time) : ℂ := ((t:ℝ):ℂ) * (2 * Real.pi) * Complex.I
def around (t : Time) : ℂ := Complex.exp (angle t)

theorem around_cont : Continuous around := by unfold around angle; fun_prop

theorem around_norm (t : Time) : ‖around t‖ = 1 := by
  rw [around,angle,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

theorem circle_obstruction (G : Time → ℂ) (hg : Continuous G) (hc : G 0 = G 1)
    (he : ∀ t, Complex.exp (G t) = -around t) : False := by
  have ha : Continuous angle := by unfold angle; fun_prop
  have hd := constant_log isPreconnected_univ (hg.sub ha).continuousOn (k := -1)
    (fun t _ => by
      rw [Pi.sub_apply,Complex.exp_sub,he,around,neg_div,div_self (Complex.exp_ne_zero _)])
    (mem_univ 0) (mem_univ 1)
  have hz : angle 1 = 0 := by
    simpa [hc,show angle 0 = 0 by simp [angle]] using hd.symm
  have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  simp [angle,hn,Complex.I_ne_zero] at hz

theorem no_ratio (hne : w ≠ z) {L : ℂ → ℂ}
    (hc : ∀ x, x ≠ z → x ≠ w → ContinuousAt L x)
    (he : ∀ x, x ≠ z → x ≠ w → Complex.exp (L x) = (w-x)/(z-x)) : False := by
  let X := fun t => z + (w-z) * around t / 2
  have hx : Continuous X := by
    unfold X
    exact continuous_const.add ((continuous_const.mul around_cont).div_const _)
  have hs (t) : 2 - around t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.sub_re,Complex.re_ofNat]
    linarith [(around t).re_le_norm,around_norm t]
  have hz (t) : X t ≠ z := by
    have hv : around t ≠ 0 := Complex.exp_ne_zero _
    simp [X,sub_ne_zero.mpr hne,hv]
  have hw (t) : X t ≠ w := by
    have hn := mul_ne_zero (sub_ne_zero.mpr hne) (Complex.slitPlane_ne_zero (hs t))
    intro h
    apply hn
    unfold X at h
    linear_combination -2 * h
  let G := fun t => Complex.log (2 - around t) - L (X t)
  apply circle_obstruction G
  · exact ((continuous_const.sub around_cont).clog hs).sub
      (continuous_iff_continuousAt.mpr fun t => (hc _ (hz t) (hw t)).comp hx.continuousAt)
  · simp [G,X,around,angle,Complex.exp_two_pi_mul_I]
  intro t
  dsimp [G]
  rw [Complex.exp_sub,he _ (hz t) (hw t),Complex.exp_log (Complex.slitPlane_ne_zero (hs t)),
    div_div_eq_mul_div,div_eq_iff (sub_ne_zero.mpr (hw t).symm)]
  unfold X
  ring

end Thesis.Enclosure

end
end

-- Source: Stage12/Split.lean
/-! # Splitting a simple closed path into two arcs with disjoint interiors -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}

def front : C(Time,Time) := ⟨halfTime,by unfold halfTime; fun_prop⟩

def back : C(Time,Time) := ⟨fun t => ⟨1-t.val/2,by constructor <;> linarith [t.2.1,t.2.2]⟩,
  by fun_prop⟩

theorem front_start : front 0 = 0 := Subtype.ext (by change (0:ℝ)/2 = 0; norm_num)
theorem back_start : back 0 = 1 := Subtype.ext (by change (1:ℝ)-0/2 = 1; norm_num)
theorem split_end : back 1 = front 1 :=
  Subtype.ext (by change (1:ℝ)-1/2 = 1/2; norm_num)

theorem front_before (t : Time) : front t < 1 := by
  change t.val/2 < (1:ℝ)
  linarith [t.2.2]

theorem different (hi : InjOn f (Iio 1)) : f (front 1) ≠ f 0 := by
  intro h
  have he := hi (front_before 1) (show (0:Time) < 1 from zero_lt_one) h
  have hh : (1:ℝ)/2 = 0 := congrArg Subtype.val he
  norm_num at hh

theorem split_all (t : Time) : t ∈ range front ∨ t ∈ range back := by
  rcases le_total t.val (1/2) with he|he
  · left
    refine ⟨⟨2*t.val,by constructor <;> linarith [t.2.1]⟩,Subtype.ext ?_⟩
    change 2*t.val/2 = t.val
    ring
  right
  refine ⟨⟨2*(1-t.val),by constructor <;> linarith [t.2.2]⟩,Subtype.ext ?_⟩
  change 1-2*(1-t.val)/2 = t.val
  ring

theorem split_disjoint (hc : f 0 = f 1) (hi : InjOn f (Iio 1))
    (ha : z ≠ f 0) (hb : z ≠ f (front 1)) :
    z ∉ range (f.comp front) ∨ z ∉ range (f.comp back) := by
  by_contra! hh
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hh
  change f (front u) = z at hu
  change f (back v) = z at hv
  rcases lt_or_eq_of_le (show back v ≤ 1 from (back v).2.2) with he|he
  · have h : u.val/2 = 1-v.val/2 :=
      congrArg Subtype.val (hi (front_before u) he (hu.trans hv.symm))
    have hu' : u = 1 := Subtype.ext (by change u.val = 1; linarith [u.2.2,v.2.2])
    exact hb (hu' ▸ hu.symm)
  rw [he,← hc] at hv
  exact ha hv.symm

end Thesis.Enclosure

end
end

-- Source: Stage12/Interior.lean
/-! # Existence of a bounded complementary component by logarithmic increments -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}

theorem increments_agree (h : ∀ z, ¬ Turn f z)
    (ha : z ∉ range (f.comp front)) (hb : z ∉ range (f.comp back)) :
    inc (f.comp front) z = inc (f.comp back) z := by
  have ho : z ∉ range f := by
    rintro ⟨t,rfl⟩
    rcases split_all t with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact ha ⟨v,rfl⟩
    exact hb ⟨v,rfl⟩
  have hl : Lift (fun t => f t - z) := by_contra fun hn => h z ⟨ho,hn⟩
  obtain ⟨G,hG,hc,he⟩ := hl
  have hr (σ : C(Time,Time)) : Along (f.comp σ) z (G ∘ σ) :=
    ⟨hG.comp σ.continuous,fun t => he _⟩
  rw [inc_eq ha (hr _),inc_eq hb (hr _)]
  simp only [Function.comp_apply,front_start,back_start,split_end,hc]

theorem turn_exists (hc : f 0 = f 1) (hi : InjOn f (Iio 1)) : ∃ z, Turn f z := by
  classical
  by_contra! h
  let A := f.comp front
  let B := f.comp back
  let L := fun z => if z ∉ range A then inc A z else inc B z
  have hA {z} (ha : z ∉ range A) : L z = inc A z := ite_eq_left ha
  have hB {z} (hb : z ∉ range B) : L z = inc B z := by
    by_cases ha : z ∉ range A
    · rw [hA ha]
      exact increments_agree h ha hb
    exact ite_eq_right ha
  apply no_ratio (different hi) (L := L)
  · intro z h₁ h₂
    rcases split_disjoint hc hi h₁ h₂ with ha|hb
    · apply (inc_cont ha).congr
      filter_upwards [(isCompact_range A.continuous).isClosed.isOpen_compl.mem_nhds ha]
        with w hw using (hA hw).symm
    apply (inc_cont hb).congr
    filter_upwards [(isCompact_range B.continuous).isClosed.isOpen_compl.mem_nhds hb]
      with w hw using (hB hw).symm
  intro z h₁ h₂
  rcases split_disjoint hc hi h₁ h₂ with ha|hb
  · rw [hA ha, exp_inc ha]
    simp [front_start]
  rw [hB hb, exp_inc hb]
  simp [back_start,split_end,hc]

theorem bounded_component (hc : f 0 = f 1) (hi : InjOn f (Iio 1)) :
    ∃ z, Inside f z := by
  obtain ⟨z,hz⟩ := turn_exists hc hi
  exact ⟨z,(jordan_winding f.continuous hc hi hz.1).mp hz.2⟩

end Thesis.Enclosure

end
end

-- Source: Stage12/Transfer.lean
/-! # Transport of enclosure by an upper half-plane automorphism -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

theorem slit_right (hz : 0 ≤ z.re) (hn : z ≠ 0) : z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  exact or_iff_not_imp_left.mpr fun he hi => hn (Complex.ext (le_antisymm (le_of_not_gt he) hz) hi)

theorem direction (b : ℝ) : ∃ J : ℂ, J ≠ 0 ∧ ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (J * den b z).re := by
  rcases le_total b 0 with hb|hb
  · exact ⟨Complex.I,Complex.I_ne_zero,fun z hz => by
      simp [den, mul_nonpos_of_nonpos_of_nonneg hb hz]⟩
  exact ⟨-Complex.I,neg_ne_zero.mpr Complex.I_ne_zero,fun z hz => by
    simp [den,mul_nonneg hb hz]⟩

theorem turn_transform (ha : 0 < a) (hf : Clear b f) (hc : f 0 = f 1)
    (hu : ∀ v, 0 ≤ (f v).im) (hz : 0 < z.im) :
    Turn (transform a b f) (twist a b z) ↔ Turn f z := by
  have hz' := den_ne b hz
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  have hd (t) : transform a b f t - twist a b z =
      (f t - z) * ((a:ℂ) / den b z / den b (f t)) := by
    rw [transform_eval _ hf,difference _ (hf t) hz']
  unfold Turn
  apply and_congr
  · apply not_congr
    apply exists_congr
    intro t
    rw [← sub_eq_zero,hd,mul_eq_zero,or_iff_left (div_ne_zero (div_ne_zero hn hz') (hf t)),sub_eq_zero]
  obtain ⟨J,hJ,hpos⟩ := direction b
  let c := J * (a:ℂ) / den b z
  have hn' : c ≠ 0 := div_ne_zero (mul_ne_zero hJ hn) hz'
  have hd' : Continuous (fun t => J * den b (f t)) := by unfold den; fun_prop
  have hs (t) := slit_right (hpos (f t) (hu t)) (mul_ne_zero hJ (hf t))
  apply not_congr
  symm
  apply lift_change ((continuous_const (y := Complex.log c)).sub (hd'.clog hs)) (by simp [hc])
  intro t
  simp only [Pi.sub_apply, Complex.exp_sub, Complex.exp_log hn',
    Complex.exp_log (mul_ne_zero hJ (hf t)),hd,c]
  field_simp [hf t]

def weight (r : ℝ) (z : ℂ) : ℝ := z.im / ‖z - (r:ℂ)‖ ^ 2

theorem weight_pos (r : ℝ) (hz : 0 < z.im) : 0 < weight r z := by
  have hn : z - (r:ℂ) ≠ 0 := sub_ne_zero.mpr fun he =>
    hz.ne' (by rw [he,Complex.ofReal_im])
  unfold weight
  positivity

theorem to_i (hz : 0 < z.im) :
    twist (weight 0 z) (-z.re / ‖z‖^2) z = Complex.I := by
  have hn : z ≠ 0 := fun he => hz.ne' (by rw [he,Complex.zero_im])
  have h₀ : ‖z‖^2 ≠ 0 := by positivity
  rw [twist,div_eq_iff (den_ne _ hz)]
  simp only [weight,Complex.ofReal_zero,sub_zero,den]
  have hs : ‖z‖ ^ 2 = z.re*z.re+z.im*z.im := by rw [Complex.sq_norm,Complex.normSq_apply]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] <;> field_simp <;> nlinarith [hs]

end Thesis.Enclosure

end
end

-- Source: Stage12/Mass.lean
/-! # From the normalization at i to enclosure at an arbitrary interior point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

theorem closed_root (x : Root) : x.val.val 0 = x.val.val 1 :=
  x.property.trans x.val.property.2.1.symm

theorem at_i (hb : Bubble g pathLaw p μ) : ordered μ (E Complex.I) = μ encloses := by
  rw [ordered,Measure.map_apply forget_cont.measurable (E_open _).measurableSet]
  apply measure_congr
  filter_upwards [hb.simple] with x hx
  exact ((E_iff (closed_root x) Complex.I).trans (turn_iff (closed_root x) hx _))

theorem origin_mass (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (hz : 0 < z.im) :
    ordered μ (E z) = ENNReal.ofReal (weight 0 z ^ shape g) * μ encloses := by
  let a := weight 0 z
  let b := -z.re / ‖z‖^2
  have ha : 0 < a := weight_pos _ hz
  have he : imageLaw a b μ (E Complex.I) = ordered μ (E z) := by
    rw [imageLaw,ordered,Measure.map_apply (image_meas a b) (E_open _).measurableSet,
        Measure.map_apply forget_cont.measurable (E_open _).measurableSet]
    apply measure_congr
    filter_upwards [clear_ae hg hg' h hb b] with x hx
    have hc : transform a b x.val.val 0 = transform a b x.val.val 1 := by
      rw [transform_eval _ hx,transform_eval _ hx,closed_root x]
    change quotientPath (transform a b x.val.val) ∈ E Complex.I ↔ quotientPath x.val.val ∈ E z
    rw [E_iff hc, E_iff (closed_root x)]
    have he' := turn_transform ha hx (closed_root x) (fun t => (x.val.property.2.2 t).1) hz
    rw [show twist a b z = Complex.I from to_i hz] at he'
    exact he'
  rw [← he,covariance hg hg' h hb ha, smul_apply,at_i hb]
  rfl

end Thesis.Enclosure

end
end

-- Source: Stage12/Translation.lean
/-! # Translation of ordered rooted measures and the enclosure mass formula -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

def plus (r : ℝ) (f : Plane) : Plane := f + ContinuousMap.const _ (r:ℂ)

theorem plus_eval (r : ℝ) (f : Plane) (v : Time) : plus r f v = f v + (r:ℂ) := rfl

theorem translated_lip (r : ℝ) :
    LipschitzWith 1 (fun p : Route => quotientPath (plus r p.path)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f k
  rw [curve_distance,NNReal.coe_one,one_mul]
  change frechet _ _ ≤ frechet _ _
  apply le_ciInf
  intro σ
  apply (frechet_le _ _ σ).trans
  unfold align
  change dist (f.path + ContinuousMap.const _ (r:ℂ))
    (k.path.comp σ.val.toContinuousMap + ContinuousMap.const _ (r:ℂ)) ≤ _
  exact (dist_add_right _ _ _).le

def shift (r : ℝ) : Curve → Curve :=
  UniformSpace.Completion.extension fun p : Route => quotientPath (plus r p.path)

theorem shift_cont (r : ℝ) : Continuous (shift r) :=
  UniformSpace.Completion.continuous_extension

theorem shift_eq (r : ℝ) (f : Plane) : shift r (quotientPath f) = quotientPath (plus r f) :=
  UniformSpace.Completion.extension_coe (translated_lip r).uniformContinuous _

def law (r : ℝ) (μ : Measure Root) := (ordered μ).map (shift r)

theorem law_map (r : ℝ) (μ : Measure Root) : law r μ = μ.map (shift r ∘ forgetSpeed) :=
  Measure.map_map (shift_cont _).measurable forget_cont.measurable

theorem law_zero (μ : Measure Root) : law 0 μ = ordered μ := by
  rw [law_map]
  apply Measure.map_congr
  filter_upwards with x
  simp [Function.comp,forgetSpeed,shift_eq,plus]

theorem plus_closed (r : ℝ) (hc : f 0 = f 1) : plus r f 0 = plus r f 1 := by
  simp [plus_eval,hc]

theorem shifted_event (r : ℝ) (hc : f 0 = f 1) (z : ℂ) :
    shift r (quotientPath f) ∈ E z ↔ quotientPath f ∈ E (z - (r:ℂ)) := by
  rw [shift_eq, E_iff (plus_closed _ hc), E_iff hc, Turn, Turn]
  have hh : (fun t => plus r f t - z) = fun t => f t - (z - (r:ℂ)) := by
    funext t
    rw [plus_eval]
    ring
  rw [hh]
  simp only [mem_range,plus_eval,eq_sub_iff_add_eq]

theorem enclosure_mass (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (r : ℝ) (hz : 0 < z.im) :
    law r μ (E z) = μ encloses * ENNReal.ofReal (weight r z ^ shape g) := by
  have hu : 0 < (z - (r:ℂ)).im := by simpa using hz
  have he : law r μ (E z) = ordered μ (E (z - (r:ℂ))) := by
    rw [law_map,ordered,Measure.map_apply ((shift_cont r).measurable.comp forget_cont.measurable)
        (E_open _).measurableSet,Measure.map_apply forget_cont.measurable (E_open _).measurableSet]
    exact measure_congr (Eventually.of_forall fun x => shifted_event r (closed_root x) z)
  rw [he, origin_mass hg hg' h hb hu,mul_comm]
  simp [weight]

end Thesis.Enclosure

end
end

-- Source: Stage12/Area.lean
/-! # The bounded interior has positive finite Euclidean area -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

def domain (x : Curve) : Set ℂ := {z | x ∈ E z}

theorem domain_open (x : Curve) : IsOpen (domain x) :=
  wind_open.preimage (continuous_const.prodMk continuous_id)

theorem domain_eq (hc : f 0 = f 1) (hi : InjOn f (Iio 1)) :
    domain (quotientPath f) = {z | Inside f z} :=
  Set.ext fun z => (E_iff hc z).trans (turn_iff hc hi z)

theorem domain_upper (hc : f 0 = f 1) (hu : ∀ t, 0 ≤ (f t).im) :
    domain (quotientPath f) ⊆ upper := by
  intro z hz
  obtain ⟨ha,hl⟩ := (E_iff hc z).mp hz
  by_contra hn
  have he := le_of_not_gt (show ¬ 0 < z.im from hn)
  let F := fun t => -Complex.I * (f t-z)
  have hF : Continuous F := by unfold F; fun_prop
  have hs (t) : F t ∈ Complex.slitPlane := by
    apply slit_right
    · simpa [F] using sub_nonneg.mpr (he.trans (hu t))
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (sub_ne_zero.mpr fun h => ha ⟨t,h⟩)
  apply hl
  refine ⟨fun t => Complex.log (F t) - Complex.log (-Complex.I),
    (hF.clog hs).sub continuous_const,by simp [F,hc],fun t => ?_⟩
  rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (hs t)),
    Complex.exp_log (neg_ne_zero.mpr Complex.I_ne_zero)]
  exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr Complex.I_ne_zero)

def planar : Measure ℂ := volume.restrict upper

def area (x : Curve) : ℝ≥0∞ := planar (domain x)

theorem area_meas : Measurable area := by
  unfold area planar
  exact measurable_measure_prodMk_left wind_open.measurableSet

theorem area_eq (hc : f 0 = f 1) (hi : InjOn f (Iio 1)) (hu : ∀ t, 0 ≤ (f t).im) :
    area (quotientPath f) = volume {z | Inside f z} := by
  rw [area,planar,Measure.restrict_apply (domain_open _).measurableSet,
    inter_eq_left.mpr (domain_upper hc hu),domain_eq hc hi]

theorem area_bounds (hc : f 0 = f 1) (hi : InjOn f (Iio 1)) (hu : ∀ t, 0 ≤ (f t).im) :
    0 < area (quotientPath f) ∧ area (quotientPath f) < ∞ := by
  rw [area_eq hc hi hu,← domain_eq hc hi]
  constructor
  · apply (domain_open (quotientPath f)).measure_pos volume
    rw [domain_eq hc hi]
    exact bounded_component hc hi
  refine lt_of_le_of_lt (measure_mono (t := closedBall (0:ℂ) ‖f‖) ?_) measure_closedBall_lt_top
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => ((E_iff hc z).mp hz).2
    (lift_far f.continuous hc (fun t => (f.norm_coe_le_norm t).trans_lt h))

end Thesis.Enclosure

end
end

-- Source: Stage12/Regular.lean
/-! # Almost sure area bounds and sigma-finiteness at every root -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

theorem shifted_simple (r : ℝ) (hi : InjOn f (Iio 1)) : InjOn (plus r f) (Iio 1) := by
  intro u hu v hv he
  exact hi hu hv (add_right_cancel (show f u + (r:ℂ) = f v + (r:ℂ) from he))

theorem shifted_upper (r : ℝ) (x : Root) (t : Time) : 0 ≤ (plus r x.val.val t).im := by
  simpa [plus_eval] using (x.val.property.2.2 t).1

theorem shifted_inside (r : ℝ) {x : Root} (hx : SimpleRoot x) (z : ℂ) :
    shift r (forgetSpeed x) ∈ E z ↔ Inside (plus r x.val.val) z := by
  rw [forgetSpeed,shift_eq,E_iff (plus_closed r (closed_root x)),
    turn_iff (plus_closed r (closed_root x)) (shifted_simple r hx)]

theorem shifted_area (r : ℝ) {x : Root} (hx : SimpleRoot x) :
    area (shift r (forgetSpeed x)) = volume {z | Inside (plus r x.val.val) z} := by
  rw [forgetSpeed,shift_eq]
  exact area_eq (plus_closed r (closed_root x)) (shifted_simple r hx) (shifted_upper r x)

theorem area_ae (hb : Bubble g pathLaw p μ) (r : ℝ) :
    ∀ᵐ x ∂law r μ, 0 < area x ∧ area x < ∞ := by
  rw [law_map]
  apply (ae_map_iff ((shift_cont r).measurable.comp forget_cont.measurable).aemeasurable
    ((measurableSet_lt measurable_const area_meas).inter
      (measurableSet_lt area_meas measurable_const))).mpr
  filter_upwards [hb.simple] with x hx
  simp only [Function.comp_apply,forgetSpeed,shift_eq]
  exact area_bounds (plus_closed r (closed_root x)) (shifted_simple r hx) (shifted_upper r x)

theorem shift_back (r : ℝ) (μ : Measure Root) : (law r μ).map (shift (-r)) = ordered μ := by
  rw [law_map,Measure.map_map (shift_cont _).measurable
    ((shift_cont _).measurable.comp forget_cont.measurable)]
  apply Measure.map_congr
  filter_upwards with x
  simp only [Function.comp_apply,forgetSpeed,shift_eq]
  congr 1
  ext1 t
  simp [plus_eval]

theorem law_sigma (hb : Bubble g pathLaw p μ) (r : ℝ) : SigmaFinite (law r μ) :=
  SigmaFinite.of_map _ (shift_cont (-r)).measurable.aemeasurable
    (by rw [shift_back]; exact hb.sigma_ordered)

end Thesis.Enclosure

end
end

-- Source: Stage12/Mark.lean
/-! # Tonelli for the enclosed Euclidean point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {ν : Measure Curve} [SFinite ν]

instance planar_sigma : SigmaFinite planar := by unfold planar; infer_instance

theorem section_meas : Measurable (fun q => ν (E q)) :=
  measurable_measure_prodMk_right wind_open.measurableSet

theorem restricted_meas : Measurable (fun q => ν.restrict (E q)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he (q : ℂ) : ν.restrict (E q) s = ν.restrict s (E q) := by
    rw [Measure.restrict_apply hs,Measure.restrict_apply (E_open q).measurableSet,inter_comm]
  simp_rw [he]
  exact section_meas

theorem conditioned_meas : Measurable (fun q => ProbabilityTheory.cond ν (E q)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [ProbabilityTheory.cond,smul_apply,smul_eq_mul]
  exact section_meas.inv.mul ((Measure.measurable_coe hs).comp restricted_meas)

theorem marked (ν : Measure Curve) [SFinite ν] :
    planar.bind (fun q => ν.restrict (E q)) = ν.withDensity area := by
  ext s hs
  rw [Measure.bind_apply hs restricted_meas.aemeasurable,withDensity_apply _ hs]
  let F : Curve → ℂ → ℝ≥0∞ := fun x q => openWind.indicator (fun _ => 1) (x,q)
  have hm : Measurable (Function.uncurry F) :=
    measurable_const.indicator wind_open.measurableSet
  have ha (x) : (∫⁻ q, F x q ∂planar) = area x := by
    have he : F x = (domain x).indicator (fun _ => 1) := by
      ext q
      by_cases h : q ∈ domain x
      · exact (indicator_of_mem (show (x,q) ∈ openWind from h) _).trans (indicator_of_mem h (fun _ => (1:ℝ≥0∞))).symm
      exact (indicator_of_notMem (show (x,q) ∉ openWind from h) _).trans (indicator_of_notMem h _).symm
    rw [he,lintegral_indicator (domain_open _).measurableSet,lintegral_const,
      Measure.restrict_apply_univ,one_mul,area]
  have hb (q) : (∫⁻ x in s, F x q ∂ν) = ν.restrict (E q) s := by
    have he : (fun x => F x q) = (E q).indicator (fun _ => 1) := by
      ext x
      by_cases h : x ∈ E q
      · exact (indicator_of_mem (show (x,q) ∈ openWind from h) _).trans (indicator_of_mem h (fun _ => (1:ℝ≥0∞))).symm
      exact (indicator_of_notMem (show (x,q) ∉ openWind from h) _).trans (indicator_of_notMem h _).symm
    rw [he,lintegral_indicator (E_open q).measurableSet,lintegral_const,
      Measure.restrict_apply_univ,one_mul,Measure.restrict_apply (E_open q).measurableSet,
      Measure.restrict_apply hs,inter_comm]
  simp_rw [← ha,← hb]
  exact (lintegral_lintegral_swap (f := F) hm.aemeasurable).symm

end Thesis.Enclosure

end
end

-- Source: Stage12/Mixture.lean
/-! # Forgetting the mark by dividing the integrated measure by area -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {ν : Measure Curve} {c : ℝ≥0∞} {l r : ℝ}

def intensity (c : ℝ≥0∞) (l r : ℝ) (q : ℂ) : ℝ≥0∞ :=
  c * ENNReal.ofReal (weight r q ^ l)

def weighted (c : ℝ≥0∞) (l r : ℝ) (ν : Measure Curve) (q : ℂ) :=
  intensity c l r q • ProbabilityTheory.cond ν (E q)

theorem weighted_meas [SFinite ν] : Measurable (weighted c l r ν) := by
  have hi : Measurable (intensity c l r) := by unfold intensity weight; fun_prop
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [weighted,smul_apply,smul_eq_mul]
  exact hi.mul ((Measure.measurable_coe hs).comp conditioned_meas)

def mixture (c : ℝ≥0∞) (l r : ℝ) (ν : Measure Curve) :=
  planar.bind (weighted c l r ν)

theorem good_mass (hc : 0 < c) (hf : c < ∞) (l r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    0 < intensity c l r q ∧ intensity c l r q < ∞ :=
  ⟨pos_iff_ne_zero.mpr (mul_ne_zero hc.ne'
      (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (weight_pos _ hq) _)).ne'),
    ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top⟩

theorem conditioned_prob {q : ℂ} (hp : 0 < ν (E q)) (hf : ν (E q) < ∞) :
    IsProbabilityMeasure (ProbabilityTheory.cond ν (E q)) := by
  constructor
  rw [ProbabilityTheory.cond,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hp.ne' hf.ne]

theorem mixture_eq [SFinite ν] (hc : 0 < c) (hf : c < ∞)
    (he : ∀ q : ℂ, 0 < q.im → ν (E q) = intensity c l r q) :
    mixture c l r ν = ν.withDensity area := by
  rw [← marked,mixture]
  ext s hs
  rw [Measure.bind_apply hs weighted_meas.aemeasurable,
    Measure.bind_apply hs restricted_meas.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem upper_open.measurableSet] with q hq
  obtain ⟨ha,hb⟩ := good_mass hc hf l r (q := q) hq
  rw [weighted,ProbabilityTheory.cond,he q hq,smul_smul,ENNReal.mul_inv_cancel ha.ne' hb.ne,
    one_smul]

theorem disintegrate [SFinite ν] (hc : 0 < c) (hf : c < ∞)
    (he : ∀ q : ℂ, 0 < q.im → ν (E q) = intensity c l r q)
    (ha : ∀ᵐ x ∂ν, 0 < area x ∧ area x < ∞) :
    ν = (mixture c l r ν).withDensity (fun x => (area x)⁻¹) := by
  rw [mixture_eq hc hf he,← withDensity_mul ν (g := fun x => (area x)⁻¹) area_meas area_meas.inv]
  symm
  refine Eq.trans (withDensity_congr_ae ?_) withDensity_one
  filter_upwards [ha] with x hx
  exact ENNReal.mul_inv_cancel hx.1.ne' hx.2.ne

end Thesis.Enclosure

end
end

-- Source: Stage12/Proposition.lean
/-! # Revised Lemma 4.3.1 for ordinary SLE bubbles -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
open Thesis.Boundary Thesis.Compactness
open Thesis.Bridge
namespace Thesis.Enclosure

variable {a b c d r s t u g : ℝ} {z w q : ℂ} {f k : Plane} {x y : Arc} {v : Time}
variable {p : ℝ → Paths → Arc} {μ : Measure Root}

/-- The pointwise normalization at i, evaluated by the Gamma function in Stage 2. -/
def constant (g : ℝ) := ENNReal.ofReal (massConstant (shape g))

/-- Test the equality of measures against any nonnegative measurable function. -/
theorem test_formula {ν : Measure Curve} [SFinite ν] {c : ℝ≥0∞} {l : ℝ}
    (hd : ν = (mixture c l r ν).withDensity (fun x => (area x)⁻¹))
    {F : Curve → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂ν) = ∫⁻ q in upper, intensity c l r q *
      ∫⁻ x, (area x)⁻¹ * F x ∂ProbabilityTheory.cond ν (E q) := by
  calc
    _ = ∫⁻ x, F x ∂(mixture c l r ν).withDensity (fun x => (area x)⁻¹) :=
      congrArg (fun η : Measure Curve => ∫⁻ x, F x ∂η) hd
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun x => (area x)⁻¹)
        from area_meas.inv) hF,mixture,Measure.lintegral_bind weighted_meas.aemeasurable
          ((show Measurable (fun x => (area x)⁻¹) from area_meas.inv).mul hF).aemeasurable]
      apply lintegral_congr
      intro q
      rw [weighted,lintegral_smul_measure]
      rfl

theorem at_root (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords pathLaw Transience.coord g p) (hb : Bubble g pathLaw p μ)
    (hm : μ encloses = constant g) (hp : 0 < μ encloses) (hf : μ encloses < ∞) (r : ℝ) :
    SigmaFinite (law r μ) ∧
    (∀ᵐ x ∂law r μ, 0 < area x ∧ area x < ∞) ∧
    (∀ q : ℂ, 0 < q.im → law r μ (E q) = constant g * ENNReal.ofReal (weight r q ^ shape g) ∧
      IsProbabilityMeasure (ProbabilityTheory.cond (law r μ) (E q))) ∧
    law r μ = (mixture (constant g) (shape g) r (law r μ)).withDensity
      (fun x => (area x)⁻¹) := by
  have hs := law_sigma hb r
  rw [hm] at hp hf
  have he (q : ℂ) (hq : 0 < q.im) :
      law r μ (E q) = intensity (constant g) (shape g) r q := by
    rw [enclosure_mass hg hg' h hb r hq,hm,intensity]
  refine ⟨hs,area_ae hb r,fun q hq => ⟨he q hq,?_⟩,disintegrate hp hf he (area_ae hb r)⟩
  have hu := good_mass hp hf (shape g) r hq
  rw [← he q hq] at hu
  exact conditioned_prob hu.1 hu.2

/-- The mass of enclosure and the equality of measures after forgetting the point.
The parameter range and ordinary Brownian driver are those of Stage 11. -/
theorem lemma_4_3_1 {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ p, PlanarChords pathLaw Transience.coord (√κ) p ∧
      ∃ μ : Measure Root, Bubble (√κ) pathLaw p μ ∧
        law 0 μ (E Complex.I) = constant (√κ) ∧ 0 < constant (√κ) ∧ constant (√κ) < ∞ ∧
        ∀ r : ℝ, SigmaFinite (law r μ) ∧
          (∀ᵐ x ∂law r μ, 0 < area x ∧ area x < ∞) ∧
          (∀ q : ℂ, 0 < q.im → law r μ (E q) =
              constant (√κ) * ENNReal.ofReal (weight r q ^ shape (√κ)) ∧
            IsProbabilityMeasure (ProbabilityTheory.cond (law r μ) (E q))) ∧
          law r μ = (mixture (constant (√κ)) (shape (√κ)) r (law r μ)).withDensity
            (fun x => (area x)⁻¹) := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨p,h,μ,hb,-,-,-,-,hm,hp,hf,-⟩ := Bridge.proposition_1_1_5 hk hk'
  have he : μ encloses = constant (√κ) := by
    rw [constant,← hm,Measure.real,ENNReal.ofReal_toReal hf.ne]
  refine ⟨p,h,μ,hb,?_,he ▸ hp,he ▸ hf,at_root hg hg' h hb he hp hf⟩
  rw [law_zero,at_i hb,he]

end Thesis.Enclosure

end
end
