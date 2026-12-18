module
public import Mathlib.Analysis.Calculus.DerivativeTest
public import SLE.Internal.Endpoint

-- Source: Stage9/Local.lean
/-! # Short-time linearization of the Loewner map at the boundary point one -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

def Quiet (b : ℝ → ℝ) (x t : ℝ) := ∀ s ∈ Icc 0 t, |b s| ≤ x^2

theorem advance (hb : Continuous b) (ht : 0 ≤ t) (z : ℂ) :
    ‖sol 1 b z t - z‖ ≤ 4*t := by
  have he := (convex_Icc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun v => field 1 b v (sol 1 b z v))
    (fun v _ => (sol_deriv 1 hb z v).hasDerivWithinAt)
    (fun v _ => field_bound 1 b v (sol 1 b z v)) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [sol_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] at he
  norm_num [L,layer] at he
  exact he

theorem offset_small (hb : Continuous b) (hq : Quiet b x t) (ht : t ≤ x^2)
    (hs : s ∈ Icc 0 t) (z : ℂ) :
    ‖(sol 1 b z s - (b s:ℂ)) - z‖ ≤ 5*x^2 := by
  rw [sub_right_comm]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith [advance hb hs.1 z,hq s hs,hs.2]

theorem quiet_safe (hb : Continuous b) (hq : Quiet b x t) (ht : t ≤ x^2)
    (hx : x ≤ 1/100) (hz : ‖z-1‖ ≤ x) : Safe 1 b z t := by
  intro s hs
  simp only [atTime,max_eq_left hs.1]
  have h₁ := norm_sub_norm_le (1:ℂ) z
  rw [norm_one,norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le z (sol 1 b z s - (b s:ℂ))
  rw [norm_sub_rev z] at h₂
  norm_num [layer]
  nlinarith [norm_nonneg (z-1),offset_small hb hq ht hs z]

theorem reciprocal_error {w : ℂ} (hw : 1/2 ≤ ‖w‖) (hd : ‖w-z‖ ≤ 5*x^2)
    (hx : x ≤ 1/100) (hz : ‖z-1‖ ≤ x) :
    ‖2/w - (4-2*z)‖ ≤ 50*x^2 := by
  have hp : 0 < ‖w‖ := by linarith
  have ha : ‖z-2‖ ≤ 2 := by
    rw [show z-2 = (z-1)-1 by ring]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have he : 2/w - (4-2*z) = 2*((z-1)^2 + (z-2)*(w-z))/w := by
    field_simp [norm_pos_iff.mp hp]
    ring
  rw [he,norm_div,div_le_iff₀ hp,norm_mul,Complex.norm_ofNat]
  have hu := norm_add_le ((z-1)^2) ((z-2)*(w-z))
  rw [norm_pow,norm_mul] at hu
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz 2,
    mul_le_mul ha hd (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul_of_nonneg_right hw (sq_nonneg x)]

end Thesis.Boundary

end
end

-- Source: Stage9/Image.lean
/-! # Image of a small boundary disk before a deterministic restart -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem image_error (hb : Continuous b) (hq : Quiet b x t) (ht : t ≤ x^2) (hp : 0 ≤ t)
    (hx : x ≤ 1/100) (hz : ‖z-1‖ ≤ x) :
    ‖G b t z - (z + (t:ℂ)*(4-2*z))‖ ≤ 50*x^2*t := by
  have hs := quiet_safe hb hq ht hx hz
  let f := fun s : ℝ => sol 1 b z s - (z + (s:ℂ)*(4-2*z))
  let D := fun s : ℝ => 2/(sol 1 b z s - (b s:ℂ)) - (4-2*z)
  have hd (s : ℝ) (hu : s ∈ Icc 0 t) : HasDerivAt f (D s) s := by
    have hr : HasDerivAt (fun v : ℝ => z + (v:ℂ)*(4-2*z)) (4-2*z) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (4-2*z)).const_add z
    exact (hs.ode hb hu).sub hr
  have hm (s : ℝ) (hu : s ∈ Icc 0 t) : ‖D s‖ ≤ 50*x^2 :=
    reciprocal_error (by rw [show (1:ℝ)/2 = layer 1 by norm_num [layer]]; exact (hs.safe_sol hu).le) (offset_small hb hq ht hu z) hx hz
  have he := (convex_Icc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := D) (fun s hu => (hd s hu).hasDerivWithinAt) hm
    (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)
  rw [hs.eq_sol hb (right_mem_Icc.mpr hp)]
  simpa [f,sol_zero,Real.norm_eq_abs,abs_of_nonneg hp] using he

def centerAt (t v : ℝ) := 1-v+2*t

theorem image_radius (hb : Continuous b) (hq : Quiet b x t) (ht : t ≤ x^2) (hp : 0 ≤ t)
    (hx : x ≤ 1/100) (hz : ‖z-1‖ ≤ x) :
    ‖(G b t z - (b t:ℂ)) - (centerAt t (b t):ℂ)‖ ≤ x * (1 - 2*t + 50*x*t) := by
  have h₀ := (norm_nonneg _).trans hz
  have ht' : 0 ≤ 1 - 2*t := by nlinarith
  rw [show (G b t z - (b t:ℂ)) - (centerAt t (b t):ℂ) =
    (G b t z - (z + (t:ℂ)*(4-2*z))) + (z-1)*((1-2*t:ℝ):ℂ) by
      simp only [centerAt,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
        Complex.ofReal_one,Complex.ofReal_ofNat]; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht']
  linarith [image_error hb hq ht hp hx hz,mul_le_mul_of_nonneg_right hz ht']

def step (u t v : ℝ) := u + ((4*u-100)*t - u*v)

theorem step_bound (hu : 100 ≤ u) (ht : 0 ≤ t) {v : ℝ} (hv : |v| ≤ (1/u)^2) :
    0 < centerAt t v ∧ 0 < step u t v ∧
    step u t v * (1/u * (1 - 2*t + 50*(1/u)*t)) ≤ centerAt t v := by
  have hp : 0 < u := by linarith
  have hx : 1/u ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) hu
  set d := 1/u
  have hd : 0 < d := by unfold d; positivity
  have he : step u t v * d = (1-v) + (4-100*d)*t := by
    unfold step d
    field_simp
    ring
  obtain ⟨hv₀,hv₁⟩ := abs_le.mp hv
  have hn : 0 < 1-v := by nlinarith
  have hm : 0 ≤ (4-100*d)*t := mul_nonneg (by linarith) ht
  refine ⟨by unfold centerAt; linarith,pos_of_mul_pos_left (by rw [he]; linarith) hd.le,?_⟩
  rw [← mul_assoc,he]
  have hh : 0 ≤ 50*d-2*v+50*d*v := by
    nlinarith [mul_nonneg hd.le (show 0 ≤ 1/10 + v by nlinarith)]
  unfold centerAt
  linarith only [mul_nonneg hh ht,mul_nonneg hm (mul_nonneg (show 0 ≤ 2-50*d by linarith) ht)]

end Thesis.Boundary

end
end

-- Source: Stage9/Touch.lean
/-! # Restart inclusion for the closed boundary target -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

/-- A closed target of radius 1/u about the boundary point 1. -/
def Touch (b : ℝ → ℝ) (u : ℝ) := ∃ s ≥ 0, ‖1-trace b s‖ ≤ 1/u

def Enter (b : ℝ → ℝ) (r : ℝ) := ∃ s ≥ 0, ‖1-trace b s‖ < r

theorem target_late (hb : Simple b) (hu : 100 ≤ u) (ht : t ≤ (1/u)^2)
    (hq : Quiet b (1/u) t) (hs : 0 ≤ s) (hz : ‖trace b s - 1‖ ≤ 1/u) : t < s := by
  by_contra! hn
  apply hb.extends_tip.exits hb.cont hs
  exact ⟨1,quiet_safe hb.cont (fun v hv => hq v ⟨hv.1,hv.2.trans hn⟩)
    (hn.trans ht) (one_div_le_one_div_of_le (by norm_num) hu) hz⟩

theorem restart_target (hb : Simple b) (hf : Simple (fresh b t))
    (hu : 100 ≤ u) (hp : 0 ≤ t) (ht : t ≤ (1/u)^2) (hq : Quiet b (1/u) t)
    (hh : Touch b u) :
    Touch (zoom (fresh b t) (centerAt t (b t))) (step u t (b t)) := by
  obtain ⟨s,hs,hz⟩ := hh
  rw [norm_sub_rev] at hz
  have hl := target_late hb hu ht hq hs hz
  obtain ⟨hc,hy,he⟩ := step_bound hu hp (hq _ (right_mem_Icc.mpr hp))
  let A := centerAt t (b t)
  have hA : 0 < A := hc
  have ha := sq_pos_of_pos hA
  have hd := div_nonneg (sub_pos.mpr hl).le ha.le
  refine ⟨_,hd,?_⟩
  have hi := image_radius hb.cont hq ht hp (one_div_le_one_div_of_le (by norm_num) hu) hz
  rw [restart_value hb hp hl hf,add_sub_cancel_left] at hi
  have hdiv (z : ℂ) : z / (A:ℂ) - 1 = (z - (A:ℂ))/(A:ℂ) := by
    rw [sub_div,div_self (Complex.ofReal_ne_zero.mpr hA.ne')]
  rw [zoom_trace hf hc hd,mul_div_cancel₀ _ ha.ne',norm_sub_rev,hdiv,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,div_le_div_iff₀ hA hy,one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hi hy.le).trans he

end Thesis.Boundary

end
end

-- Source: Stage9/Observable.lean
/-! # The boundary hitting event is a level set of the chord size -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem trace_gap (hb : Simple b) (hs : 0 ≤ s) : 0 < ‖1-trace b s‖ := by
  apply norm_pos_iff.mpr
  intro he
  rcases hs.eq_or_lt with he'|he'
  · simp [← he',hb.toGenerated.zero] at he
  have hp := hb.interior s he'
  change 0 < (trace b s).im at hp
  simp [← sub_eq_zero.mp he] at hp

theorem toTime_onto (hs : 0 ≤ s) : ∃ t : Rooted.Time, t.val < 1 ∧ toTime t.val = s := by
  have ha := div_nonneg hs (by positivity : (0:ℝ) ≤ s+1)
  have hh := (div_lt_one (by positivity : 0 < s+1)).mpr (lt_add_one s)
  refine ⟨⟨s/(s+1),ha,hh.le⟩,hh,?_⟩
  change toTime (s/(s+1)) = _
  rw [toTime,max_eq_right ha,div_eq_iff (sub_pos.mpr hh).ne']
  field_simp
  ring

theorem unit_touch (hb : Simple b) {q : Arc}
    (hq : ∀ t, q.val t = original (chord b 1 t)) (hu : 0 < u) :
    u ≤ size q ↔ Touch b u := by
  have he (v : Rooted.Time) (hv : v.val < 1) : u ≤ ‖q.val v‖ ↔
      ‖1-trace b (toTime v.val)‖ ≤ 1/u := by
    rw [hq,plane_point hb one_pos,ite_eq_left hv,Complex.ofReal_one,norm_div,norm_one,
      le_div_iff₀ (trace_gap hb (toTime_pos hv)),le_div_iff₀ hu,mul_comm]
  rw [size,← not_lt,q.val.norm_lt_iff hu,not_forall]
  constructor
  · rintro ⟨v,hv⟩
    rcases v.property.2.eq_or_lt with h|h
    · have hv' : v = 1 := Subtype.ext h
      exact (hv (by rw [hv',q.property.2.1,norm_zero]; exact hu)).elim
    exact ⟨_,toTime_pos h,(he v h).mp (le_of_not_gt hv)⟩
  rintro ⟨s,hs,hs'⟩
  obtain ⟨v,hv,hv'⟩ := toTime_onto hs
  exact ⟨v,not_lt.mpr ((he v hv).mpr (by rwa [hv']))⟩

theorem enter_iff (hu : 0 < u) (b : ℝ → ℝ) :
    Enter b (1/u) ↔ ∃ v > u, Touch b v := by
  constructor
  · rintro ⟨s,hs,hz⟩
    obtain ⟨d,hd,h⟩ := exists_between hz
    have hp := (norm_nonneg _).trans_lt hd
    refine ⟨1/d,?_,s,hs,by rw [one_div_one_div]; exact hd.le⟩
    change u < 1/d
    rw [lt_div_iff₀ hp,mul_comm]
    exact (lt_div_iff₀ hu).mp h
  rintro ⟨v,hv,s,hs,hz⟩
  exact ⟨s,hs,hz.trans_lt (one_div_lt_one_div_of_lt hu hv)⟩

def Reads (g : ℝ) (X : Paths → ℝ) (w : Paths) :=
  ∀ u > 0, u ≤ X w ↔ Touch (drive Transience.coord g w) u

theorem observable {μ : Measure Paths} (h : IsBrownianReal Transience.coord μ)
    (hg : 0 < g) (hg' : g < 2) :
    ∃ X : Paths → ℝ, Measurable X ∧ ∀ᵐ w ∂μ, Reads g X w := by
  obtain ⟨p,hp⟩ := planar_chord h hg hg' (right_mem_Ioc.mpr one_pos)
  refine ⟨fun w => size (p w),size_cont.measurable.comp hp.measurable,?_⟩
  filter_upwards [simple_ae h hg hg',hp.formula] with w hw he u hu
  exact unit_touch hw he hu

end Thesis.Boundary

end
end

-- Source: Stage9/Shift.lean
/-! # The driver at the restart and the independent future path -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

def incrementsAt (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (r : ℝ≥0) (w : Ω) :=
  B (t.toNNReal+r) w - B t.toNNReal w

theorem shifted (h : Driver P B) (t : ℝ) : Driver P (incrementsAt B t) := by
  refine ⟨fun r => (h.meas _).sub (h.meas _),h.law.shift _,fun w => ?_,fun w => ?_⟩
  · exact ((h.paths w).comp (continuous_const.add continuous_id)).sub continuous_const
  simp [incrementsAt]

def position (B : ℝ≥0 → Ω → ℝ) (g t : ℝ) (w : Ω) := drive B g w t

theorem position_meas (h : Driver P B) (g t : ℝ) : Measurable (position B g t) :=
  measurable_const.mul (h.meas _)

theorem shift_indep (h : Driver P B) (g t : ℝ) :
    IndepFun (position B g t) (sample (shifted h t)) P := by
  have hi : Indep (future B t) (MeasurableSpace.comap (raw B t) inferInstance) P :=
    (h.law.indepFun_shift t.toNNReal).comp measurable_id
      (measurable_pi_apply (⟨t.toNNReal,le_rfl⟩ : Iic t.toNNReal))
  have hm : Measurable[future B t] (sample (shifted h t)) := by
    let _ := future B t
    apply ContinuousMap.measurable_iff_eval.mpr
    intro a
    have he : Measurable[future B t] (fun w (r : ℝ≥0) => incrementsAt B t r w) :=
      Measurable.of_comap_le le_rfl
    exact (measurable_pi_apply a).comp he
  have hl : IndepFun (sample (shifted h t)) (raw B t) P :=
    indep_of_indep_of_le_left hi (measurable_iff_comap_le.mp hm)
  exact (hl.comp measurable_id (show Measurable (fun x : ℝ => g*x) from measurable_const.mul measurable_id)).symm

def joint (h : Driver P B) (g t : ℝ) (w : Ω) :=
  (position B g t w,sample (shifted h t) w)

theorem joint_preserving [IsProbabilityMeasure P] (h : Driver P B) (g t : ℝ) :
    MeasurePreserving (joint h g t) P ((P.map (position B g t)).prod (P.map (sample h))) := by
  have hm := position_meas h g t
  have hf := sample_meas (shifted h t)
  exact ⟨hm.prodMk hf,(IndepFun.map_prod_eq_prod_map_map hm.aemeasurable hf.aemeasurable
    (shift_indep h g t)).trans (by rw [same_law (shifted h t) h])⟩

end Thesis.Boundary

end
end

-- Source: Stage9/Zoom.lean
/-! # Invariance of the future path law under the random change of scale -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

def factor (t v : ℝ) := max (1/2) (centerAt t v)

theorem factor_pos (t v : ℝ) : 0 < factor t v := lt_max_of_lt_left (by norm_num)

theorem factor_eq (hu : 100 ≤ u) (ht : 0 ≤ t) {v : ℝ} (hv : |v| ≤ (1/u)^2) :
    factor t v = centerAt t v := by
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) hu
  apply max_eq_right
  unfold centerAt
  have : 0 < u := by linarith
  nlinarith [le_abs_self v,show 0 < 1/u by positivity]

def magnify (a : ℝ) (x : Paths) : Paths :=
  ⟨fun t => a⁻¹*x ((a^2).toNNReal*t),continuous_const.mul
    (x.continuous.comp (continuous_const.mul continuous_id))⟩

theorem magnify_meas (t : ℝ) :
    Measurable (Function.uncurry (fun v => magnify (factor t v))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  have hc : Continuous (fun w : ℝ × Paths => factor t w.1) := by unfold factor centerAt; fun_prop
  exact ((hc.inv₀ (fun _ => (factor_pos _ _).ne')).mul (continuous_snd.eval
    ((continuous_real_toNNReal.comp (hc.pow 2)).mul (continuous_const (y := s))))).measurable

theorem magnify_preserving (h : Driver P B) (ha : 0 < a) :
    (P.map (sample h)).map (magnify a) = P.map (sample h) := by
  have hm : Measurable (magnify a) :=
    ContinuousMap.measurable_iff_eval.mpr fun t =>
      measurable_const.mul (ContinuousMap.measurable_eval _)
  rw [Measure.map_map hm (sample_meas h)]
  exact same_law (scaled_driver h ha) h

def draw (h : Driver P B) (g t : ℝ) (w : Ω) :=
  magnify (factor t (position B g t w)) (sample (shifted h t) w)

theorem draw_preserving [IsProbabilityMeasure P] (h : Driver P B) (g t : ℝ) :
    MeasurePreserving (fun w => (position B g t w,draw h g t w)) P
      ((P.map (position B g t)).prod (P.map (sample h))) := by
  exact ((MeasurePreserving.id (P.map (position B g t))).skew_product
    (magnify_meas t) (Eventually.of_forall fun _ => magnify_preserving h
      (factor_pos _ _))).comp (joint_preserving h g t)

theorem draw_law [IsProbabilityMeasure P] (h : Driver P B) (g t : ℝ) :
    MeasurePreserving (draw h g t) P (P.map (sample h)) := by
  exact measurePreserving_snd.comp (draw_preserving h g t)

theorem draw_drive (h : Driver P B) (g : ℝ) (ht : 0 ≤ t) (w : Ω) :
    drive Transience.coord g (draw h g t w) =
      zoom (fresh (drive B g w) t) (factor t (position B g t w)) := by
  rw [fresh_drive _ _ _ ht]
  exact rescale_drive (incrementsAt B t) _ _ _

end Thesis.Boundary

end
end

-- Source: Stage9/Tail.lean
/-! # Closed upper tails and independent thresholds -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {μ : Measure Paths} {X : Paths → ℝ}

def probTail (μ : Measure Paths) (X : Paths → ℝ) (u : ℝ) := μ.real {w | u ≤ X w}

theorem tail_anti [IsFiniteMeasure μ] (X : Paths → ℝ) : Antitone (probTail μ X) :=
  fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)

theorem tail_zero [IsFiniteMeasure μ] (hm : Measurable X) :
    Tendsto (probTail μ X) atTop (𝓝 0) := by
  let S (n : ℕ) := {w | (n:ℝ) ≤ X w}
  have h : Antitone S := fun m n h w hw =>
    (show (m:ℝ) ≤ n from Nat.cast_le.mpr h).trans (show (n:ℝ) ≤ X w from hw)
  have he : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨n,hn⟩ := exists_nat_gt (X w)
    exact hn.not_ge (mem_iInter.mp hw n)
  have hl := tendsto_measure_iInter_atTop (μ := μ)
    (fun _ => (measurableSet_le measurable_const hm).nullMeasurableSet) h ⟨0,measure_ne_top _ _⟩
  have hv := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hl
  rw [he,measure_empty,ENNReal.toReal_zero] at hv
  refine tendsto_order.mpr ⟨fun _ hy => Eventually.of_forall fun _ =>
    hy.trans_le measureReal_nonneg,fun y hy => ?_⟩
  obtain ⟨n,hn⟩ := (hv.eventually (gt_mem_nhds hy)).exists
  exact (eventually_ge_atTop (n:ℝ)).mono fun _ hx => (tail_anti X hx).trans_lt hn

theorem tail_usc [IsFiniteMeasure μ] (hm : Measurable X) :
    UpperSemicontinuous (probTail μ X) := by
  intro u y hy
  let S (n : ℕ) := {w | u - layer n ≤ X w}
  have h : Antitone S := by
    intro m n hmn w hw
    exact le_trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (show (m:ℝ)+1 ≤ n+1 by gcongr)) u) hw
  have he : (⋂ n, S n) = {w | u ≤ X w} := by
    ext w
    rw [mem_iInter]
    constructor
    · intro hw
      by_contra hn
      have hp : X w < u := lt_of_not_ge hn
      obtain ⟨n,hz⟩ := exists_ix _ (sub_pos.mpr hp)
      linarith [show u - layer n ≤ X w from hw n]
    exact fun hw n => (sub_le_self u (layer_pos n).le).trans hw
  have hl := tendsto_measure_iInter_atTop (μ := μ)
    (fun _ => (measurableSet_le measurable_const hm).nullMeasurableSet) h ⟨0,measure_ne_top _ _⟩
  have hv := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hl
  rw [he] at hv
  obtain ⟨n,hn⟩ := (hv.eventually (gt_mem_nhds (show probTail μ X u < y from hy))).exists
  filter_upwards [le_mem_nhds (sub_lt_self u (layer_pos n))] with v hv
  exact (tail_anti X hv).trans_lt hn

theorem product_tail [IsFiniteMeasure P] [IsProbabilityMeasure μ] (hm : Measurable X)
    {V : Ω → ℝ} {Z : Ω → Paths} (hv : Measurable V)
    (hh : MeasurePreserving (fun w => (V w,Z w)) P ((P.map V).prod μ))
    {Y : ℝ → ℝ} (hy : Measurable Y) :
    P.real {w | Y (V w) ≤ X (Z w)} = ∫ w, probTail μ X (Y (V w)) ∂P := by
  let S := {p : ℝ × Paths | Y p.1 ≤ X p.2}
  have hs : MeasurableSet S := measurableSet_le (hy.comp measurable_fst) (hm.comp measurable_snd)
  have he (x : ℝ) : (∫ y, S.indicator (1 : ℝ × Paths → ℝ) (x,y) ∂μ) =
      probTail μ X (Y x) := by
    have he' : (fun y => S.indicator (1 : ℝ × Paths → ℝ) (x,y)) =
        {y | Y x ≤ X y}.indicator (1 : Paths → ℝ) := by
      ext y
      simp [S,Set.indicator]
    rw [he']
    exact integral_indicator_one (measurableSet_le measurable_const hm)
  have hi : Integrable (S.indicator (1 : ℝ × Paths → ℝ)) ((P.map V).prod μ) :=
    (integrable_const (1:ℝ)).indicator hs
  change P.real ((fun w => (V w,Z w)) ⁻¹' S) = _
  rw [measureReal_def,hh.measure_preimage hs.nullMeasurableSet,← measureReal_def,
    ← integral_indicator_one hs,integral_prod _ hi]
  simp_rw [he]
  exact integral_map hv.aemeasurable ((tail_anti X).measurable.comp hy).aestronglyMeasurable

end Thesis.Boundary

end
end

-- Source: Stage9/Restart.lean
/-! # One-step inequality for a closed boundary hit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {μ : Measure Paths} {X : Paths → ℝ}

def failure (B : ℝ≥0 → Ω → ℝ) (g u t : ℝ) :=
  {w | ¬ Quiet (drive B g w) (1/u) t}

theorem draw_reads [IsProbabilityMeasure P] (h : Driver P B) (t : ℝ)
    (he : ∀ᵐ w ∂P.map (sample h), Reads g X w) :
    ∀ᵐ w ∂P, Reads g X (draw h g t w) := by
  have hd := draw_law h g t
  rw [← hd.map_eq] at he
  exact ae_of_ae_map hd.measurable.aemeasurable he

theorem restart_ineq [IsProbabilityMeasure P] (h : Driver P B) (hg : 0 < g) (hg' : g < 2)
    (hm : Measurable X) (he : ∀ᵐ w ∂P.map (sample h), Reads g X w)
    (hu : 100 ≤ u) (hp : 0 ≤ t) (ht : t ≤ (1/u)^2) :
    probTail (P.map (sample h)) X u ≤ P.real (failure B g u t) +
      ∫ w, probTail (P.map (sample h)) X (step u t (position B g t w)) ∂P := by
  have hs : Measurable (step u t) := by unfold step; fun_prop
  rw [← product_tail hm (position_meas h g t) (draw_preserving h g t) hs]
  apply le_trans _ (measureReal_union_le _ _)
  rw [probTail,measureReal_def,Measure.map_apply (sample_meas h)
    (measurableSet_le measurable_const hm)]
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [ae_of_ae_map (sample_meas h).aemeasurable he,draw_reads h t he,
    simple_ae h.law hg hg',simple_ae (shifted h t).law hg hg'] with w hw hd hb hf
  intro hw'
  by_cases hq : Quiet (drive B g w) (1/u) t
  · right
    have hy := hq _ (right_mem_Icc.mpr hp)
    have hs := (step_bound hu hp hy).2.1
    apply (hd _ hs).mpr
    rw [draw_drive h g hp,position,factor_eq hu hp hy]
    have hf' : Simple (fresh (drive B g w) t) := by
      rw [fresh_drive B g w hp]
      exact hf
    exact restart_target hb hf' hu hp ht hq ((hw u (by linarith)).mp hw')
  exact Or.inl hq

end Thesis.Boundary

end
end

-- Source: Stage9/Fourth.lean
/-! # Fourth moments under Brownian scaling -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

def gaussianFourth := ∫ z : ℝ, z^4 ∂gaussianReal 0 1

theorem fourth [IsProbabilityMeasure P] (h : Driver P B) (ht : 0 < t) :
    Integrable (fun w => raw B t w ^ 4) P ∧
      (∫ w, raw B t w ^ 4 ∂P) = t^2 * gaussianFourth := by
  have hl := ((h.law.smul (Real.toNNReal_pos.mpr ht).ne').hasLaw_eval 1)
  simp only [mul_one,Real.coe_toNNReal t ht.le] at hl
  let V := fun w => (√t)⁻¹ * raw B t w
  have hv : HasLaw V (gaussianReal 0 1) P := hl
  have he : (fun w => raw B t w ^ 4) = (fun w => t^2 * (V w)^4) := by
    funext w
    have hh : raw B t w = √t * V w := by
      unfold V
      rw [mul_inv_cancel_left₀ (by positivity : √t ≠ 0)]
    calc
      _ = (√t * V w)^4 := congrArg (· ^ (4:ℕ)) hh
      _ = _ := by rw [mul_pow,show (√t)^4 = ((√t)^2)^2 by ring,sq_sqrt ht.le]
  have hm : MemLp (id : ℝ → ℝ) (↑(4:ℕ)) (gaussianReal 0 1) :=
    (HasLaw.id (μ := gaussianReal 0 1)).hasGaussianLaw.memLp (by finiteness)
  have hf : Integrable (fun z : ℝ => z^4) (gaussianReal 0 1) := by
    simpa only [id_eq,Real.norm_eq_abs,show ∀ z : ℝ, |z|^4 = z^4 from fun z => by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]]
      using hm.integrable_norm_pow (by decide)
  rw [he,integral_const_mul]
  exact ⟨(hv.integrable_comp hf).const_mul _,congrArg (t^2 * ·)
    (hv.integral_comp hf.aestronglyMeasurable)⟩

end Thesis.Boundary

end
end

-- Source: Stage9/Stop.lean
/-! # A fourth-order bound for a stopped Brownian excursion -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
theorem stopped_tail [IsProbabilityMeasure P] (h : Driver P B) (ht : 0 < t) (ht' : t < 1)
    (ha : 0 < a) {U : Ω → ℝ} (hu : IsStoppingTime (past B h.meas) (time U))
    (hb : ∀ w, U w ∈ Icc 0 1) (he : ∀ w, U w ≤ t → a ≤ |raw B (U w) w|) :
    P.real {w | U w ≤ t} ≤ gaussianFourth/a^4 * t^2 := by
  let M := fun s w => raw B s w ^2 - (s.toNNReal:ℝ)
  have hM : Martingale M (past B h.meas) P := square_martingale h.law h.meas
  have hC : ∀ᵐ w ∂P, Continuous (fun t => M t w) := Eventually.of_forall fun w =>
    ((h.cont w).pow 2).sub (NNReal.continuous_coe.comp continuous_real_toNNReal)
  obtain ⟨hi,ho⟩ := optional hM hC hu hb
  let A := {w | U w ≤ t}
  have hA : MeasurableSet[(past B h.meas) t] A := by
    simpa only [time,WithTop.coe_le_coe] using hu.measurableSet_le t
  have hA' : MeasurableSet[hu.measurableSpace] A := by
    simpa only [time,WithTop.coe_le_coe] using hu.measurableSet_le' t
  have hEq := (ho A hA').trans (hM.setIntegral_eq (show t ≤ 1+1 by linarith) hA).symm
  have hlow : P.real A * (a^2-t) ≤ ∫ w in A, M (U w) w ∂P := by
    rw [←smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
      ((past B h.meas).le t _ hA)
    intro w hw
    unfold M
    rw [Real.coe_toNNReal _ (hb w).1]
    nlinarith [he w hw,sq_abs (raw B (U w) w),show U w ≤ t from hw]
  rw [hEq] at hlow
  obtain ⟨hf,heq⟩ := fourth h ht
  have hupper : (∫ w in A, 2*a^2 * (M t w + t) - a^4 ∂P) ≤
      ∫ w in A, raw B t w ^4 ∂P := by
    apply integral_mono (((hM.integrable t).add (integrable_const t)).const_mul
      (2*a^2) |>.sub (integrable_const _)).integrableOn hf.integrableOn
    intro w
    simp only [Pi.sub_apply,Pi.add_apply,M,
      Real.coe_toNNReal _ ht.le]
    nlinarith [sq_nonneg ((raw B t w)^2-a^2)]
  have hmt : Integrable (fun w => M t w + t) P := (hM.integrable t).add (integrable_const t)
  rw [integral_sub (hmt.const_mul (2*a^2)).integrableOn
      (integrable_const _), integral_const_mul, integral_add (hM.integrable t).integrableOn
      (integrable_const _), setIntegral_const, setIntegral_const, smul_eq_mul,smul_eq_mul] at hupper
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < a^4)]
  calc
    _ ≤ ∫ w in A, raw B t w ^4 ∂P := by
      change P.real A * a^4 ≤ _
      linarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg a),hupper]
    _ ≤ ∫ w, raw B t w ^4 ∂P := setIntegral_le_integral hf
      (Eventually.of_forall fun _ => by positivity)
    _ = _ := by rw [heq,mul_comm]

end Thesis.Boundary

end
end

-- Source: Stage9/Failure.lean
/-! # The discarded initial paths have probability of order at most t² -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
theorem strip_iff (ha : 0 < a) (v : ℝ) :
    strip (1 - |v|/a/2) ≤ layer 1 ↔ a ≤ |v| := by
  rw [strip,min_le_iff,← one_le_div ha]
  norm_num [layer]
  constructor
  · rintro (hv|hv)
    · linarith
    · linarith [div_nonneg (abs_nonneg v) ha.le,Real.two_le_pi]
  · intro hv
    left
    linarith

theorem failure_bound [IsProbabilityMeasure P] (h : Driver P B) (hg : 0 < g) (hu : 100 ≤ u) :
    ∃ C : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, P.real (failure B g u t) ≤ C*t^2 := by
  have hp : 0 < u := by linarith
  let a := (1/u)^2/g
  have ha : 0 < a := by unfold a; positivity
  let f := fun s w => 1 - |raw B s w|/a/2
  have hc (w) : Continuous (fun s => f s w) :=
    continuous_const.sub ((h.cont w).abs.div_const a |>.div_const 2)
  have hf : StronglyAdapted (past B h.meas) f := fun s =>
    (measurable_const.sub ((continuous_abs.measurable.comp (adapted_raw h.meas s).measurable).div_const a |>.div_const 2)).stronglyMeasurable
  let U := gate f 1
  have hb (w) : U w ∈ Icc 0 1 := by simpa only [Nat.cast_one,U,gate] using first_bounds (hc w) 1
  refine ⟨gaussianFourth/a^4,fun t ht => ?_⟩
  have ht' : t < (↑(1:ℕ) : ℝ) := by simpa using ht.2
  have he (w) (hw : U w ≤ t) : a ≤ |raw B (U w) w| := by
    rcases first_mem (hc w) 1 with hh|hh
    · exact (ht'.not_ge (hh ▸ hw)).elim
    · exact (strip_iff ha _).mp hh.2
  refine le_trans (measureReal_mono ?_) (stopped_tail h ht.1 ht.2 ha (stopping_gate hf hc 1) hb he)
  intro w hw
  apply (first_iff (hc w) ht').mpr
  change ¬ (∀ s ∈ Icc 0 t, |drive B g w s| ≤ (1/u)^2) at hw
  push Not at hw
  obtain ⟨s,hs,hv⟩ := hw
  rw [drive,abs_mul,abs_of_pos hg] at hv
  exact ⟨s,hs,(strip_iff ha _).mpr ((div_le_iff₀' hg).mpr hv.le)⟩

end Thesis.Boundary

end
end

-- Source: Stage9/Quadratic.lean
/-! # A local quadratic test and a global quartic error -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {u L D c : ℝ} {q F G : ℝ → ℝ}

theorem quadratic_test (hF : ∀ᶠ v in 𝓝 u, HasDerivAt F (G v) v)
    (hG : HasDerivAt G D u) (hc : D/2 < c) :
    ∀ᶠ v in 𝓝 u, F v ≤ F u + G u*(v-u) + c*(v-u)^2 := by
  let H := fun v => F v - G u*(v-u) - c*(v-u)^2
  let J := fun v => G v - G u - 2*c*(v-u)
  have hj : ∀ᶠ v in 𝓝 u, HasDerivAt H (J v) v := by
    filter_upwards [hF] with v hv
    have hd := (hasDerivAt_id' v).sub_const u
    convert (hv.sub (hd.const_mul (G u))).sub ((hd.pow 2).const_mul c) using 1
    simp [J]
    ring
  have hh := hj.self_of_nhds
  have h2 : HasDerivAt J (D-2*c) u := by
    have ht := (hG.sub_const (G u)).sub (((hasDerivAt_id' u).sub_const u).const_mul (2*c))
    rw [mul_one] at ht
    exact ht
  have he : deriv H =ᶠ[𝓝 u] J := hj.mono fun v hv => hv.deriv
  have hmax : IsLocalMax H u := isLocalMax_of_deriv_deriv_neg
    (by rw [(h2.congr_of_eventuallyEq he).deriv]; linarith)
    (by rw [hh.deriv]; simp [J]) hh.continuousAt
  filter_upwards [show ∀ᶠ v in 𝓝 u, H v ≤ H u from hmax] with v hv
  simp only [H,sub_self,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hv
  linarith

theorem global_test (hq : ∀ v, q v ∈ Icc 0 1)
    (ht : ∀ᶠ v in 𝓝 u, q v ≤ q u + L*(v-u) + c*(v-u)^2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, q v ≤ q u + L*(v-u) + c*(v-u)^2 + K*(v-u)^4 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ht
  let A := (1+L^2)/δ^4
  let B := (1+|c|)/δ^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨A+B,add_nonneg ha hb,fun v => ?_⟩
  by_cases hv : v ∈ ball u δ
  · exact (hd hv : q v ≤ q u + L*(v-u) + c*(v-u)^2).trans (le_add_of_nonneg_right
      (mul_nonneg (add_nonneg ha hb) (by positivity)))
  rw [mem_ball,Real.dist_eq,not_lt] at hv
  have hδ2 : δ^2 ≤ (v-u)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hv 2
  have hδ4 : δ^4 ≤ (v-u)^4 := by
    simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg δ) hδ2 2
  have h1 : 1+L^2 ≤ A*(v-u)^4 := calc
    _ = A*δ^4 := (div_mul_cancel₀ _ (by positivity : δ^4 ≠ 0)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ4 ha
  have h2 : 1+|c| ≤ B*(v-u)^2 := calc
    _ = B*δ^2 := (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ2 hb
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg (v-u)),
    mul_le_mul_of_nonneg_right (neg_le_abs c) (sq_nonneg (v-u)),(hq u).1,(hq v).2,
    sq_nonneg (L+(v-u)),sq_nonneg L,sq_nonneg (v-u)]

end Thesis.Boundary

end
end

-- Source: Stage9/Power.lean
/-! # A strict comparison function at the boundary exponent -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {u g A : ℝ} {q : ℝ → ℝ}

def powerTest (A p v : ℝ) := A*(v+100)^p

theorem power_deriv (A p : ℝ) (hu : 0 < u+100) :
    HasDerivAt (powerTest A p) (powerTest (A*p) (p-1) u) u := by
  have hd := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).comp u
    ((hasDerivAt_id' u).add_const 100)).const_mul A
  rw [mul_one,← mul_assoc] at hd
  exact hd

theorem power_drift (hu : 100 ≤ u) (hg : 0 < g) (hg' : g < 2) (ha : 0 < A) :
    (4*u-100) * powerTest (A * -shape g) (-shape g - 1) u + (u*g)^2 *
      (powerTest (A * -shape g * (-shape g - 1)) (-shape g - 1 - 1) u / 2) < 0 := by
  have hp : 0 < u+100 := by linarith
  have hq : 0 < shape g := by linarith [shape_gt hg hg']
  have he : g^2 * (shape g + 1) = 8 := by
    unfold shape
    field_simp
    ring
  have hw : (u+100)^(-shape g-1) = (u+100)^(-shape g-1-1) * (u+100) := by
    rw [← Real.rpow_add_one hp.ne',sub_add_cancel]
  unfold powerTest
  rw [hw]
  calc
    _ = A * shape g * (u+100)^(-shape g-1-1) * (10000-300*u) := by
      linear_combination (A * shape g * (u+100)^(-shape g-1-1) * u^2/2) * he
    _ < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem touching_power (hu : 100 ≤ u) (hg : 0 < g) (hg' : g < 2) (ha : 0 < A)
    (hq : ∀ v, q v ∈ Icc 0 1)
    (hm : IsLocalMax (fun v => q v - powerTest A (-shape g) v) u) :
    ∃ L c K : ℝ, (4*u-100)*L + (u*g)^2*c < 0 ∧ 0 ≤ K ∧
      ∀ v, q v ≤ q u + L*(v-u) + c*(v-u)^2 + K*(v-u)^4 := by
  let G := powerTest (A * -shape g) (-shape g - 1)
  let D := powerTest (A * -shape g * (-shape g - 1)) (-shape g - 1 - 1) u
  have hd : (4*u-100)*G u + (u*g)^2*(D/2) < 0 := power_drift hu hg hg' ha
  have hp : 0 < (u*g)^2 := by
    have : 0 < u := by linarith
    positivity
  obtain ⟨c,hc,hc'⟩ := exists_between (show D/2 < -((4*u-100)*G u)/(u*g)^2 from
    (lt_div_iff₀' hp).mpr (by linarith))
  have hF : ∀ᶠ v in 𝓝 u, HasDerivAt (powerTest A (-shape g)) (G v) v := by
    filter_upwards [lt_mem_nhds (show 0 < u by linarith)] with v hv
    exact power_deriv _ _ (by linarith)
  have hG : HasDerivAt G D u := power_deriv _ _ (by linarith)
  have ht : ∀ᶠ v in 𝓝 u, q v ≤ q u + G u*(v-u) + c*(v-u)^2 := by
    filter_upwards [quadratic_test hF hG hc,show ∀ᶠ v in 𝓝 u,
      q v - powerTest A (-shape g) v ≤ q u - powerTest A (-shape g) u from hm] with v hv hw
    linarith
  obtain ⟨K,hk,hh⟩ := global_test hq ht
  exact ⟨G u,c,K,by linarith [(lt_div_iff₀' hp).mp hc'],hk,hh⟩

end Thesis.Boundary

end
end

-- Source: Stage9/Polynomial.lean
/-! # Integrating the comparison polynomial against a Brownian step -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
theorem quartic_jump {k l v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (k*t-l*v)^4 ≤ 8*(k^4*t^2 + l^4*v^4) := by
  have hh : (k*t-l*v)^2 ≤ 2*((k*t)^2+(l*v)^2) := by nlinarith [sq_nonneg (k*t+l*v)]
  have ht2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have ht4 : t^4 ≤ t^2 := by nlinarith [sq_nonneg t]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2, sq_nonneg ((k*t)^2-(l*v)^2),
    mul_le_mul_of_nonneg_left ht4 (show 0 ≤ k^4 by positivity)]

def polynomial (a b c d v : ℝ) := a + b*v + c*v^2 + d*v^4

theorem mean_polynomial [IsProbabilityMeasure P] (h : Driver P B) (ht : 0 < t)
    (a b c d : ℝ) :
    Integrable (fun w => polynomial a b c d (raw B t w)) P ∧
    (∫ w, polynomial a b c d (raw B t w) ∂P) = a + c*t + d*(t^2*gaussianFourth) := by
  obtain ⟨h1,hz,h2,he⟩ := moments h ht.le
  obtain ⟨h4,hf⟩ := fourth h ht
  have hab : Integrable (fun w => a+b*raw B t w) P :=
    (integrable_const a).add (h1.const_mul b)
  have habc : Integrable (fun w => a+b*raw B t w+c*(raw B t w)^2) P :=
    hab.add (h2.const_mul c)
  refine ⟨habc.add (h4.const_mul d),?_⟩
  unfold polynomial
  rw [integral_add habc (h4.const_mul d), integral_add hab (h2.const_mul c),
    integral_add (integrable_const a) (h1.const_mul b), integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul, hz,he,hf]
  simp

theorem mean_jump [IsProbabilityMeasure P] (h : Driver P B) (ht : t ∈ Ioo (0:ℝ) 1)
    {q : ℝ → ℝ} (hm : Measurable q) (hq : ∀ v, q v ∈ Icc 0 1)
    {L c K : ℝ} (hk : 0 ≤ K)
    (hj : ∀ v, q v ≤ q u + L*(v-u) + c*(v-u)^2 + K*(v-u)^4) (k l : ℝ) :
    (∫ w, q (u+(k*t-l*raw B t w)) ∂P) ≤ q u + (k*L + l^2*c)*t +
      (c*k^2 + 8*K*(k^4+l^4*gaussianFourth))*t^2 := by
  have hm' : Measurable (fun w => q (u+(k*t-l*raw B t w))) :=
    hm.comp (measurable_const.add (measurable_const.sub (measurable_const.mul (h.meas _))))
  have hi : Integrable (fun w => q (u+(k*t-l*raw B t w))) P := by
    refine (integrable_const (1:ℝ)).mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hq _).1]
    exact (hq _).2
  obtain ⟨hi',he⟩ := mean_polynomial h ht.1 (q u+L*(k*t)+c*(k*t)^2+8*K*k^4*t^2)
    (-L*l-2*c*k*t*l) (c*l^2) (8*K*l^4)
  refine (integral_mono hi hi' ?_).trans (he.le.trans (le_of_eq (by ring)))
  intro w
  refine (hj _).trans ?_
  unfold polynomial
  linarith only [mul_le_mul_of_nonneg_left (quartic_jump (k := k) (l := l)
    (v := raw B t w) ht) hk]

end Thesis.Boundary

end
end

-- Source: Stage9/Maximum.lean
/-! # The Brownian restart excludes a local maximum against a strict test -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {μ : Measure Paths} {X : Paths → ℝ}

theorem no_maximum [IsProbabilityMeasure P] (h : Driver P B) (hg : 0 < g) (hg' : g < 2)
    (hm : Measurable X) (he : ∀ᵐ w ∂P.map (sample h), Reads g X w)
    (hu : 100 ≤ u) (ha : 0 < a) :
    ¬ IsLocalMax (fun v => probTail (P.map (sample h)) X v - powerTest a (-shape g) v) u := by
  have : IsProbabilityMeasure (P.map (sample h)) :=
    ((coord_brownian h).hasLaw_eval 0).isProbabilityMeasure
  let q := probTail (P.map (sample h)) X
  have hq (v) : q v ∈ Icc 0 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  intro hmax
  obtain ⟨L,c,K,hd,hk,hj⟩ := touching_power hu hg hg' ha hq hmax
  obtain ⟨C,hC⟩ := failure_bound h hg hu
  let k := 4*u-100
  let l := u*g
  let m := k*L + l^2*c
  let D := C + (c*k^2 + 8*K*(k^4+l^4*gaussianFourth))
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ m + D*t := by
    have hp : 0 < u := by linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0:ℝ) < 1 by norm_num)),mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show 0 < (1/u)^2 by positivity))] with t ht ht' ht''
    have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨ht,ht'⟩
    have hs := restart_ineq h hg hg' hm he hu ht0.1.le (le_of_lt ht'')
    have hi := mean_jump h ht0 (tail_anti X).measurable hq hk hj k l
    have hr : q u ≤ P.real (failure B g u t) + ∫ w, q (u+(k*t-l*raw B t w)) ∂P := by
      simpa only [q,step,k,l,position,drive,mul_assoc] using hs
    apply nonneg_of_mul_nonneg_left _ ht0.1
    unfold m D
    linarith only [hr,hC t ht0,hi]
  have htend : Tendsto (fun t => m + D*t) (𝓝[>] (0:ℝ)) (𝓝 m) := by
    simpa using (show Continuous (fun t => m+D*t) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
  exact (not_le.mpr hd) (ge_of_tendsto htend hh)

end Thesis.Boundary

end
end

-- Source: Stage9/Comparison.lean
/-! # Monotonicity of the shifted and normalized closed-hit probability -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {p : ℝ} {q : ℝ → ℝ}

theorem shifted_antitone (hanti : Antitone q) (hq : ∀ v, 0 ≤ q v)
    (hz : Tendsto q atTop (𝓝 0)) (hc : UpperSemicontinuous q)
    (hn : ∀ u ≥ 100, ∀ A > 0, ¬ IsLocalMax (fun v => q v - powerTest A (-p) v) u) :
    AntitoneOn (fun u => (u+100)^p * q u) (Ici 100) := by
  intro a ha v _ hav
  change 100 ≤ a at ha
  change (v+100)^p * q v ≤ (a+100)^p * q a
  let A := (a+100)^p * q a
  have hap : 0 < a+100 := by linarith
  have hvp : 0 < v+100 := by linarith
  have hv : 0 < (v+100)^p := by positivity
  by_contra! hlt
  have hA : 0 < A := by
    have hpos : 0 < q v := pos_of_mul_pos_right
      ((mul_nonneg (Real.rpow_nonneg hap.le p) (hq a)).trans_lt hlt) hv.le
    exact mul_pos (by positivity) (hpos.trans_le (hanti hav))
  let F := powerTest A (-p)
  have hfa : F a = q a := by
    unfold F powerTest A
    rw [Real.rpow_neg hap.le,mul_comm _ (q a),mul_inv_cancel_right₀ (by positivity)]
  have hfv : F v < q v := by
    unfold F powerTest
    rw [Real.rpow_neg hvp.le,← div_eq_mul_inv,div_lt_iff₀' hv]
    exact hlt
  let f := fun t => q t - F t
  have hp : 0 < f v := sub_pos.mpr hfv
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop v).and (hz.eventually (gt_mem_nhds hp))).exists
  have hfr : f R < f v := by
    have hpp : 0 < R+100 := by linarith
    exact (sub_le_self _ (show 0 ≤ F R from
      mul_nonneg hA.le (Real.rpow_nonneg hpp.le _))).trans_lt hR'
  have cF : ContinuousOn F (Icc a R) := by
    intro x hx
    exact (power_deriv _ _ (show 0 < x+100 by linarith [hx.1])).continuousAt.continuousWithinAt
  have cf : UpperSemicontinuousOn f (Icc a R) := by
    simp only [f,sub_eq_add_neg]
    exact (hc.upperSemicontinuousOn _).add cF.neg.upperSemicontinuousOn
  have hvr : v ∈ Icc a R := ⟨hav,hR.le⟩
  obtain ⟨x,hx,hm⟩ := cf.exists_isMaxOn ⟨v,hvr⟩ isCompact_Icc
  have hh : f v ≤ f x := hm hvr
  have hl : a < x := hx.1.lt_of_ne (by
    intro he
    rw [← he] at hh
    exact (hp.trans_le hh).ne (by simp [f,hfa]))
  have hr : x < R := hx.2.lt_of_ne (by
    intro he
    rw [he] at hh
    exact hfr.not_ge hh)
  exact hn x (ha.trans hx.1) A hA (hm.isLocalMax (Icc_mem_nhds hl hr))

end Thesis.Boundary

end
end

-- Source: Stage9/Limit.lean
/-! # A finite common limit for strict and closed Brownian tails -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {μ : Measure Paths} {X : Paths → ℝ}
variable {p C : ℝ} {q : ℝ → ℝ}

theorem unshift (ha : 0 ≤ a)
    (hl : Tendsto (fun u : ℝ => (u+a)^p * q u) atTop (𝓝 C)) :
    Tendsto (fun u : ℝ => u^p * q u) atTop (𝓝 C) := by
  have ht : Tendsto (fun u : ℝ => u+a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hr : Tendsto (fun u : ℝ => u/(u+a)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_div_atTop a)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hp : 0 < u+a := by linarith
    field_simp
    ring
  have h := (hr.rpow_const (p := p) (Or.inl one_ne_zero)).mul hl
  rw [Real.one_rpow,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hp : 0 < u+a := by linarith
  rw [Real.div_rpow hu.le hp.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem limit_from_shift (ha : AntitoneOn (fun u => (u+100)^p * q u) (Ici 100))
    (hq : ∀ u, 0 ≤ q u) :
    ∃ C : ℝ, Tendsto (fun u : ℝ => u^p * q u) atTop (𝓝 C) := by
  let f := fun u : ℝ => (max u 100 + 100)^p * q (max u 100)
  have hf : Antitone f := fun x y hxy => ha (le_max_right x 100) (le_max_right y 100)
    (max_le_max hxy le_rfl)
  have hb : BddBelow (range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (by linarith [le_max_right u (100:ℝ)]) _) (hq _)
  refine ⟨_,unshift (a := 100) (by norm_num) ((tendsto_atTop_ciInf hf hb).congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (100:ℝ)] with u hu
  simp only [f,max_eq_left hu]

theorem tails [IsProbabilityMeasure P] (h : Driver P B) (hg : 0 < g) (hg' : g < 2)
    (hm : Measurable X) (he : ∀ᵐ w ∂P.map (sample h), Reads g X w) :
    ∃ C : ℝ, Tendsto (fun u : ℝ => u^(shape g) * probTail (P.map (sample h)) X u)
      atTop (𝓝 C) ∧ Tendsto (fun u : ℝ =>
        u^(shape g) * (P.map (sample h)).real {w | u < X w}) atTop (𝓝 C) := by
  have : IsProbabilityMeasure (P.map (sample h)) :=
    ((coord_brownian h).hasLaw_eval 0).isProbabilityMeasure
  let μ := P.map (sample h)
  have hp : ∀ u, 0 ≤ probTail μ X u := fun _ => measureReal_nonneg
  have ha := shifted_antitone (tail_anti X) hp (tail_zero hm) (tail_usc hm)
    (fun _ hu _ ha => no_maximum h hg hg' hm he hu ha)
  obtain ⟨C,hC⟩ := limit_from_shift ha hp
  have hs := unshift (q := fun u => probTail μ X (u+1)) zero_le_one
    (hC.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  refine ⟨C,hC,tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hC ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact mul_le_mul_of_nonneg_left (measureReal_mono (fun w hw =>
      (lt_add_one u).trans_le hw)) (Real.rpow_nonneg hu _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact mul_le_mul_of_nonneg_left (measureReal_mono (fun w hw =>
      (show u < X w from hw).le)) (Real.rpow_nonneg hu _)

end Thesis.Boundary

end
end

-- Source: Stage9/PathLaw.lean
/-! # A single path law and measurable representatives for the two disk events -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {μ : Measure Paths} {X : Paths → ℝ}
variable {D : ℝ≥0 → Ω → ℝ}

/-- The unique continuous-path law with the Brownian finite-dimensional marginals.
Every use below supplies a witness from the given Brownian motion. -/
def pathLaw : Measure Paths := Classical.epsilon fun μ : Measure Paths =>
  IsProjectiveLimit (μ.map observations) BrownianReal.projectiveFamily

theorem pathLaw_eq (h : Driver P B) : pathLaw = P.map (sample h) := by
  have hl : IsProjectiveLimit (pathLaw.map observations) BrownianReal.projectiveFamily :=
    Classical.epsilon_spec (p := fun μ : Measure Paths =>
      IsProjectiveLimit (μ.map observations) BrownianReal.projectiveFamily) ⟨_,observation_law h⟩
  have he := hl.unique (observation_law h)
  have heq : (inferInstance : MeasurableSpace Paths) =
      MeasurableSpace.comap observations inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    exact (MeasurableSpace.comap_process_pi Transience.coord).symm
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet[MeasurableSpace.comap observations inferInstance] s := heq ▸ hs
  obtain ⟨v,hv,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply observations_meas hv,← Measure.map_apply observations_meas hv,he]

def closedHit (b : ℝ → ℝ) (r : ℝ) := ∃ s ≥ 0, ‖1-trace b s‖ ≤ r

theorem hit_iff (hu : 0 < u) {y : ℝ} (he : ∀ v > 0, v ≤ y ↔ Touch b v) :
    (closedHit b u⁻¹ ↔ u ≤ y) ∧ (Enter b u⁻¹ ↔ u < y) := by
  rw [← one_div,enter_iff hu]
  refine ⟨(he u hu).symm,?_⟩
  constructor
  · rintro ⟨v,hv,ht⟩
    exact hv.trans_le ((he v (hu.trans hv)).mpr ht)
  · intro hv
    exact ⟨y,hv,(he y (hu.trans hv)).mp le_rfl⟩

theorem transfer {E : (ℝ → ℝ) → Prop} {S : Set Paths}
    (h : Driver P D) (he : ∀ᵐ w ∂P, ∀ t, B t w = D t w) (hs : MeasurableSet S)
    (hh : {w | E (drive Transience.coord g w)} =ᵐ[P.map (sample h)] S) :
    NullMeasurableSet {w | E (drive B g w)} P ∧
    P.real {w | E (drive B g w)} = (P.map (sample h)).real S := by
  have hq : {w | E (drive B g w)} =ᵐ[P] sample h ⁻¹' S := by
    filter_upwards [he,ae_of_ae_map (sample_meas h).aemeasurable hh] with w hw hv
    change E (drive B g w) ↔ (sample h w ∈ S)
    rw [same_driver hw,← coord_drive h]
    exact hv
  refine ⟨(hs.preimage (sample_meas h)).nullMeasurableSet.congr hq.symm,?_⟩
  rw [measureReal_congr hq,measureReal_def,measureReal_def,Measure.map_apply (sample_meas h) hs]

/-- The normalization is defined using the open disk at 1. -/
def hitConstant (g : ℝ) := limUnder (𝓝[>] (0:ℝ)) fun r =>
  r ^ (-shape g) * pathLaw.real {w | Enter (drive Transience.coord g w) r}

end Thesis.Boundary

end
end

-- Source: Stage9/Disk.lean
/-! # Open and closed Euclidean boundary disks for every Brownian realization -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem disk_limit (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    (∀ r > 0, NullMeasurableSet {w | closedHit (drive B g w) r} P ∧
      NullMeasurableSet {w | Enter (drive B g w) r} P) ∧
    Tendsto (fun r : ℝ => r ^ (-shape g) * P.real {w | closedHit (drive B g w) r})
      (𝓝[>] 0) (𝓝 (hitConstant g)) ∧
    Tendsto (fun r : ℝ => r ^ (-shape g) * P.real {w | Enter (drive B g w) r})
      (𝓝[>] 0) (𝓝 (hitConstant g)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨D,h,hs⟩ := continuous_version hB
  let μ := P.map (sample h)
  obtain ⟨X,hm,he⟩ := observable (coord_brownian h) hg hg'
  obtain ⟨C,hc,ho⟩ := tails h hg hg' hm he
  have hclosed (r : ℝ) (hr : 0 < r) : {w | closedHit (drive Transience.coord g w) r} =ᵐ[μ]
      {w | r⁻¹ ≤ X w} := by
    filter_upwards [he] with w hw
    simpa only [inv_inv] using (hit_iff (inv_pos.mpr hr) hw).1
  have hopen (r : ℝ) (hr : 0 < r) : {w | Enter (drive Transience.coord g w) r} =ᵐ[μ]
      {w | r⁻¹ < X w} := by
    filter_upwards [he] with w hw
    simpa only [inv_inv] using (hit_iff (inv_pos.mpr hr) hw).2
  have tc (r : ℝ) (hr : 0 < r) := transfer (E := fun b => closedHit b r) h hs
    (measurableSet_le measurable_const hm) (hclosed r hr)
  have to' (r : ℝ) (hr : 0 < r) := transfer (E := fun b => Enter b r) h hs
    (measurableSet_lt measurable_const hm) (hopen r hr)
  have hC : hitConstant g = C := by
    unfold hitConstant
    apply Tendsto.limUnder_eq
    refine (ho.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    simp only [Function.comp_apply,pathLaw_eq h,Real.inv_rpow hr.le,Real.rpow_neg hr.le]
    exact congrArg ((r ^ shape g)⁻¹ * ·) (measureReal_congr (hopen r hr)).symm
  rw [hC]
  refine ⟨fun r hr => ⟨(tc r hr).1,(to' r hr).1⟩,
    (hc.comp tendsto_inv_nhdsGT_zero).congr' ?_,(ho.comp tendsto_inv_nhdsGT_zero).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    simp only [Function.comp_apply,probTail,(tc r hr).2,Real.inv_rpow hr.le,Real.rpow_neg hr.le]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    simp only [Function.comp_apply,(to' r hr).2,Real.inv_rpow hr.le,Real.rpow_neg hr.le]

end Thesis.Boundary

end
end

-- Source: Stage9/Lower.lean
/-! # An enclosure gives a quantitative lower bound on each strict cutoff -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

theorem enclosure_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    {g s y : ℝ} {p : ℝ → Ω → Arc} (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (hs : 0 < s)
    (hy : y < s ^ (-shape g) * massConstant (shape g)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), y < r ^ (-shape g) * P.real (beyond s (p r)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have large_arc (q : Arc) (hq : Surrounds (closedArc q)) : 1 < size q := by
    have he : Inside (shut q) Complex.I := by
      have he : original ∘ (closedArc q).path = ⇑(shut q) := funext (closed_original q)
      rwa [Surrounds,he] at hq
    rw [size_iff,← reaches_shut]
    by_contra! hn
    let ray : ℝ → ℂ := fun t => (t:ℂ) * Complex.I
    have h₁ : ray 1 = Complex.I := by simp [ray]
    have hnorm (t : ℝ) (ht : 1 ≤ t) : ‖ray t‖ = t := by
      simp [ray,Complex.norm_real,abs_of_nonneg (zero_le_one.trans ht)]
    have ha : ray '' Ici 1 ⊆ (range (shut q))ᶜ := by
      rintro _ ⟨t,ht,rfl⟩ ⟨u,hu⟩
      rcases (show 1 ≤ t from ht).eq_or_lt with ht'|ht'
      · exact he.1 ⟨u,hu.trans (by rw [← ht',h₁])⟩
      have hv := hn u
      rw [hu,hnorm t ht] at hv
      exact ht'.not_ge hv
    have hc := (isPreconnected_Ici.image ray (by unfold ray; fun_prop)).subset_connectedComponentIn
      (show Complex.I ∈ ray '' Ici 1 from ⟨1,self_mem_Ici,h₁⟩) ha
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp he.2
    obtain ⟨t,ht⟩ := exists_gt (max 1 C)
    have ht' := (le_max_left 1 C).trans ht.le
    have hb := hC _ (hc (mem_image_of_mem ray (show t ∈ Ici 1 from ht')))
    rw [hnorm t ht'] at hb
    exact ht.not_ge (hb.trans (le_max_right _ _))
  have hl := ((h.closed.mass hB hg hg').comp (div_right_zero hs)).const_mul (s ^ (-shape g))
  filter_upwards [hl.eventually (lt_mem_nhds hy),scale_ae hB hg hg' h hs,
    self_mem_nhdsWithin] with r hr he hr₀
  have hsub : enclosesI (closedArc ∘ p (r/s)) ≤ᵐ[P] beyond s (p r) := by
    filter_upwards [he] with w hw hw'
    apply (reach_scaled hs hw).mpr
    rw [div_self hs.ne']
    exact large_arc _ hw'
  simp only [Function.comp_apply] at hr
  rw [← mul_assoc,← Real.mul_rpow hs.le (div_pos (show 0 < r from hr₀) hs).le,
    mul_div_cancel₀ _ hs.ne'] at hr
  exact hr.trans_le (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))
    (Real.rpow_nonneg (le_of_lt hr₀) _))

end Thesis.Boundary

end
end

-- Source: Stage9/Cutoff.lean
/-! # The exact change of variables and the cutoff mass for every radius -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {p : ℝ → Ω → Arc}

theorem cutoff_event (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1) (hs : 0 < s) :
    beyond s (p r) =ᵐ[P] {w | Enter (drive B g w) (r/s)} := by
  have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := right_mem_Ioc.mpr one_pos
  have hd := dilate hB hg hg' h h1 hr.1 (by simpa using hr.2)
  rw [mul_one] at hd
  filter_upwards [hd,simple_ae hB hg hg',(h 1 h1).formula] with w hw hb he
  have hp := div_pos hs hr.1
  change s < size (p r w) ↔ Enter (drive B g w) (r/s)
  rw [size_mul hr.1 hw,← div_lt_iff₀' hr.1]
  simpa only [inv_div] using (hit_iff hp (fun _ hq => unit_touch hb he hq)).2.symm

def cutoffMass (g s : ℝ) := s ^ (-shape g) * hitConstant g

theorem cutoff_limit (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hs : 0 < s) :
    Tendsto (fun r : ℝ => r ^ (-shape g) * P.real (beyond s (p r)))
      (𝓝[>] 0) (𝓝 (cutoffMass g s)) := by
  refine (((disk_limit hB hg hg').2.2.comp (div_right_zero hs)).const_mul (s ^ (-shape g))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with r hr hr'
  have hh : r ∈ Ioc (0:ℝ) 1 := ⟨hr,le_of_lt hr'⟩
  simp only [Function.comp_apply]
  rw [measureReal_congr (cutoff_event hB hg hg' h hh hs),← mul_assoc,
    ← Real.mul_rpow hs.le (div_pos hh.1 hs).le,mul_div_cancel₀ _ hs.ne']

theorem weight_limit (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) :
    Tendsto (Rooted.weight g P p) (𝓝[>] 0) (𝓝 (cutoffMass g (1/2))) := by
  unfold Rooted.weight
  simpa only [beyond_half] using cutoff_limit hB hg hg' h (s := 1/2) (by norm_num)

theorem hit_lower (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    0 < massConstant (shape g) ∧ massConstant (shape g) ≤ hitConstant g := by
  obtain ⟨p,h⟩ := planar_chords hB hg hg'
  refine ⟨(weight_lower hB hg hg' h (weight_limit hB hg hg' h)).1,?_⟩
  have hl := cutoff_limit hB hg hg' h one_pos
  rw [cutoffMass,Real.one_rpow,one_mul] at hl
  by_contra! hh
  obtain ⟨y,hy,hy'⟩ := exists_between hh
  have hh' := enclosure_lower hB hg hg' h one_pos
    (y := y) (by rwa [Real.one_rpow,one_mul])
  obtain ⟨r,hr,hr'⟩ := (hh'.and (hl.eventually (gt_mem_nhds hy))).exists
  exact hr.not_ge hr'.le

theorem cutoff_pos (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (hs : 0 < s) :
    0 < cutoffMass g s := by
  obtain ⟨hp,hl⟩ := hit_lower hB hg hg'
  exact mul_pos (by positivity) (hp.trans_le hl)

end Thesis.Boundary

end
end

-- Source: Stage9/Upper.lean
/-! # An explicit finite-scale upper bound and a two-sided bound for the coefficient -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

theorem hit_upper (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hr : 0 < r) (hr' : r ≤ 1/100) :
    r ^ (-shape g) * P.real {w | closedHit (drive B g w) r} ≤ (200:ℝ) ^ shape g := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨D,h,hs⟩ := continuous_version hB
  let μ := P.map (sample h)
  have : IsProbabilityMeasure μ := ((coord_brownian h).hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨X,hm,he⟩ := observable (coord_brownian h) hg hg'
  have hp : ∀ u, 0 ≤ probTail μ X u := fun _ => measureReal_nonneg
  have ha := shifted_antitone (tail_anti X) hp (tail_zero hm) (tail_usc hm)
    (fun _ hu _ ha => no_maximum h hg hg' hm he hu ha)
  have hclosed : {w | closedHit (drive Transience.coord g w) r} =ᵐ[μ] {w | r⁻¹ ≤ X w} := by
    filter_upwards [he] with w hw
    simpa only [inv_inv] using (hit_iff (inv_pos.mpr hr) hw).1
  have hc := (transfer (E := fun b => closedHit b r) h hs
    (measurableSet_le measurable_const hm) hclosed).2
  have hu : 100 ≤ r⁻¹ := by
    rw [← one_div,le_div_iff₀ hr]
    linarith
  have hq : 0 ≤ shape g := by linarith [shape_gt hg hg']
  rw [hc,Real.rpow_neg hr.le,← Real.inv_rpow hr.le]
  calc
    _ ≤ (r⁻¹+100) ^ shape g * probTail μ X r⁻¹ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hq) (hp _)
    _ ≤ ((100:ℝ)+100) ^ shape g * probTail μ X 100 := ha (mem_Ici.mpr le_rfl) hu hu
    _ ≤ _ := by
      rw [show (100:ℝ)+100 = 200 by norm_num]
      exact mul_le_of_le_one_right (by positivity) measureReal_le_one

theorem hit_bounds (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    0 < massConstant (shape g) ∧ hitConstant g ∈
      Icc (massConstant (shape g)) ((200:ℝ) ^ shape g) := by
  obtain ⟨hp,hl⟩ := hit_lower hB hg hg'
  refine ⟨hp,hl,le_of_tendsto (disk_limit hB hg hg').2.1 ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ) < 1/100 by norm_num))] with r hr hr'
  exact hit_upper hB hg hg' hr hr'

end Thesis.Boundary

end
end

-- Source: Stage9/Point.lean
/-! # The boundary Green function at any positive real point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}

def hitsAt (R : ℝ → ℝ → Prop) (b : ℝ → ℝ) (x r : ℝ) :=
  ∃ t ≥ 0, R ‖(x:ℂ)-trace b t‖ r

theorem zoom_event (hb : Simple b) (hx : 0 < x) (r : ℝ) {R : ℝ → ℝ → Prop}
    (hR : ∀ d : ℝ, R d r ↔ R (d/x) (r/x)) :
    hitsAt R b x r ↔ hitsAt R (zoom b x) 1 (r/x) := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      R ‖(x:ℂ)-trace b (x^2*t)‖ r ↔ R ‖((1:ℝ):ℂ)-trace (zoom b x) t‖ (r/x) := by
    have hn := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [hR,zoom_trace hb hx ht,Complex.ofReal_one,
      show (1:ℂ)-trace b (x^2*t)/(x:ℂ) = ((x:ℂ)-trace b (x^2*t))/(x:ℂ) by
        rw [sub_div,div_self hn],
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  constructor
  · rintro ⟨t,ht,h⟩
    have hp := div_nonneg ht (sq_nonneg x)
    exact ⟨_,hp,(he _ hp).mp (by rwa [mul_div_cancel₀ _ (by positivity : x^2 ≠ 0)])⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨_,mul_nonneg (sq_nonneg _) ht,(he _ ht).mpr h⟩

theorem point_limit (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hx : 0 < x) {R : ℝ → ℝ → Prop} (hR : ∀ d r : ℝ, R d r ↔ R (d/x) (r/x))
    (hl : Tendsto (fun r : ℝ => r ^ (-shape g) *
      P.real {w | hitsAt R (drive (rescale B x) g w) 1 r})
      (𝓝[>] 0) (𝓝 (hitConstant g))) :
    Tendsto (fun r : ℝ => r ^ (-shape g) * P.real {w | hitsAt R (drive B g w) x r})
      (𝓝[>] 0) (𝓝 (cutoffMass g x)) := by
  refine ((hl.comp (div_right_zero hx)).const_mul (x ^ (-shape g))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he : {w | hitsAt R (drive B g w) x r} =ᵐ[P]
      {w | hitsAt R (drive (rescale B x) g w) 1 (r/x)} := by
    filter_upwards [simple_ae hB hg hg'] with w hw
    rw [rescale_drive]
    exact zoom_event hw hx r (fun d => hR d r)
  simp only [Function.comp_apply]
  rw [measureReal_congr he,← mul_assoc,← Real.mul_rpow hx.le
    (div_pos (show 0 < r from hr) hx).le,mul_div_cancel₀ _ hx.ne']

theorem boundary_hitting (hB : IsBrownianReal B P) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4)
    (hx : 0 < x) :
    0 < cutoffMass (√κ) x ∧
    Tendsto (fun r : ℝ => r ^ (-shape (√κ)) *
      P.real {w | ∃ t ≥ 0, ‖(x:ℂ)-trace (drive B (√κ) w) t‖ < r})
      (𝓝[>] 0) (𝓝 (cutoffMass (√κ) x)) ∧
    Tendsto (fun r : ℝ => r ^ (-shape (√κ)) *
      P.real {w | ∃ t ≥ 0, ‖(x:ℂ)-trace (drive B (√κ) w) t‖ ≤ r})
      (𝓝[>] 0) (𝓝 (cutoffMass (√κ) x)) := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨-,hc,ho⟩ := disk_limit (brownian_rescale hB hx) hg hg'
  refine ⟨cutoff_pos hB hg hg' hx,point_limit (R := (· < ·)) hB hg hg' hx
    (fun _ _ => (div_lt_div_iff_of_pos_right hx).symm) ?_,point_limit (R := (· ≤ ·)) hB hg hg' hx
    (fun _ _ => (div_le_div_iff_of_pos_right hx).symm) ?_⟩
  · simpa only [hitsAt,Complex.ofReal_one,Enter] using ho
  · simpa only [hitsAt,Complex.ofReal_one,closedHit] using hc

end Thesis.Boundary

end
end

-- Source: Stage9/Pareto.lean
/-! # The conditional size law is asymptotically Pareto -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g a x u s t r : ℝ} {b : ℝ → ℝ} {z : ℂ}
variable {p : ℝ → Ω → Arc}

theorem conditional_tail (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (ha : 0 < a) (hs : a ≤ s) :
    Tendsto (fun r => (ProbabilityTheory.cond P (beyond a (p r))).real (beyond s (p r)))
      (𝓝[>] (0:ℝ)) (𝓝 ((s/a) ^ (-shape g))) := by
  have hsp := ha.trans_le hs
  have hh := (cutoff_limit hB hg hg' h hsp).div (cutoff_limit hB hg hg' h ha)
    (cutoff_pos hB hg hg' ha).ne'
  obtain ⟨hp,hp'⟩ := hit_lower hB hg hg'
  rw [cutoffMass,cutoffMass,mul_div_mul_right _ _ (hp.trans_le hp').ne',
    ← Real.div_rpow hsp.le ha.le] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr'
  have hr₀ : 0 < r := hr
  have hm : MeasurableSet (beyond a (p r)) :=
    measurableSet_lt measurable_const (size_cont.measurable.comp (h _ ⟨hr,hr'⟩).measurable)
  have hsub : beyond s (p r) ⊆ beyond a (p r) := fun w hw => hs.trans_lt hw
  rw [Pi.div_apply,mul_div_mul_left _ _ (by positivity : r ^ (-shape g) ≠ 0),measureReal_def,
    measureReal_def,measureReal_def,ProbabilityTheory.cond_apply hm,inter_eq_right.mpr hsub,
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]

def large (s : ℝ) := {q : Arc | s < size q}

theorem size_law {q : Ω → Arc} (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1)
    (hm : Measurable q) (he : ∀ᵐ w ∂P, SameArc (p r w) (q w)) (s : ℝ) :
    sampleLaw P (p r) q (large s) =
      ProbabilityTheory.cond P (beyond (1/2) (p r)) (beyond s (p r)) := by
  have hs : MeasurableSet (large s) := measurableSet_lt measurable_const size_cont.measurable
  rw [sampleLaw,Measure.map_apply hm hs,beyond_half,
    ProbabilityTheory.cond_apply (h r hr).outer_meas,ProbabilityTheory.cond_apply (h r hr).outer_meas]
  congr 1
  apply measure_congr
  filter_upwards [he] with w hw
  simp only [mem_inter_iff,mem_preimage,large,beyond,mem_ofPred_eq,same_size hw]

end Thesis.Boundary

end
end

-- Source: Stage9/Bounded.lean
/-! # Uniform control of the outer size along every sequence, with arbitrary time changes -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g : ℝ} {u : ℕ → ℝ} {q : ℕ → Ω → Arc}

theorem large_zero (μ : Measure Arc) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => μ (large n)) atTop (𝓝 0) := by
  have hn : Antitone (fun n : ℕ => large n) := fun i j hij x hx =>
    (show (i:ℝ) ≤ j from Nat.cast_le.mpr hij).trans_lt hx
  have he : (⋂ n : ℕ, large n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,h⟩ := exists_nat_gt (size x)
    exact h.not_ge (le_of_lt (show (n:ℝ) < size x from mem_iInter.mp hx n))
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun _ => (measurableSet_lt measurable_const size_cont.measurable).nullMeasurableSet)
    hn ⟨0,measure_ne_top _ _⟩
  unfold large at he
  rw [he,measure_empty] at h
  exact h

theorem size_uniform (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hu : ∀ n, u n ∈ Ioc (0:ℝ) 1)
    (hz : Tendsto u atTop (𝓝[>] 0)) (hm : ∀ n, Measurable (q n))
    (he : ∀ n, ∀ᵐ w ∂P, SameArc (p (u n) w) (q n w)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ n, sampleLaw P (p (u n)) (q n) (large R) ≤ ε := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let μ := fun n => sampleLaw P (p (u n)) (q n)
  have prob (n) : IsProbabilityMeasure (μ n) :=
    sample_prob ((h _ (hu n)).outer_pos hB hg hg' (hu n).1) _
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ht : Tendsto (fun s : ℝ => s/(1/2)) atTop atTop := tendsto_id.atTop_div_const ha
  have ht' := ENNReal.tendsto_ofReal
    ((tendsto_rpow_neg_atTop (show 0 < shape g by linarith [shape_gt hg hg'])).comp ht)
  rw [ENNReal.ofReal_zero] at ht'
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop ((1:ℝ)/2)).and
    (ht'.eventually (gt_mem_nhds hε))).exists
  have hl : Tendsto (fun n => (μ n).real (large s)) atTop (𝓝 ((s/(1/2)) ^ (-shape g))) := by
    refine ((conditional_tail hB hg hg' h ha hs).comp hz).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,μ,measureReal_def,size_law h (hu n) (hm n) (he n)]
  have he' : ∀ᶠ n in atTop, μ n (large s) < ε := by
    filter_upwards [(ENNReal.tendsto_ofReal hl).eventually (gt_mem_nhds hs')] with n hn
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 he'
  have hfin : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Iio N, μ n (large k) < ε :=
    (finite_Iio N).eventually_all.mpr fun n _ => (large_zero (μ n)).eventually (gt_mem_nhds hε)
  obtain ⟨k,hk⟩ := hfin.exists
  refine ⟨max s k,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact (measure_mono (fun x hx => (le_max_right s (k:ℝ)).trans_lt
      (show max s (k:ℝ) < size x from hx))).trans (hk n hn).le
  · exact (measure_mono (fun x hx => (le_max_left s (k:ℝ)).trans_lt
      (show max s (k:ℝ) < size x from hx))).trans (hN n hn).le

end Thesis.Boundary

end
end

-- Source: Stage9/Estimates.lean
/-! # Supplying the boundedness field in the Stage 8 compactness argument -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g : ℝ} {u : ℕ → ℝ} {q : ℕ → Ω → Arc}

structure ShapeControl (S : Set Plane) : Prop where
  modulus : Equicontinuous (fun p : S => (p.val : Rooted.Time → ℂ))
  gap : ∀ t, ∃ d > 0, ∀ p ∈ S, d ≤ dist (p t) Complex.I
  separate : ∀ s t : Rooted.Time, s < 1 → t < 1 → s ≠ t →
    ∃ d > 0, ∀ p ∈ S, d ≤ dist (p s) (p t)

theorem ShapeControl.truncate {S : Set Plane} (hc : ShapeControl S) (R : ℝ) :
    Control (S ∩ {p | ‖p‖ ≤ R}) := by
  refine ⟨fun t => ⟨R,fun p hp => (p.norm_coe_le_norm t).trans hp.2⟩,
    hc.modulus.comp (fun p : ↥(S ∩ {p | ‖p‖ ≤ R}) => ⟨p.val,p.property.1⟩),?_,?_⟩
  · intro t
    obtain ⟨d,hd,hh⟩ := hc.gap t
    exact ⟨d,hd,fun p hp => hh p hp.1⟩
  · intro s t hs ht hst
    obtain ⟨d,hd,hh⟩ := hc.separate s t hs ht hst
    exact ⟨d,hd,fun p hp => hh p hp.1⟩

structure ShapeEstimates (P : Measure Ω) (p : ℝ → Ω → Arc) (u : ℕ → ℝ) (q : ℕ → Ω → Arc) : Prop where
  range : ∀ n, u n ∈ Ioc (0:ℝ) 1
  zero : Tendsto u atTop (𝓝[>] 0)
  measurable : ∀ n, Measurable (q n)
  change : ∀ n, ∀ᵐ w ∂P, SameArc (p (u n) w) (q n w)
  bounds : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set Plane, ShapeControl S ∧
    ∀ n, sampleLaw P (p (u n)) (q n) {a | a.val ∉ S} ≤ ε

theorem ShapeEstimates.estimates (e : ShapeEstimates P p u q)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    Estimates P p u q := by
  refine ⟨e.range,e.zero,e.measurable,e.change,fun ε hε => ?_⟩
  have hp : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨S,hS,hs⟩ := e.bounds _ hp
  obtain ⟨R,hr⟩ := size_uniform hB hg hg' h e.range e.zero e.measurable e.change hp
  refine ⟨_,hS.truncate R,fun n => ?_⟩
  have hsub : {a : Arc | a.val ∉ S ∩ {p | ‖p‖ ≤ R}} ⊆
      {a : Arc | a.val ∉ S} ∪ large R := by
    intro a ha
    by_cases hh : a.val ∈ S
    · exact Or.inr (lt_of_not_ge fun hl => ha ⟨hh,hl⟩ : R < size a)
    · exact Or.inl hh
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hs n) (hr n)).trans_eq (ENNReal.add_halves ε)))

theorem ShapeEstimates.subsequence (e : ShapeEstimates P p u q)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∃ (m : Measure Root) (φ : ℕ → ℕ), IsFiniteMeasure m ∧
      m univ = ENNReal.ofReal (cutoffMass g (1/2)) ∧ (∀ᵐ a ∂m, SimpleRoot a) ∧
      StrictMono φ ∧ ∀ f, ArcTest f →
        Tendsto (weightedTest g P p f ∘ (u ∘ φ)) atTop (𝓝 (∫ a, f a.val ∂m)) :=
  (e.estimates hB hg hg' h).subsequence hB hg hg' h (weight_limit hB hg hg' h)

end Thesis.Boundary

end
end

-- Source: Stage9/Stability.lean
/-! # Only centered tests of the conditional probability law are needed -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g : ℝ} {u : ℕ → ℝ} {q : ℕ → Ω → Arc}

def curveMean (P : Measure Ω) (p : ℝ → Ω → Arc) (F : BoundedContinuousFunction Curve ℝ)
    (r : ℝ) := ∫ x, F (quotientPath x.val) ∂sampleLaw P (p r) (p r)

def ConditionalStable (P : Measure Ω) (p : ℝ → Ω → Arc) :=
  ∀ (F : BoundedContinuousFunction Curve ℝ) (K : ℝ≥0), LipschitzWith K F →
    F (quotientPath 0) = 0 → Cauchy (Filter.map (curveMean P p F) (𝓝[>] (0:ℝ)))

theorem mean_center {r : ℝ} (F : BoundedContinuousFunction Curve ℝ) (c : ℝ)
    (hp : IsProbabilityMeasure (sampleLaw P (p r) (p r))) :
    curveMean P p (F - BoundedContinuousFunction.const _ c) r + c = curveMean P p F r := by
  let μ := sampleLaw P (p r) (p r)
  have hi : Integrable (fun x : Arc => F (quotientPath x.val)) μ := by
    refine (integrable_const ‖F‖).mono' (curve_test F).1.measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => F.norm_coe_le_norm _
  change (∫ x : Arc, F (quotientPath x.val) - c ∂μ) + c = _
  rw [integral_sub hi (integrable_const c),integral_const,probReal_univ,one_smul,sub_add_cancel]
  rfl

theorem ConditionalStable.stable (hs : ConditionalStable P p) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) : CurveStable g P p := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro F K hK
  let c := F (quotientPath 0)
  let G := F - BoundedContinuousFunction.const _ c
  have hl : LipschitzWith (K+0) G := hK.sub (LipschitzWith.const c)
  have hz : G (quotientPath 0) = 0 := sub_self _
  obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp (hs G _ hl hz)
  refine cauchy_map_iff_exists_tendsto.mpr ⟨_,((weight_limit hB hg hg' h).mul
    (hx.add_const c)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr'
  have hh := h r ⟨hr,hr'⟩
  have hp := hh.outer_pos hB hg hg' hr
  have he : ∀ᵐ w ∂P, SameArc (p r w) (p r w) :=
    Eventually.of_forall fun w => ⟨Homeomorph.refl _,rfl,rfl,fun _ => rfl⟩
  change Rooted.weight g P p r * (curveMean P p G r + c) = _
  rw [show curveMean P p G r + c = curveMean P p F r from mean_center F c (sample_prob hp _)]
  exact (weight_times hp hh.measurable he (curve_test F)).symm

end Thesis.Boundary

end
end

-- Source: Stage9/Proposition.lean
/-! # Revised Proposition 1.1.5 after the Brownian cutoff calculation -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
  Thesis.Rooted Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g : ℝ} {u : ℕ → ℝ} {q : ℕ → Ω → Arc}

theorem bubble_cutoff {ν : Measure Root} (hB : IsBrownianReal B P) (hg : 0 < g)
    (hg' : g < 2) (h : PlanarChords P B g p) (hb : Bubble g P p ν) {s : ℝ} (hs : 0 < s) :
    ν.real (above s) = cutoffMass g s := by
  have ht := (hb.limit s hs).2 _ one_test
  rw [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at ht
  refine tendsto_nhds_unique ht ((cutoff_limit hB hg hg' h hs).congr' ?_)
  exact Eventually.of_forall fun r => by simp [scaleTest]

/-- The first conclusions need only Brownian motion and the parameter range.
The implication isolates the remaining estimates for the ordered curves. -/
theorem proposition_1_1_5 [IsProbabilityMeasure P] (hB : IsBrownianReal B P) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ p, PlanarChords P B (√κ) p ∧
      (∀ s > 0, 0 < cutoffMass (√κ) s ∧
        Tendsto (fun r : ℝ => r ^ (-shape (√κ)) * P.real (beyond s (p r)))
          (𝓝[>] 0) (𝓝 (cutoffMass (√κ) s))) ∧
      ((∃ u q, ShapeEstimates P p u q) → ConditionalStable P p →
        ∃ ν : Measure Root, Bubble (√κ) P p ν ∧ SigmaFinite (ordered ν) ∧
          ordered ν univ = ∞ ∧ WeakEndpoint (√κ) P p (ordered ν) ∧
          (∀ s > 0, ν.real (above s) = cutoffMass (√κ) s) ∧
          ν.real encloses = massConstant (shape (√κ)) ∧ 0 < ν encloses ∧ ν encloses < ∞ ∧
          NullMeasurableSet encloses ν ∧ IsProbabilityMeasure (ProbabilityTheory.cond ν encloses) ∧
          Formula κ ν) := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨p,h⟩ := planar_chords hB hg hg'
  refine ⟨p,h,fun _ hs => ⟨cutoff_pos hB hg hg' hs,cutoff_limit hB hg hg' h hs⟩,?_⟩
  rintro ⟨u,q,e⟩ hs
  obtain ⟨ν,hb⟩ := (hs.stable hB hg hg' h).construct hB hg hg' h (e.estimates hB hg hg' h)
  obtain ⟨he,hp,hf⟩ := hb.mass hB hg hg' h
  obtain ⟨hm,hc⟩ := hb.condition hB hg hg' h
  refine ⟨ν,hb,hb.sigma_ordered,?_,hb.weak h,fun _ hs => bubble_cutoff hB hg hg' h hb hs,
    he,hp,hf,hm,hc,hb.formula hB hk hk' h⟩
  rw [ordered,Measure.map_apply forget_cont.measurable MeasurableSet.univ,preimage_univ]
  exact hb.infinite hB hg hg' h

end Thesis.Boundary

end
end
