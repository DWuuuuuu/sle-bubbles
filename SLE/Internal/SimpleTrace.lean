module
public import Mathlib.Topology.TietzeExtension
public import SLE.Internal.LoewnerFlow

-- Source: Stage6/Reverse.lean
/-! # Reverse Loewner trajectories from the forward solver -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {z : ℂ} {s t : ℝ}

theorem exists_ix (y : ℝ) (h : 0 < y) : ∃ n, Thesis.Angle.layer n < y :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)).exists

def ix (y : ℝ) := if h : 0 < y then (exists_ix y h).choose else 0

theorem ix_lt {y : ℝ} (hy : 0 < y) : Thesis.Angle.layer (ix y) < y := by
  rw [ix,dite_eq_left hy]
  exact (exists_ix y hy).choose_spec

def backwards (n : ℕ) (b : ℝ → ℝ) (z : ℂ) (s : ℝ) :=
  sol n (fun v => b (-v)) z (-s)

def back (b : ℝ → ℝ) (z : ℂ) := backwards (ix z.im) b z

theorem back_zero (b : ℝ → ℝ) (z : ℂ) : back b z 0 = z := by
  simp [back,backwards,sol_zero]

theorem back_cont (hb : Continuous b) (z : ℂ) : Continuous (back b z) :=
  (sol_cont _ (hb.comp continuous_neg) z).comp continuous_neg

theorem back_height (hb : Continuous b) (hz : 0 < z.im) (hs : 0 ≤ s) :
    z.im ≤ (back b z s).im := by
  obtain ⟨f,hf,h0,he⟩ := height_formula (ix z.im) (hb.comp continuous_neg) z
  simp only [Function.comp_def] at he
  unfold back backwards
  rw [he]
  exact le_mul_of_one_le_right hz.le (one_le_exp_iff.mpr (h0 ▸ hf (neg_nonpos.mpr hs)))

theorem backwards_deriv (n : ℕ) (hb : Continuous b) (z : ℂ) (s : ℝ) :
    HasDerivAt (backwards n b z) (-field n b s (backwards n b z s)) s := by
  have hd := (sol_deriv n (hb.comp continuous_neg) z (-s)).scomp s (hasDerivAt_id' s).neg
  simp only [Function.comp_def,field,neg_smul,one_smul,neg_neg] at hd
  exact hd

theorem back_deriv (hb : Continuous b) (hz : 0 < z.im) (hs : 0 ≤ s) :
    HasDerivAt (back b z) (-(2 / (back b z s - b s))) s := by
  rw [← field_eq (b := b) (t := s) ((ix_lt hz).le.trans ((back_height hb hz hs).trans (gap _ _)))]
  exact backwards_deriv _ hb z s

def turn (b : ℝ → ℝ) (t s : ℝ) := b (t-s) - b t
def pole (y : ℝ) := (y:ℂ) * Complex.I
def tipAt (b : ℝ → ℝ) (t : ℝ) (y : ℝ) := inverse b t ((b t:ℂ) + pole y)

theorem pole_im (y : ℝ) : (pole y).im = y := by simp [pole]

theorem turn_cont (hb : Continuous b) (t : ℝ) : Continuous (turn b t) :=
  (hb.comp (continuous_const.sub continuous_id)).sub continuous_const

theorem pull (hb : Continuous b) (ht : 0 ≤ t) (hz : 0 < z.im) (hs : s ∈ Icc 0 t) :
    inverse b (t-s) ((b t:ℂ) + back (turn b t) z s) = inverse b t ((b t:ℂ) + z) := by
  let u := fun v => (b t:ℂ) + back (turn b t) z (t-v)
  have hc := turn_cont hb t
  have hu (v) (hv : v ≤ t) : 0 < (u v).im := by
    simpa [u] using hz.trans_le (back_height hc hz (sub_nonneg.mpr hv))
  have he : Solution b (u 0) t u := by
    refine ⟨rfl,(continuous_const.add ((back_cont hc z).comp
      (continuous_const.sub continuous_id))).continuousOn,?_,?_⟩
    · intro v hv
      exact norm_pos_iff.mp ((hu v hv.2).trans_le (gap (b v) _))
    · intro v hv
      have hd := (back_deriv hc hz (sub_nonneg.mpr hv.2.le)).scomp v
        ((hasDerivAt_id' v).const_sub t)
      have hd' := hd.const_add (b t:ℂ)
      simp only [neg_smul,one_smul,neg_neg,turn,sub_sub_cancel,Complex.ofReal_sub,
        sub_sub_eq_add_sub,add_comm _ (b t:ℂ)] at hd'
      exact hd'.hasDerivWithinAt
  obtain ⟨⟨n,h⟩,ha⟩ := he.unique_on hb ht
  have haux (v) (hv : v ∈ Icc 0 t) : inverse b v (u v) = u 0 := by
    rw [ha hv]
    exact (conformal hb hv.1).left ⟨hu 0 ht,n,fun a h' => h a (Icc_subset_Icc_right hv.2 h')⟩
  have h1 := haux (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  simpa only [u,sub_sub_cancel,sub_self,back_zero] using h1.trans (haux t ⟨ht,le_rfl⟩).symm

theorem tip_eq (hb : Continuous b) (ht : 0 ≤ t) {y : ℝ} (hy : 0 < y) :
    tipAt b t y = (b t:ℂ) + back (turn b t) (pole y) t := by
  have hz : 0 < (pole y).im := by rwa [pole_im]
  have he := pull hb ht hz (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  rw [sub_self] at he
  have hh : (b t:ℂ) + back (turn b t) (pole y) t ∈ Geometry.upper := by
    simpa [Geometry.upper] using hz.trans_le (back_height (turn_cont hb t) hz ht)
  have hi := (conformal hb (le_refl (0:ℝ))).right hh
  rw [G_zero,id_eq] at hi
  exact he.symm.trans hi

end Thesis.TraceFlow

end
end

-- Source: Stage6/Dependence.lean
/-! # Dependence on the reversed driving path -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b d : ℝ → ℝ} {T : ℝ}

theorem backwards_cont (n : ℕ) (hb : Continuous b) (x : ℂ) : Continuous (backwards n b x) :=
  (sol_cont n (hb.comp continuous_neg) x).comp continuous_neg

theorem back_compare (n : ℕ) (hb : Continuous b) (hd : Continuous d)
    (x y : ℂ) {ε : ℝ} (he : ∀ t ∈ Icc 0 T, dist (b t) (d t) ≤ ε) (hT : 0 ≤ T) :
    dist (backwards n b x T) (backwards n d y T) ≤
      gronwallBound (dist x y) (K n) (K n * ε) T := by
  have ha (t : ℝ) (ht : t ∈ Ico 0 T) (z : ℂ) :
      dist (-field n d t z) (-field n b t z) ≤ K n * ε := by
    rw [dist_neg_neg]
    apply ((kernel_lip n).dist_le_mul (z - d t) (z - b t)).trans
    rw [dist_sub_left,dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (he t (Ico_subset_Icc_self ht)) (K n).coe_nonneg
  have heq : dist (backwards n b x 0) (backwards n d y 0) ≤ dist x y := by simp [backwards,sol_zero]
  have h := dist_le_of_approx_trajectories_ODE (fun t => (field_lip n b t).neg)
    (backwards_cont n hb x).continuousOn (fun t _ => (backwards_deriv n hb x t).hasDerivWithinAt)
    (fun t _ => (dist_self _).le)
    (backwards_cont n hd y).continuousOn (fun t _ => (backwards_deriv n hd y t).hasDerivWithinAt)
    (fun t ht => ha t ht _) heq T ⟨hT,le_rfl⟩
  simpa only [zero_add,sub_zero] using h

theorem back_causal (n : ℕ) (hb : Continuous b) (hd : Continuous d) (x : ℂ)
    (h : EqOn b d (Icc 0 T)) (hT : 0 ≤ T) :
    backwards n b x T = backwards n d x T := by
  apply dist_le_zero.mp
  simpa only [dist_self,mul_zero,gronwallBound_ε0_δ0] using
    back_compare n hb hd x x (ε := 0) (fun t ht => (dist_eq_zero.mpr (h ht)).le) hT

theorem back_continuous (n : ℕ) (x : ℂ) (hT : 0 ≤ T) :
    Continuous (fun b : C(ℝ, ℝ) => backwards n b x T) := by
  rw [continuous_iff_continuousAt]
  intro d
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hc : Continuous (fun ε => gronwallBound 0 (K n) ((K n:ℝ) * ε) T) :=
    (gronwallBound_continuous_ε _ _ _).comp (continuous_const.mul continuous_id)
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), gronwallBound 0 (K n) (K n * ε) T < δ :=
    (hc.continuousAt.eventually (gt_mem_nhds (by simpa [gronwallBound_ε0_δ0] using hδ :
      gronwallBound 0 (K n) (K n * (0:ℝ)) T < δ))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,hε⟩ := (he.and (show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioi 0 from self_mem_nhdsWithin)).exists
  have ho : IsOpen {p : C(ℝ,ℝ) × ℝ | dist (p.1 p.2) (d p.2) < ε} :=
    isOpen_lt (continuous_eval.dist (d.continuous.comp continuous_snd)) continuous_const
  obtain ⟨u,v,hu,-,hd,hv,hh⟩ := generalized_tube_lemma
    (isCompact_singleton (x := d)) (isCompact_Icc (a := 0) (b := T)) ho (by
      rintro ⟨_,t⟩ ⟨(rfl : _ = d),-⟩
      simpa using (show 0 < ε from hε))
  filter_upwards [hu.mem_nhds (singleton_subset_iff.mp hd)] with b hb
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) : dist (b t) (d t) ≤ ε :=
    le_of_lt (hh (mk_mem_prod hb (hv ht)))
  exact (back_compare n b.continuous d.continuous x x hdiff hT).trans_lt (by rwa [dist_self])


theorem back_eval {α : Type*} [MeasurableSpace α] {u : α → ℝ → ℝ}
    (hc : ∀ a, Continuous (u a)) (hm : ∀ t ∈ Icc 0 T, Measurable (fun a => u a t))
    (z : ℂ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable (fun a => back (u a) z s) := by
  let d : α → C(ℝ,ℝ) := fun a => ⟨fun r => u a (min (max 0 r) T),
    (hc a).comp ((continuous_const.max continuous_id).min continuous_const)⟩
  have hd : Measurable d := ContinuousMap.measurable_iff_eval.mpr fun r =>
    hm _ ⟨le_min (le_max_left _ _) (hs.1.trans hs.2),min_le_right _ _⟩
  have he (a : α) : back (u a) z s = backwards (ix z.im) (d a) z s :=
    back_causal _ (hc a) (d a).continuous z
      (fun r hr => by simp [d,max_eq_right hr.1,min_eq_left (hr.2.trans hs.2)]) hs.1
  simp_rw [he]
  exact (back_continuous _ z hs.1).measurable.comp hd

theorem back_step (hb : Continuous b) {z : ℂ} (hz : 0 < z.im) (hT : 0 ≤ T) :
    ‖back b z T - z‖ ≤ 2 / z.im * T := by
  have hr : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (back b z) (-(2 / (back b z s - b s))) (Icc 0 T) s :=
    fun s hs => (back_deriv hb hz hs.1).hasDerivWithinAt
  have hn (s) (hs : s ∈ Ico 0 T) : ‖-(2 / (back b z s - b s))‖ ≤ 2 / z.im := by
    rw [norm_neg,norm_div]
    norm_num
    exact div_le_div_of_nonneg_left (by norm_num) hz
      ((back_height hb hz hs.1).trans (gap _ _))
  simpa only [back_zero,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' hr hn T ⟨hT,le_rfl⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Weight.lean
/-! # A weight for the derivative of the reverse flow -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {s y g : ℝ}

def H (b : ℝ → ℝ) (y s : ℝ) := (back b (pole y) s).re
def Y (b : ℝ → ℝ) (y s : ℝ) := (back b (pole y) s).im
def X (b : ℝ → ℝ) (y s : ℝ) := H b y s - b s
def sq (x h : ℝ) := x^2+h^2
def A (b : ℝ → ℝ) (y s : ℝ) := sq (X b y s) (Y b y s)
def rate (g x h : ℝ) := (4 * (x^2 - h^2) / sq x h - g^2) / sq x h

/-- Extend the integrand to negative times with its initial value. -/
def speed (b : ℝ → ℝ) (g y s : ℝ) :=
  rate g (X b y (max s 0)) (Y b y (max s 0))
def D (b : ℝ → ℝ) (g y s : ℝ) := exp (∫ v in (0:ℝ)..s, speed b g y v)
def energy (b : ℝ → ℝ) (g y s : ℝ) := D b g y s * A b y s

theorem ppos (hy : 0 < y) : 0 < (pole y).im := by rwa [pole_im]

theorem height (hb : Continuous b) (hy : 0 < y) (hs : 0 ≤ s) : y ≤ Y b y s := by
  simpa only [pole_im,Y] using back_height hb (ppos hy) hs

theorem high (hb : Continuous b) (hy : 0 < y) (hs : 0 ≤ s) : y^2 ≤ A b y s :=
  le_add_of_nonneg_of_le (sq_nonneg _) (sq_le_sq' (by linarith [height hb hy hs]) (height hb hy hs))

theorem apos (hb : Continuous b) (hy : 0 < y) (hs : 0 ≤ s) : 0 < A b y s :=
  (sq_pos_of_pos hy).trans_le (high hb hy hs)

theorem H_deriv (hb : Continuous b) (hy : 0 < y) (hs : 0 ≤ s) :
    HasDerivAt (H b y) (-2 * X b y s / A b y s) s := by
  convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (back_deriv hb (ppos hy) hs) using 1
  simp [A,sq,X,H,Y,Complex.div_re,Complex.normSq_apply,pow_two,neg_div]

theorem Y_deriv (hb : Continuous b) (hy : 0 < y) (hs : 0 ≤ s) :
    HasDerivAt (Y b y) (2 * Y b y s / A b y s) s := by
  convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (back_deriv hb (ppos hy) hs) using 1
  simp [A,sq,X,H,Y,Complex.div_im,Complex.normSq_apply,pow_two]

theorem speed_cont (hb : Continuous b) (hy : 0 < y) (g : ℝ) :
    Continuous (speed b g y) := by
  have hX : Continuous (X b y) := (back_cont hb _).re.sub hb
  have hY : Continuous (Y b y) := (back_cont hb _).im
  have hn (v : ℝ) : sq (X b y (max v 0)) (Y b y (max v 0)) ≠ 0 :=
    (apos hb hy (le_max_right _ _)).ne'
  have ha : Continuous (A b y) := (hX.pow 2).add (hY.pow 2)
  have hm : Continuous (fun s : ℝ => max s 0) := continuous_id.max continuous_const
  exact ((((continuous_const.mul (((hX.comp hm).pow 2).sub
    ((hY.comp hm).pow 2))).div (ha.comp hm) hn).sub continuous_const).div (ha.comp hm) hn)

theorem D_deriv (hb : Continuous b) (hy : 0 < y) (g s : ℝ) :
    HasDerivAt (D b g y) (D b g y s * speed b g y s) s := by
  have hc := speed_cont hb hy g
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp

theorem D_cont (hb : Continuous b) (hy : 0 < y) (g : ℝ) : Continuous (D b g y) :=
  continuous_iff_continuousAt.mpr fun s => (D_deriv hb hy g s).continuousAt

theorem D_pos (b : ℝ → ℝ) (g y s : ℝ) : 0 < D b g y s := exp_pos _

theorem energy_pos (hb : Continuous b) (hy : 0 < y) (g : ℝ) (hs : 0 ≤ s) :
    0 < energy b g y s := mul_pos (D_pos _ _ _ _) (apos hb hy hs)

theorem rate_bound {x h : ℝ} (ha : 0 < sq x h) (g : ℝ) :
    |rate g x h| ≤ (4 + g^2) / sq x h := by
  have hq : |4 * (x^2-h^2) / sq x h| ≤ 4 := by
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by unfold sq; constructor <;> nlinarith))
      (by norm_num)
  rw [rate,abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add hq (abs_of_nonneg (sq_nonneg g)).le)) ha.le

theorem D_bound (hb : Continuous b) (hy : 0 < y) (g : ℝ) {T : ℝ} (hs : s ∈ Icc 0 T) :
    D b g y s ≤ exp (T * ((4+g^2) / y^2)) := by
  have hc := speed_cont hb hy g
  apply exp_le_exp.mpr
  apply (intervalIntegral.integral_mono_on hs.1 (hc.intervalIntegrable 0 s)
    (intervalIntegrable_const (c := (4+g^2) / y^2)) ?_).trans
  · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact mul_le_mul_of_nonneg_right hs.2 (by positivity)
  intro t ht
  rw [speed,max_eq_left ht.1]
  exact (le_abs_self _).trans ((rate_bound (apos hb hy ht.1) g).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (high hb hy ht.1)))

end Thesis.TraceFlow

end
end

-- Source: Stage6/Cancellation.lean
/-! # An exact reverse-flow identity with the terminal Brownian value held fixed -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {g t s y v : ℝ}

def lin (b : ℝ → ℝ) (g y s : ℝ) :=
  D b g y s * (2*g*((speed b g y s - 2/A b y s) * X b y s))
def quad (b : ℝ → ℝ) (g y s : ℝ) := D b g y s * speed b g y s * g^2

def frozen (b : ℝ → ℝ) (g y t s : ℝ) :=
  D (turn b t) g y s *
    (sq (H (turn b t) y s + b t) (Y (turn b t) y s) - g^2 * (t-s))

def compensation (b : ℝ → ℝ) (g y t s : ℝ) (v : ℝ) :=
  lin (turn b t) g y s * v + quad (turn b t) g y s * (v^2-(t-s))

theorem cancel (x h g v a d : ℝ) (ha : sq x h ≠ 0) :
    d * rate g x h * (sq (x+g*v) h - g^2*a) +
      d * (2*(x+g*v)*(-2*x/sq x h) + 2*h*(2*h/sq x h) + g^2) =
    d * (2*g*((rate g x h - 2/sq x h)*x)) * v +
      d * rate g x h * g^2 * (v^2-a) := by
  unfold rate
  field_simp
  unfold sq
  ring

theorem frozen_deriv (hb : Continuous b) (hy : 0 < y) (hs : 0 ≤ s)
    (hv : b (t-s) = g*v) :
    HasDerivAt (frozen b g y t) (compensation b g y t s v) s := by
  have hc := turn_cont hb t
  have hd := (D_deriv hc hy g s).mul
    ((((H_deriv hc hy hs).add_const (b t)).pow 2).add
      ((Y_deriv hc hy hs).pow 2) |>.sub (((hasDerivAt_id' s).const_sub t).const_mul (g^2)))
  have he : H (turn b t) y s + b t = X (turn b t) y s + g*v := by
    rw [X,turn,hv]
    ring
  convert! hd using 1
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,compensation,lin,quad,he,speed,max_eq_left hs,Nat.cast_ofNat,Nat.reduceSub,
    pow_one,mul_neg,mul_one,sub_neg_eq_add]
  exact (cancel _ _ g v (t-s) (D (turn b t) g y s) (apos hc hy hs).ne').symm

theorem frozen_end (h0 : b 0 = 0) (g y t : ℝ) :
    frozen b g y t t = energy (turn b t) g y t := by
  simp [frozen,energy,A,X,turn,h0,sub_neg_eq_add]

theorem frozen_start (b : ℝ → ℝ) (g y t : ℝ) :
    frozen b g y t 0 = y^2 + (b t)^2 - g^2*t := by
  simp [frozen,D,H,Y,sq,back_zero,pole,add_comm]

theorem coeff_cont (hb : Continuous b) (hy : 0 < y) (g : ℝ) :
    ContinuousOn (lin b g y) (Ici 0) ∧ Continuous (quad b g y) := by
  have hX : Continuous (X b y) := (back_cont hb _).re.sub hb
  have hY : Continuous (Y b y) := (back_cont hb _).im
  have ha : Continuous (A b y) := (hX.pow 2).add (hY.pow 2)
  have hd := D_cont hb hy g
  have hr := speed_cont hb hy g
  exact ⟨hd.continuousOn.mul (continuousOn_const.mul
    ((hr.continuousOn.sub (continuousOn_const.div ha.continuousOn
      (fun _ hs => (apos hb hy hs).ne'))).mul hX.continuousOn)),(hd.mul hr).mul continuous_const⟩

theorem coeff_bound (hy : 0 < y) (g t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ → ℝ, Continuous b → ∀ s ∈ Icc 0 t,
        |lin b g y s| ≤ C ∧ |quad b g y s| ≤ C := by
  let d := exp (t * ((4+g^2)/y^2))
  refine ⟨max (d * (|2*g| * ((4+g^2+2)/y))) (d * ((4+g^2)/y^2) * |g^2|),
    le_max_of_le_left (by unfold d; positivity),?_⟩
  intro b hb s hs
  have hd : |D b g y s| ≤ d := by rw [abs_of_pos (D_pos _ _ _ _)]; exact D_bound hb hy g hs
  have ha := apos hb hy hs.1
  have hr : |speed b g y s| ≤ (4+g^2)/A b y s := by
    rw [speed,max_eq_left hs.1]
    exact rate_bound ha g
  have hl : |speed b g y s - 2 / A b y s| ≤ (4+g^2+2)/A b y s := by
    rw [add_div]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add hr le_rfl
  have hx : |X b y s| ≤ A b y s / y := by
    rw [le_div_iff₀ hy]
    have hu := height hb hy hs.1
    unfold A sq
    nlinarith [sq_abs (X b y s),sq_nonneg (|X b y s| - y)]
  constructor
  · refine le_max_of_le_left ?_
    simp only [lin,abs_mul]
    apply mul_le_mul hd _ (by positivity) (by unfold d; positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul hl hx (by positivity) (by positivity)).trans
    field_simp
    exact le_rfl
  · refine le_max_of_le_right ?_
    rw [quad,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hd (hr.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (high hb hy hs.1)))
      (abs_nonneg _) (by unfold d; positivity)) (abs_nonneg _)

end Thesis.TraceFlow

end
end

-- Source: Stage6/Future.lean
/-! # What the reverse equation observes at a deterministic reverse time -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Sampling
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {s t y g : ℝ} {u : Ω → ℝ → ℝ} {B : ℝ≥0 → Ω → ℝ}

theorem coeff_meas (hc : ∀ w, Continuous (u w))
    (hm : ∀ v ∈ Icc 0 s, Measurable (fun w => u w v))
    (hy : 0 < y) (g : ℝ) (hs : 0 ≤ s) :
    Measurable (fun w => lin (u w) g y s) ∧ Measurable (fun w => quad (u w) g y s) := by
  have hx (v) (hv : v ∈ Icc 0 s) : Measurable (fun w => X (u w) y v) :=
    (Complex.continuous_re.measurable.comp (back_eval hc hm _ hv)).sub (hm v hv)
  have ha (v) (hv : v ∈ Icc 0 s) : Measurable (fun w => Y (u w) y v) :=
    Complex.continuous_im.measurable.comp (back_eval hc hm _ hv)
  have hr (v) (hv : v ∈ Icc 0 s) : Measurable (fun w => speed (u w) g y v) := by
    have h₁ := hx v hv
    have h₂ := ha v hv
    simp only [speed,max_eq_left hv.1,rate,sq]
    fun_prop
  have hd : Measurable (fun w => D (u w) g y s) := by
    let f := fun v w => speed (u w) g y (min s (max v 0))
    have hf : Measurable (Function.uncurry f) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun w => (speed_cont (hc w) hy g).comp (continuous_const.min (continuous_id.max continuous_const)))
        (fun v => hr _ ⟨le_min hs (le_max_right _ _),min_le_left _ _⟩)
    have he (w) : D (u w) g y s = exp (∫ v in Ioc 0 s, f v w) := by
      rw [D,intervalIntegral.integral_of_le hs]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      simp only [f,max_eq_left hv.1.le,min_eq_right hv.2]
    simp_rw [he]
    exact (hf.stronglyMeasurable.integral_prod_left).measurable.exp
  have h₁ := hx s ⟨hs,le_rfl⟩
  have h₂ := ha s ⟨hs,le_rfl⟩
  have h₃ := hr s ⟨hs,le_rfl⟩
  unfold lin quad A sq
  constructor <;> fun_prop

abbrev future (B : ℝ≥0 → Ω → ℝ) (v : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w (a : ℝ≥0) => B (v.toNNReal + a) w - B v.toNNReal w) inferInstance

theorem future_le (h : Driver P B) (v : ℝ) : future B v ≤ m :=
  measurable_iff_comap_le.mp (Measurable.of_eval fun _ => (h.meas _).sub (h.meas _))

omit m in
theorem after (B : ℝ≥0 → Ω → ℝ) {v x : ℝ} (h : v ≤ x) :
    Measurable[future B v] (fun w => raw B x w - raw B v w) := by
  let a := x.toNNReal - v.toNNReal
  have h₁ : v.toNNReal + a = x.toNNReal := add_tsub_cancel_of_le (Real.toNNReal_mono h)
  have hm : Measurable[future B v] (fun w (r : ℝ≥0) =>
      B (v.toNNReal + r) w - B v.toNNReal w) := Measurable.of_comap_le le_rfl
  have he := (measurable_pi_apply a).comp hm
  simpa only [raw,Function.comp_def,h₁] using he

theorem future_observations (h : Driver P B) (g : ℝ) (hy : 0 < y) (t : ℝ) (hs : 0 ≤ s) :
    Measurable[future B (t-s)] (fun w => lin (turn (drive B g w) t) g y s) ∧
    Measurable[future B (t-s)] (fun w => quad (turn (drive B g w) t) g y s) := by
  have hc := fun w => turn_cont (h.scaled g w) t
  have hm (v) (hv : v ∈ Icc 0 s) :
      Measurable[future B (t-s)] (fun w => turn (drive B g w) t v) := by
    have he : (fun w => turn (drive B g w) t v) =
        (fun w => g * ((raw B (t-v) w - raw B (t-s) w) - (raw B t w - raw B (t-s) w))) := by
      funext w
      unfold turn drive
      ring
    rw [he]
    exact measurable_const.mul ((after B (sub_le_sub_left hv.2 _)).sub
      (after B (sub_le_self _ hs)))
  let _ := future B (t-s)
  exact coeff_meas hc hm hy g hs

theorem independent (h : Driver P B) (v : ℝ) {Z : Ω → ℝ} (hz : Measurable[future B v] Z)
    {f : ℝ → ℝ} (hf : Measurable f) : IndepFun Z (f ∘ raw B v) P := by
  have hi : Indep (future B v) (MeasurableSpace.comap (raw B v) inferInstance) P :=
    (h.law.indepFun_shift v.toNNReal).comp measurable_id
      (measurable_pi_apply (⟨v.toNNReal,le_rfl⟩ : Iic v.toNNReal))
  have he : IndepFun Z (raw B v) P :=
    indep_of_indep_of_le_left hi (measurable_iff_comap_le.mp hz)
  exact he.comp measurable_id hf

end Thesis.TraceFlow

end
end

-- Source: Stage6/Mean.lean
/-! # The two centered terms in the reverse identity -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Sampling
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {s t y g : ℝ} {B : ℝ≥0 → Ω → ℝ}

theorem moments (h : Driver P B) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (raw B v) P ∧ (∫ w, raw B v w ∂P) = 0 ∧
      Integrable (fun w => (raw B v w)^2) P ∧ (∫ w, (raw B v w)^2 ∂P) = v := by
  have := (h.law.hasLaw_eval 0).isProbabilityMeasure
  have hl := h.law.hasLaw_eval v.toNNReal
  have h2 : MemLp (raw B v) 2 P := hl.hasGaussianLaw.memLp (by simp)
  have h0 : (∫ w, raw B v w ∂P) = 0 := by
    rw [raw,hl.integral_eq,integral_id_gaussianReal]
  have he := hl.variance_eq
  unfold raw at h2 h0
  rw [variance_eq_sub h2,variance_id_gaussianReal,Real.coe_toNNReal _ hv] at he
  refine ⟨h.law.integrable_eval _,h0,h2.integrable_sq,?_⟩
  rw [h0,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  exact he

variable [IsProbabilityMeasure P]

theorem center (h : Driver P B) (v : ℝ) {Z : Ω → ℝ} (hz : Measurable[future B v] Z)
    {C : ℝ} (hC : ∀ w, |Z w| ≤ C) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun w => f (raw B v w)) P) (h0 : (∫ w, f (raw B v w) ∂P) = 0) :
    Integrable (fun w => Z w * f (raw B v w)) P ∧ (∫ w, Z w * f (raw B v w) ∂P) = 0 := by
  have hm : AEStronglyMeasurable Z P := (hz.mono (future_le h v) le_rfl).aestronglyMeasurable
  have hj : Integrable Z P := (integrable_const C).mono' hm
    (Eventually.of_forall fun w => by simpa using hC w)
  have ha := independent h v hz hf
  exact ⟨ha.integrable_mul hj hi,(ha.integral_mul_eq_mul_integral hm hi.aestronglyMeasurable).trans
    (by rw [show (∫ w, (f ∘ raw B v) w ∂P) = 0 from h0,mul_zero])⟩

def cost (B : ℝ≥0 → Ω → ℝ) (g y t s : ℝ) (w : Ω) :=
  compensation (drive B g w) g y t s (raw B (t-s) w)

theorem cost_bound (h : Driver P B) (hy : 0 < y) (g : ℝ) (ht : 0 ≤ t) :
    ∃ M, ∀ s ∈ Icc 0 t, Integrable (cost B g y t s) P ∧
      (∫ w, cost B g y t s w ∂P) = 0 ∧ (∫ w, ‖cost B g y t s w‖ ∂P) ≤ M := by
  obtain ⟨C,hC,hb⟩ := coeff_bound hy g t
  refine ⟨C * (1+2*t+t),?_⟩
  intro s hs
  let v := t-s
  have hv : 0 ≤ v := sub_nonneg.mpr hs.2
  have hv' : v ≤ t := sub_le_self _ hs.1
  obtain ⟨hi,h0,hj,hv₂⟩ := moments h hv
  have hl := future_observations h g hy t hs.1
  have hu := fun w => hb _ (turn_cont (h.scaled g w) t) s hs
  have ha := center h v hl.1 (fun w => (hu w).1) (f := id) measurable_id hi h0
  have hd := center h v hl.2 (fun w => (hu w).2) (f := fun x => x^2-v) (by fun_prop)
    (by simpa only [Pi.sub_apply,Pi.sub_def] using (hj.sub (integrable_const v))) (by
      rw [integral_sub hj (integrable_const v),hv₂,integral_const,probReal_univ,one_smul,sub_self])
  have hint : Integrable (cost B g y t s) P := ha.1.add hd.1
  refine ⟨hint,(integral_add ha.1 hd.1).trans (by rw [ha.2,hd.2,add_zero]),?_⟩
  have hm := ((integrable_const (μ := P) (1:ℝ)).add (hj.const_mul 2)).add (integrable_const t)
  apply (integral_mono hint.norm (hm.const_mul C) ?_).trans
  · simp only [Pi.add_apply,integral_const_mul]
    have hx : Integrable (fun w => 1 + 2*(raw B v w)^2) P := (integrable_const _).add (hj.const_mul 2)
    rw [integral_add hx (integrable_const t),
      integral_add (integrable_const _) (hj.const_mul 2), integral_const_mul,hv₂,
      integral_const,integral_const,probReal_univ,one_smul,one_smul]
    gcongr
  intro w
  simp only [cost,compensation,Real.norm_eq_abs,Pi.add_apply]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hx : |raw B v w| ≤ 1 + (raw B v w)^2 := by
    have hh := sq_nonneg (|raw B v w| - 1)
    nlinarith [sq_abs (raw B v w)]
  have hy' : |(raw B v w)^2-v| ≤ (raw B v w)^2+t := by
    rw [abs_le]; constructor <;> nlinarith
  apply (add_le_add (mul_le_mul (hu w).1 hx (abs_nonneg _) hC)
    (mul_le_mul (hu w).2 hy' (abs_nonneg _) hC)).trans
  dsimp [v]
  exact le_of_eq (by ring)

end Thesis.TraceFlow

end
end

-- Source: Stage6/Estimate.lean
/-! # The exact second-moment identity at deterministic horizons -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Sampling
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {t y : ℝ} {B : ℝ≥0 → Ω → ℝ}

theorem cost_cont (h : Driver P B) (hy : 0 < y) (g t : ℝ) (w : Ω) :
    Continuous (fun s => cost B g y t (max s 0) w) := by
  obtain ⟨hl,hq⟩ := coeff_cont (turn_cont (h.scaled g w) t) hy g
  have hm : Continuous (fun s : ℝ => max s 0) := continuous_id.max continuous_const
  have hc := (h.cont w).comp (continuous_const (y := t) |>.sub hm)
  exact ((hl.comp_continuous hm (fun s => le_max_right s 0)).mul hc).add
    ((hq.comp hm).mul ((hc.pow 2).sub (continuous_const.sub hm)))

theorem cost_joint (h : Driver P B) (hy : 0 < y) (g t : ℝ) :
    Measurable (Function.uncurry fun s => cost B g y t (max s 0)) := by
  refine measurable_uncurry_of_continuous_of_measurable (cost_cont h hy g t) ?_
  intro s
  obtain ⟨hl,hq⟩ := future_observations h g hy t (le_max_right s 0)
  have hm := future_le h (t-max s 0)
  have hv := h.meas (t-max s 0).toNNReal
  exact ((hl.mono hm le_rfl).mul hv).add
    ((hq.mono hm le_rfl).mul ((hv.pow_const 2).sub measurable_const))

theorem cost_identity (h : Driver P B) (hy : 0 < y) (g : ℝ) (ht : 0 ≤ t) (w : Ω) :
    energy (turn (drive B g w) t) g y t =
      (y^2 + g^2*((raw B t w)^2-t)) + ∫ s in Ioc 0 t, cost B g y t (max s 0) w := by
  have hc := cost_cont h hy g t w
  have hd (s) (hs : s ∈ uIcc 0 t) : HasDerivAt (frozen (drive B g w) g y t)
      (cost B g y t (max s 0) w) s := by
    rw [uIcc_of_le ht] at hs
    rw [max_eq_left hs.1]
    exact frozen_deriv (h.scaled g w) hy hs.1 rfl
  have h0 : drive B g w 0 = 0 := by simp [drive,raw,h.starts]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht,frozen_end h0,frozen_start] at he
  rw [he,show drive B g w t = g*raw B t w from rfl]
  ring

variable [IsProbabilityMeasure P]

theorem fubini_zero {f : ℝ → Ω → ℝ} (hf : Measurable (Function.uncurry f))
    {M : ℝ} (hh : ∀ s ∈ Ioc 0 t, Integrable (f s) P ∧
      (∫ w, f s w ∂P) = 0 ∧ (∫ w, ‖f s w‖ ∂P) ≤ M) :
    Integrable (fun w => ∫ s in Ioc 0 t, f s w) P ∧
    (∫ w, (∫ s in Ioc 0 t, f s w) ∂P) = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have ha : ∀ᵐ s ∂μ, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hi : Integrable (Function.uncurry f) (μ.prod P) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨ha.mono fun s hs => (hh s hs).1,?_⟩
    refine (integrable_const M).mono' (hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable) ?_
    filter_upwards [ha] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hh s hs).2.2
  refine ⟨hi.integral_prod_right,(integral_integral_swap (f := f) hi).symm.trans ?_⟩
  exact integral_eq_zero_of_ae (ha.mono fun s hs => (hh s hs).2.1)

theorem energy_mean (h : Driver P B) (hy : 0 < y) (g : ℝ) (ht : 0 ≤ t) :
    Integrable (fun w => energy (turn (drive B g w) t) g y t) P ∧
    (∫ w, energy (turn (drive B g w) t) g y t ∂P) = y^2 := by
  obtain ⟨M,hM⟩ := cost_bound h hy g ht
  obtain ⟨hi,he⟩ := fubini_zero (t := t) (cost_joint h hy g t) (M := M)
    (fun s hs => by rw [max_eq_left hs.1.le]; exact hM s ⟨hs.1.le,hs.2⟩)
  obtain ⟨-,-,hp,hp'⟩ := moments h ht
  have hj : Integrable (fun w => (raw B t w)^2 - t) P := hp.sub (integrable_const _)
  have hk : Integrable (fun w => y^2 + g^2*((raw B t w)^2-t)) P :=
    (integrable_const _).add (hj.const_mul _)
  simp_rw [cost_identity h hy g ht]
  refine ⟨hk.add hi,?_⟩
  rw [integral_add hk hi,he,integral_add (integrable_const _) (hj.const_mul _),
    integral_const_mul,integral_sub hp (integrable_const _),hp',integral_const,integral_const,
    probReal_univ,one_smul,one_smul]
  ring

end Thesis.TraceFlow

end
end

-- Source: Stage6/Distortion.lean
/-! # A two-point estimate with a hyperbolic correction -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

def growth (x h u k : ℝ) := 4 * (x*u-h*k) / (sq x h * sq u k)
def sep (x h u k : ℝ) := sq (x-u) (h-k)
def loss (x h u k : ℝ) :=
  -2 * (sep x h u k / (h*k)) * (sep x h u k + 4*h*k) / (sq x h * sq u k)

theorem cross_bound (x h u k a : ℝ) (hh : 0 < h) (hk : 0 < k) :
    a * (growth x h u k - 4*(x^2-h^2)/sq x h^2) ≤
      1 / sq x h + 4*a^2 * sep x h u k / (sq x h * sq u k) := by
  let A := sq x h
  let B := sq u k
  let c := (x*u-h*k)*A-(x^2-h^2)*B
  let d := sep x h u k
  have ha : 0 < A := by unfold A sq; positivity
  have hb : 0 < B := by unfold B sq; positivity
  have hc : c^2 ≤ A^2 * B * d := by
    have he : A^2 * B * d = c^2 + ((x*k+h*u)*A-2*x*h*B)^2 := by
      unfold c d A B sep sq
      ring
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hu : 4*a*c ≤ A*B + 4*a^2 * A*d := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    nlinarith only [sq_nonneg (A*B-2*a*c), mul_le_mul_of_nonneg_left hc (sq_nonneg a)]
  change a * (4 * (x*u-h*k) / (A * B) - 4*(x^2-h^2)/A^2) ≤
    1 / A + 4*a^2 * d / (A*B)
  field_simp
  unfold c at hu
  linarith

theorem decay {g m x h u k : ℝ} (hm : 5 ≤ m * (4-g^2)) (hh : 0 < h) (hk : 0 < k) :
    (m+1) * growth x h u k + (m+1)^2 * loss x h u k -
      m * (rate g x h + 4/sq x h) ≤ 0 := by
  have ha : 0 < sq x h := by unfold sq; positivity
  have hb : 0 < sq u k := by unfold sq; positivity
  have hd : 0 ≤ sep x h u k := by unfold sep sq; positivity
  have he : loss x h u k ≤ -4 * sep x h u k / (sq x h * sq u k) := by
    unfold loss
    apply div_le_div_of_nonneg_right _ (by positivity)
    field_simp
    nlinarith [mul_nonneg hd (mul_pos hh hk).le]
  have hu : 4*(x^2-h^2)/sq x h^2 ≤ 4/sq x h := by
    field_simp
    unfold sq
    nlinarith
  have hr : rate g x h = 4*(x^2-h^2)/sq x h^2 - g^2/sq x h := by
    unfold rate
    field_simp
  rw [hr]
  have hv := cross_bound x h u k (m+1) hh hk
  have hw := mul_le_mul_of_nonneg_left he (sq_nonneg (m+1))
  have hz := div_le_div_of_nonneg_right hm ha.le
  simp only [div_eq_mul_inv] at hv hw hu hz ⊢
  linarith

theorem has_rate_pow {f : ℝ → ℝ} {v s : ℝ}
    (hf : HasDerivAt f (f s * v) s) (n : ℕ) :
    HasDerivAt (fun t => f t ^ n) (f s ^ n * (n * v)) s := by
  cases n with
  | zero => simp; exact hasDerivAt_const _ _
  | succ n =>
    convert! hf.pow (n+1) using 1
    rw [Nat.add_sub_cancel,pow_succ]
    ring

end Thesis.TraceFlow

end
end

-- Source: Stage6/Pair.lean
/-! # Comparing the images of two nearby points under the inverse map -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {z : ℂ} {y s t g : ℝ} {m : ℕ}

def dx (b : ℝ → ℝ) (z : ℂ) (s : ℝ) := (back b z s).re - b s
def ht (b : ℝ → ℝ) (z : ℂ) (s : ℝ) := (back b z s).im
def widthSq (b : ℝ → ℝ) (y : ℝ) (z : ℂ) (s : ℝ) :=
  dist (back b (pole y) s) (back b z s) ^ 2

theorem width_eq (b : ℝ → ℝ) (y : ℝ) (z : ℂ) (s : ℝ) :
    widthSq b y z s = sep (X b y s) (Y b y s) (dx b z s) (ht b z s) := by
  rw [widthSq,dist_eq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,sep,sq,X,Y,H,dx,ht,sub_sub_sub_cancel_right,pow_two]

theorem coords (hb : Continuous b) (hz : 0 < z.im) (hs : 0 ≤ s) :
    HasDerivAt (fun v => (back b z v).re)
      (-2 * dx b z s / sq (dx b z s) (ht b z s)) s ∧
    HasDerivAt (ht b z) (2 * ht b z s / sq (dx b z s) (ht b z s)) s := by
  constructor
  · convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (back_deriv hb hz hs) using 1
    simp [sq,dx,ht,Complex.div_re,Complex.normSq_apply,pow_two,neg_div]
  · convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (back_deriv hb hz hs) using 1
    simp [sq,dx,ht,Complex.div_im,Complex.normSq_apply,pow_two]

theorem width_deriv (hb : Continuous b) (hy : 0 < y) (hz : 0 < z.im) (hs : 0 ≤ s) :
    HasDerivAt (widthSq b y z)
      (widthSq b y z s * growth (X b y s) (Y b y s) (dx b z s) (ht b z s)) s := by
  obtain ⟨hu,hk⟩ := coords hb hz hs
  have hd := (((H_deriv hb hy hs).sub hu).pow 2).add (((Y_deriv hb hy hs).sub hk).pow 2)
  have he : H b y s - (back b z s).re = X b y s - dx b z s := by simp [X,dx]
  have ha := apos hb hy hs
  have hh : 0 < ht b z s := hz.trans_le (back_height hb hz hs)
  have hq : 0 < sq (dx b z s) (ht b z s) := by unfold sq; positivity
  rw [width_eq]
  convert! hd using 1
  · funext v
    rw [widthSq,dist_eq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply,H,Y,ht,pow_two]
  · simp only [Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,he,growth,sep]
    unfold A at ha ⊢
    field_simp
    unfold sq
    ring

def ratio (b : ℝ → ℝ) (y : ℝ) (z : ℂ) (s : ℝ) :=
  widthSq b y z s / (Y b y s * ht b z s)

theorem ratio_deriv (hb : Continuous b) (hy : 0 < y) (hz : 0 < z.im) (hs : 0 ≤ s) :
    HasDerivAt (ratio b y z)
      (loss (X b y s) (Y b y s) (dx b z s) (ht b z s)) s := by
  have ha := apos hb hy hs
  have hh : 0 < ht b z s := hz.trans_le (back_height hb hz hs)
  have hh' := hy.trans_le (height hb hy hs)
  have hq : 0 < sq (dx b z s) (ht b z s) := by unfold sq; positivity
  have hd := (width_deriv hb hy hz hs).div ((Y_deriv hb hy hs).mul
    (coords hb hz hs).2) (mul_pos hh' hh).ne'
  convert! hd using 1
  simp only [Pi.mul_apply,width_eq,growth,loss]
  unfold A at ha ⊢
  field_simp
  unfold sep sq
  ring

def normalized (b : ℝ → ℝ) (g y : ℝ) (z : ℂ) (m : ℕ) (s : ℝ) :=
  widthSq b y z s ^ (m+1) * exp (((m:ℝ)+1)^2 * ratio b y z s) /
    (D b g y s * Y b y s ^ 2)^m

theorem normalized_decreases (hb : Continuous b) (hy : 0 < y) (hz : 0 < z.im)
    (hm : 5 ≤ (m:ℝ) * (4-g^2)) (hs : 0 ≤ s) :
    ∃ d ≤ 0, HasDerivAt (normalized b g y z m) d s := by
  let x := X b y s
  let h := Y b y s
  let u := dx b z s
  let k := ht b z s
  have hk : 0 < k := hz.trans_le (back_height hb hz hs)
  have hh : 0 < h := hy.trans_le (height hb hy hs)
  have ha := D_pos b g y s
  have hu : HasDerivAt (fun t => D b g y t * Y b y t^2)
      (D b g y s * Y b y s^2 * (rate g x h + 4 / sq x h)) s := by
    convert! (D_deriv hb hy g s).mul ((Y_deriv hb hy hs).pow 2) using 1
    simp only [Pi.pow_apply,speed,max_eq_left hs,Nat.cast_ofNat,Nat.reduceSub,pow_one,x,h,A]
    ring
  have hd := (has_rate_pow (width_deriv hb hy hz hs) (m+1)).mul
    (((ratio_deriv hb hy hz hs).const_mul (((m:ℝ)+1)^2)).exp)
  have hp := pow_pos (mul_pos ha (sq_pos_of_pos hh)) m
  have hn : 0 ≤ normalized b g y z m s :=
    div_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (exp_pos _).le) hp.le
  refine ⟨_,mul_nonpos_of_nonneg_of_nonpos hn (decay hm hh hk (x := x) (u := u)),?_⟩
  convert! hd.div (has_rate_pow hu m) hp.ne' using 1
  simp only [Pi.mul_apply,normalized,Nat.cast_add,Nat.cast_one,x,h,u,k]
  dsimp [h] at hp
  generalize (D b g y s * Y b y s ^ 2) ^ m = d at hp ⊢
  field_simp

end Thesis.TraceFlow

end
end

-- Source: Stage6/Oscillation.lean
/-! # A quantitative bound on the diameter of the inverse image of a box -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {z : ℂ} {y s t g : ℝ} {m M : ℕ}

def factorC (m M : ℕ) := (((M:ℝ)+4)^2)^(m+1) * exp (((m:ℝ)+1)^2 * (2*((M:ℝ)+4)^2))

theorem factorC_pos (m M : ℕ) : 0 < factorC m M := by unfold factorC; positivity

theorem pair_bound (hb : Continuous b) (hy : 0 < y) (hz : y/2 ≤ z.im)
    (hd : dist (pole y) z ≤ ((M:ℝ)+4)*y) (hm : 5 ≤ (m:ℝ) * (4-g^2)) (hs : 0 ≤ s) :
    widthSq b y z s ^ (m+1) ≤ factorC m M * y^2 * (energy b g y s)^m := by
  have hp := (half_pos hy).trans_le hz
  let f := normalized b g y z m
  have h (a) (ha : a ∈ Ici (0:ℝ)) : DifferentiableAt ℝ f a ∧ deriv f a ≤ 0 := by
    obtain ⟨d,h₁,h₂⟩ := normalized_decreases hb hy hp hm ha
    exact ⟨h₂.differentiableAt,h₂.deriv.le.trans h₁⟩
  have ha : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun a ha => (h a ha).1.continuousAt.continuousWithinAt)
      (fun a ha => (h a (interior_subset ha)).1.differentiableWithinAt)
      (fun a ha => (h a (interior_subset ha)).2)
  have h₀ : f 0 ≤ factorC m M * y^2 := by
    have hw : widthSq b y z 0 ≤ ((M:ℝ)+4)^2*y^2 := by
      simp only [widthSq,back_zero]
      rw [← mul_pow]
      exact pow_le_pow_left₀ dist_nonneg hd 2
    have hy₀ : Y b y 0 = y := by rw [Y,back_zero,pole_im]
    have hr : ratio b y z 0 ≤ 2*((M:ℝ)+4)^2 := by
      rw [ratio,hy₀,ht,back_zero,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hy.le) (sq_nonneg ((M:ℝ)+4))]
    have hD : D b g y 0 = 1 := by simp [D]
    unfold f normalized
    rw [hy₀,hD,one_mul,div_le_iff₀ (by positivity)]
    apply (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hw (m+1))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (sq_nonneg (((m:ℝ)+1)))))
      (exp_pos _).le (by positivity)).trans
    rw [factorC,mul_pow,pow_succ (y^2)]
    exact le_of_eq (by ring)
  have hY := hy.trans_le (height hb hy hs)
  have hD := D_pos b g y s
  have hu := (div_le_iff₀ (pow_pos (mul_pos hD (sq_pos_of_pos hY)) m)).mp
    ((ha (show (0:ℝ) ∈ Ici 0 from le_rfl) hs hs).trans h₀)
  have hr : 0 ≤ ratio b y z s := div_nonneg (sq_nonneg _)
    (mul_pos hY (hp.trans_le (back_height hb hp hs))).le
  refine (le_mul_of_one_le_right (pow_nonneg (show 0 ≤ widthSq b y z s from sq_nonneg _) _)
    (one_le_exp (mul_nonneg (sq_nonneg (((m:ℝ)+1))) hr))).trans (hu.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg (X b y s))) hD.le) _)
    (mul_nonneg (factorC_pos m M).le (sq_nonneg _))

def budget (b : ℝ → ℝ) (g y t : ℝ) := energy (turn b t) g y t

theorem inverse_bound (hb : Continuous b) (hy : 0 < y) (hz : y/2 ≤ z.im)
    (hd : dist (pole y) z ≤ ((M:ℝ)+4)*y) (hm : 5 ≤ (m:ℝ) * (4-g^2)) (ht : 0 ≤ t) :
    dist (tipAt b t y) (inverse b t ((b t:ℂ)+z)) ^ (2*(m+1)) ≤
      factorC m M * y^2 * budget b g y t ^ m := by
  have he := pull hb ht ((half_pos hy).trans_le hz) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  rw [sub_self] at he
  have hh : (b t:ℂ) + back (turn b t) z t ∈ Geometry.upper := by
    simpa [Geometry.upper] using ((half_pos hy).trans_le hz).trans_le
      (back_height (turn_cont hb t) ((half_pos hy).trans_le hz) ht)
  have hi := (conformal hb (le_refl (0:ℝ))).right hh
  rw [G_zero,id_eq] at hi
  rw [tip_eq hb ht hy,← he,hi,dist_add_left,pow_mul]
  exact pair_bound (turn_cont hb t) hy hz hd hm ht

end Thesis.TraceFlow

end
end

-- Source: Stage6/Grid.lean
/-! # Summable exceptional events on dyadic grids -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {a b r v g t : ℝ}

def mesh (n : ℕ) := (1/2 : ℝ)^n
def node (n k : ℕ) := k * mesh n
def count (M n : ℕ) := (M+1) * 2^n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem node_pos (n k : ℕ) : 0 ≤ node n k := mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le

theorem eventual_grid (M : ℕ) {bad : ℕ → ℕ → Set Ω} {C q : ℝ}
    (hq : 0 ≤ q) (hq' : 2*q < 1) (h : ∀ n k, P.real (bad n k) ≤ C*q^n) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ k < count M n, w ∉ bad n k := by
  let S := fun n => ⋃ k ∈ Finset.range (count M n), bad n k
  have he (n : ℕ) : P.real (S n) ≤ ((M:ℝ)+1)*C*(2*q)^n := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (s := Finset.range (count M n)) (fun k _ => h n k)).trans
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,count,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
    exact le_of_eq (by ring)
  have hf : (∑' n, P (S n)) ≠ ∞ := by
    have ht := (summable_geometric_of_lt_one (by positivity) hq').mul_left (((M:ℝ)+1)*C)
    refine ne_of_lt ((tsum_le_tsum (fun n => ?_)).trans_lt ht.tsum_ofReal_lt_top)
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P _)] using
      ENNReal.ofReal_le_ofReal (he n)
  filter_upwards [ae_eventually_notMem hf] with w hw
  filter_upwards [hw] with n hn
  exact fun k hk hk' => hn (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,hk'⟩)

theorem budget_grid (h : Driver P B) (hr : 0 < r) (hv : 0 < v) (hb : 2*r^2 < v)
    (g : ℝ) (M : ℕ) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ k < count M n,
      budget (drive B g w) g (r^n) (node n k) < v^n := by
  let F := fun n k w => budget (drive B g w) g (r^n) (node n k)
  let S := fun n k => {w | v^n ≤ F n k w}
  have he (n k) : P.real (S n k) ≤ 1 * (r^2/v)^n := by
    have hp : 0 ≤ᵐ[P] F n k := Eventually.of_forall fun w =>
      (energy_pos (turn_cont (h.scaled g w) _) (pow_pos hr _) g (node_pos n k)).le
    obtain ⟨hi,hm⟩ := energy_mean h (pow_pos hr n) g (node_pos n k)
    have hh := mul_meas_ge_le_integral_of_nonneg hp hi (v^n)
    rw [one_mul,div_pow,le_div_iff₀ (by positivity),mul_comm]
    exact (hh.trans_eq hm).trans_eq (by rw [← pow_mul,← pow_mul,mul_comm n])
  have ha := eventual_grid (P := P) M (by positivity) (by
    rw [← mul_div_assoc,div_lt_iff₀ hv,one_mul]; exact hb) he
  exact ha.mono fun w hw => hw.mono fun n hn k hk => lt_of_not_ge (hn k hk)

end Thesis.TraceFlow

end
end

-- Source: Stage6/Noise.lean
/-! # Brownian oscillation estimates on the same dyadic grids -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Sampling
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {a r g : ℝ}

omit [IsProbabilityMeasure P] in
theorem scaled_increment (h : Driver P B) (g : ℝ) (n k : ℕ) :
    ∃ U, HasLaw U (gaussianReal 0 1) P ∧ ∀ w,
      dist (drive B g w (node n k)) (drive B g w (node n (k+1))) =
        √(mesh n) * ‖g*U w‖ := by
  let v := (node n k).toNNReal
  let c := (mesh n).toNNReal
  have hc : 0 < c := Real.toNNReal_pos.mpr (mesh_pos n)
  have hl := ((h.law.shift v).smul hc.ne').hasLaw_eval 1
  simp only [mul_one] at hl
  have h₁ : (c:ℝ) = mesh n := Real.coe_toNNReal _ (mesh_pos n).le
  have he : v + c = (node n (k+1)).toNNReal := by
    ext
    rw [NNReal.coe_add,h₁,show (v:ℝ) = node n k from Real.coe_toNNReal _ (node_pos n k),
      Real.coe_toNNReal _ (node_pos _ _)]
    simp [node,add_mul]
  rw [he,h₁] at hl
  refine ⟨_,hl,fun w => ?_⟩
  have hp := Real.sqrt_pos_of_pos (mesh_pos n)
  nth_rw 1 [← Real.norm_of_nonneg hp.le]
  rw [← norm_mul,dist_comm,dist_eq_norm]
  congr 1
  unfold drive raw
  dsimp [v]
  field_simp

theorem increment_tail (h : Driver P B) (ha : 0 < a) (hr : 0 < r)
    (g : ℝ) {j : ℕ} (hj : 0 < j) :
    ∃ C : ℝ, ∀ n k : ℕ, P.real {w | a*r^n ≤
      dist (drive B g w (node n k)) (drive B g w (node n (k+1)))} ≤
      C * (((1/2)/r^2)^j)^n := by
  let f := fun x : ℝ => ‖g*x‖^(2*j)
  let μ := gaussianReal 0 1
  let c := ∫ x, f x ∂μ
  have hm : MemLp (id : ℝ → ℝ) (↑(2*j:ℕ)) μ :=
    (HasLaw.id (μ := μ)).hasGaussianLaw.memLp (by finiteness)
  have hf : Integrable f μ := (hm.const_mul g).integrable_norm_pow (by omega)
  refine ⟨c / a^(2*j),fun n k => ?_⟩
  obtain ⟨U,hu,he⟩ := scaled_increment h g n k
  have hi := (hu.integrable_comp hf).const_mul ((mesh n)^j)
  have hn : 0 ≤ᵐ[P] fun w => (mesh n)^j * f (U w) :=
    Eventually.of_forall fun _ => mul_nonneg (pow_nonneg (mesh_pos n).le _) (by unfold f; positivity)
  have hh := mul_meas_ge_le_integral_of_nonneg hn hi ((a*r^n)^(2*j))
  rw [integral_const_mul,show (∫ w, f (U w) ∂P) = c from hu.integral_comp hf.aestronglyMeasurable] at hh
  apply (measureReal_mono (μ := P) (s₂ := {w | (a*r^n)^(2*j) ≤ (mesh n)^j * f (U w)}) ?_).trans
  · apply (le_div_iff₀' (by positivity : 0 < (a*r^n)^(2*j))).mpr hh |>.trans
    change (mesh n)^j * c / (a*r^n)^(2*j) ≤ _
    unfold mesh
    simp only [mul_pow a,div_pow,← pow_mul,mul_comm n j,show n*(2*j)=2*(j*n) from by ring]
    exact le_of_eq (by ring)
  · intro w hw
    rw [mem_ofPred_eq,he] at hw
    have hw' := pow_le_pow_left₀ (by positivity) hw (2*j)
    rw [mul_pow (√(mesh n)),pow_mul (√(mesh n)) 2 j,Real.sq_sqrt (mesh_pos n).le] at hw'
    exact hw'

theorem noise_grid (h : Driver P B) (ha : 0 < a) (hr : 0 < r) (hr' : 1/2 < r^2)
    (g : ℝ) (M : ℕ) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ k < count M n,
      dist (drive B g w (node n k)) (drive B g w (node n (k+1))) < a*r^n := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (1/2)/r^2) ((div_lt_one (by positivity)).mpr hr')
  obtain ⟨j,hj,hq⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  obtain ⟨C,hC⟩ := increment_tail h ha hr g hj
  have he := eventual_grid (P := P) M (by positivity) (by linarith) hC
  exact he.mono fun w hw => hw.mono fun n hn k hk => lt_of_not_ge (hn k hk)

end Thesis.TraceFlow

end
end

-- Source: Stage6/Dyadic.lean
/-! # From adjacent increments to a uniform modulus between grid points -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r t : ℝ} {M n : ℕ}

def idx (t : ℝ) (n : ℕ) := ⌊t / mesh n⌋₊
def lower (t : ℝ) (n : ℕ) := node n (idx t n)

theorem idx_lt (ht : t ∈ Icc 0 (M:ℝ)) (n : ℕ) : idx t n < count M n := by
  have hp := mesh_pos n
  rw [idx,Nat.floor_lt (div_nonneg ht.1 hp.le),div_lt_iff₀ hp,count]
  push_cast
  have hh : (2:ℝ)^n * mesh n = 1 := by rw [mesh,← mul_pow]; norm_num
  rw [mul_assoc,hh,mul_one]
  linarith [ht.2]

theorem lower_le (ht : 0 ≤ t) (n : ℕ) : lower t n ≤ t :=
  (le_div_iff₀ (mesh_pos n)).mp (Nat.floor_le (div_nonneg ht (mesh_pos n).le))

theorem upper_gt (t : ℝ) (n : ℕ) : t < lower t n + mesh n := by
  simpa only [lower,node,idx,add_mul,one_mul] using
    (div_lt_iff₀ (mesh_pos n)).mp (Nat.lt_floor_add_one (t / mesh n))

theorem lower_limit (ht : 0 ≤ t) : Tendsto (lower t) atTop (𝓝 t) := by
  have he : Tendsto mesh atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => t - mesh n) atTop (𝓝 t) by simpa using he.const_sub t)
    tendsto_const_nhds (fun n => by linarith [upper_gt t n]) (lower_le ht)

theorem child (ht : 0 ≤ t) (n : ℕ) :
    idx t (n+1) = 2 * idx t n ∨ idx t (n+1) = 2 * idx t n + 1 := by
  have h₁ := lower_le ht n
  have h₂ := upper_gt t n
  have h₃ := lower_le ht (n+1)
  have h₄ := upper_gt t (n+1)
  have hh : mesh (n+1) = mesh n / 2 := by simp [mesh,pow_succ,div_eq_mul_inv]
  unfold lower node at h₁ h₂ h₃ h₄
  rw [hh] at h₃ h₄
  have hL : 2 * idx t n ≤ idx t (n+1) := by
    by_contra! e
    have ha := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (Nat.succ_le_of_lt e)) (mesh_pos n).le
    push_cast at ha
    linarith
  have hU : idx t (n+1) < 2 * idx t n + 2 := by
    by_contra! e
    have ha := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr e) (mesh_pos n).le
    push_cast at ha
    linarith
  omega

def Quiet (b : ℝ → ℝ) (M : ℕ) (r : ℝ) (n : ℕ) :=
  ∀ k < count M n, dist (b (node n k)) (b (node n (k+1))) < (1-r)*r^n

theorem between (hb : Continuous b) (ht : t ∈ Icc 0 (M:ℝ)) (hr : 0 < r) (hr' : r < 1)
    (hq : ∀ j ≥ n, Quiet b M r j) : dist (b (lower t n)) (b t) ≤ r^n := by
  have ha (i : ℕ) :
      dist (b (lower t (i+n))) (b (lower t (i+1+n))) ≤ ((1-r)*r^n)*r^i := by
    rw [show i+1+n = i+n+1 by omega]
    have hl : lower t (i+n) = node (i+n+1) (2*idx t (i+n)) := by
      simp only [lower,node,Nat.cast_mul,Nat.cast_ofNat,mesh,pow_succ]; ring
    rw [hl]
    rcases child ht.1 (i+n) with h|h
    · rw [lower,h,dist_self]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr'.le) (by positivity)) (by positivity)
    · have hh := idx_lt ht (i+n+1)
      rw [h] at hh
      rw [lower,h]
      apply (hq (i+n+1) (by omega) _ (by omega)).le.trans
      rw [pow_succ,pow_add]
      rw [← mul_assoc, mul_comm (r^i)]
      exact (mul_le_of_le_one_right (by have := sub_pos.mpr hr'; positivity) hr'.le).trans
        ((mul_assoc _ _ _).symm.le)
  have hu := hb.continuousAt.tendsto.comp ((lower_limit ht.1).comp (tendsto_add_atTop_nat n))
  have hd := dist_le_of_le_geometric_of_tendsto r _ hr' ha hu 0
  simpa only [Function.comp_apply,zero_add,pow_zero,mul_one,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hr'.ne')] using hd

end Thesis.TraceFlow

end
end

-- Source: Stage6/Boxes.lean
/-! # Control every height and every time in a mesh box -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {y u t s r a g v : ℝ} {m M n : ℕ}

def target (b : ℝ → ℝ) (t x u : ℝ) := inverse b t ((b t:ℂ)+((x:ℂ)+pole u))

theorem target_zero (b : ℝ → ℝ) (t u : ℝ) : target b t 0 u = tipAt b t u := by
  simp [target,tipAt]

theorem compare_tip {x : ℝ} (hx : |x| ≤ M*u) (hb : Continuous b) (hy : 0 < y) (hu : u ∈ Icc (y/2) y)
    (hs : 0 ≤ s) (ht : s ≤ t) (hd : t-s ≤ y^2/2) (hw : dist (b s) (b t) ≤ y)
    (hm : 5 ≤ (m:ℝ) * (4-g^2)) :
    dist (tipAt b s y) (target b t x u) ^ (2*(m+1)) ≤ factorC m M * y^2 * budget b g y s ^ m := by
  let w := (x:ℂ) + pole u
  have hi : w.im = u := by simp [w,pole_im]
  let p := back (turn b t) w (t-s)
  let z := ((b t:ℂ)-(b s:ℂ)) + p
  have h₀ := sub_nonneg.mpr ht
  have hp := (half_pos hy).trans_le hu.1
  have hp' : 0 < w.im := hi.symm ▸ hp
  have he := pull hb (hs.trans ht) hp'
    (show t-s ∈ Icc 0 t from ⟨h₀,sub_le_self _ hs⟩)
  rw [sub_sub_cancel] at he
  have h₁ : y/2 ≤ z.im := by
    simp only [z,Complex.add_im,Complex.sub_im,Complex.ofReal_im,sub_zero,zero_add]
    exact (hu.1.trans hi.ge).trans (back_height (turn_cont hb t) hp' h₀)
  have h₂ : dist (pole y) z ≤ ((M:ℝ)+4)*y := by
    have h₃ : dist (pole y) (pole u) ≤ y := by
      rw [dist_eq_norm,pole,pole,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
        Complex.norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
      linarith
    have hw' : dist (pole u) w ≤ M*y := by
      rw [dist_comm,dist_eq_norm,show w - pole u = (x:ℂ) by simp [w],Complex.norm_real,Real.norm_eq_abs]
      exact hx.trans (mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg _))
    have h₄ : dist w p ≤ 2*y := by
      rw [dist_comm,dist_eq_norm]
      apply (back_step (turn_cont hb t) hp' h₀).trans
      rw [hi,div_mul_eq_mul_div,div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hu.1 hy.le]
    have h₅ : dist p z ≤ y := by
      unfold z
      rw [dist_comm,dist_eq_norm,add_sub_cancel_right,← Complex.ofReal_sub,Complex.norm_real,
        ← dist_eq_norm,dist_comm]
      exact hw
    linarith [dist_triangle (pole y) (pole u) p,dist_triangle (pole u) w p,dist_triangle (pole y) p z]
  have hh : (b s:ℂ)+z = (b t:ℂ)+p := by unfold z; abel
  have hi := inverse_bound hb hy h₁ h₂ hm hs
  rw [hh] at hi
  unfold p at hi
  rw [he] at hi
  exact hi

structure Scales (g : ℝ) (m : ℕ) (r v a : ℝ) : Prop where
  exponent : 5 ≤ (m:ℝ) * (4-g^2)
  slower : 1/2 < r^2
  height : 1/2 < r
  shrink : r < 1
  grid : 2*r^2 < v
  pos : 0 < a
  small : a < 1
  ratio : r^2 * v^m < a^(2*(m+1))

theorem scales (hg : 0 < g) (hg' : g < 2) : ∃ m r v a, Scales g m r v a := by
  have hh : 0 < 4-g^2 := by nlinarith
  obtain ⟨m,hm⟩ := exists_nat_gt (5/(4-g^2))
  have h₁ := (div_lt_iff₀ hh).mp hm
  have hn : m ≠ 0 := by rintro rfl; norm_num at h₁
  obtain ⟨v,hv,hv',hv''⟩ := exists_pow_btwn hn (by norm_num : (1:ℝ) < 4/3) (by norm_num)
  have hv₀ : 1 < v := by
    by_contra! he
    exact hv'.not_ge (pow_le_one₀ hv.le he)
  obtain ⟨r,hr,hr',hr''⟩ := exists_pow_btwn (by decide : 2 ≠ 0)
    (show (1/2:ℝ) < min (v/2) (3/4) by rw [lt_min_iff]; constructor <;> linarith) (by positivity)
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr''
  have h₅ : r^2*v^m < 1 := by nlinarith [mul_lt_mul_of_pos_left hv'' (sq_pos_of_pos hr)]
  obtain ⟨a,ha,ha',ha''⟩ := exists_pow_btwn (by omega : 2*(m+1) ≠ 0) h₅ one_pos
  have h₆ : a < 1 := by
    by_contra! he
    exact ha''.not_ge (one_le_pow₀ he)
  exact ⟨m,r,v,a,h₁.le,hr',by nlinarith,by nlinarith,by linarith,ha,h₆,ha'⟩

theorem Scales.fine (M : ℕ) (h : Scales g m r v a) :
    ∀ᶠ n : ℕ in atTop, mesh n ≤ (r^n)^2/2 ∧
      factorC m M * (r^n)^2 * (v^n)^m ≤ (a^n)^(2*(m+1)) := by
  have hr : 0 < r := by linarith [h.height]
  have hv : 0 < v := by nlinarith [h.grid]
  have ha := h.pos
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (1/2)/r^2) ((div_lt_one (by positivity)).mpr h.slower)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (r^2*v^m)/a^(2*(m+1))) ((div_lt_one (by positivity)).mpr h.ratio)
  filter_upwards [h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (h₂.const_mul (factorC m M)).eventually (gt_mem_nhds
      (by simp : factorC m M * 0 < 1))] with n hn hn'
  constructor
  · rw [div_pow,div_lt_iff₀ (by positivity),← pow_mul,mul_comm 2 n,pow_mul] at hn
    unfold mesh
    linarith
  · rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,
      mul_pow,← mul_assoc,← pow_mul r,← pow_mul v,← pow_mul a,
      mul_comm 2 n,mul_comm m n,mul_comm (2*(m+1)) n,pow_mul,pow_mul v,pow_mul a] at hn'
    exact hn'.le

def Band (b : ℝ → ℝ) (M : ℕ) (r a : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (M:ℝ), ∀ y ∈ Icc (r^(n+1)) (r^n),
    ∀ x : ℝ, |x| ≤ M*y → dist (tipAt b t (r^n)) (target b t x y) ≤ 2*a^n

theorem band (hb : Continuous b) (h : Scales g m r v a)
    (hn : ∀ᶠ n in atTop, Quiet b M r n)
    (he : ∀ᶠ n in atTop, ∀ k < count M n, budget b g (r^n) (node n k) < v^n) :
    Band b M r a := by
  have hr : 0 < r := by linarith [h.height]
  have ha := h.pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  filter_upwards [eventually_ge_atTop N,h.fine M,he] with n hn hf hd
  intro t ht y hy x hx
  have hs : 0 ≤ lower t n := node_pos n (idx t n)
  have h₁ := lower_le ht.1 n
  have hw := between hb ht hr h.shrink (fun j hj => hN j (hn.trans hj))
  have hu (u) (hu : u ∈ Icc (r^(n+1)) (r^n)) (x : ℝ) (hx : |x| ≤ M*u) :
      dist (tipAt b (lower t n) (r^n)) (target b t x u) ≤ a^n := by
    have hv : u ∈ Icc (r^n/2) (r^n) := by
      refine ⟨le_trans ?_ hu.1,hu.2⟩
      rw [pow_succ]
      nlinarith [mul_lt_mul_of_pos_left h.height (pow_pos hr n)]
    apply (pow_le_pow_iff_left₀ dist_nonneg (by positivity)
      (by omega : 2*(m+1) ≠ 0)).mp
    apply (compare_tip hx hb (pow_pos hr n) hv hs h₁
      (by linarith [upper_gt t n,hf.1]) hw h.exponent).trans
    refine le_trans ?_ hf.2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (energy_pos (turn_cont hb _) (by positivity) g hs).le (hd _ (idx_lt ht n)).le m)
      (mul_nonneg (factorC_pos m M).le (sq_nonneg _))
  have hh := hu _ ⟨hy.1.trans hy.2,le_rfl⟩ 0 (by rw [abs_zero]; positivity)
  rw [target_zero] at hh
  exact (dist_triangle_left _ _ (tipAt b (lower t n) (r^n))).trans
    ((add_le_add hh (hu _ hy x hx)).trans (by linarith))

theorem bands_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : Driver P B) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, ∃ r a, 0 < r ∧ r < 1 ∧ 0 < a ∧ a < 1 ∧
      ∀ M, Band (drive B g w) M r a := by
  have := (h.law.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨m,r,v,a,hs⟩ := scales hg hg'
  have hr : 0 < r := by linarith [hs.height]
  have hv : 0 < v := by nlinarith [hs.grid]
  have ha : ∀ᵐ w ∂P, ∀ M, Band (drive B g w) M r a := by
    apply ae_all_iff.mpr
    intro M
    filter_upwards [noise_grid h (sub_pos.mpr hs.shrink) hr hs.slower g M,
      budget_grid h hr hv hs.grid g M] with w hw hu
    exact band (h.scaled g w) hs hw hu
  exact ha.mono fun w hw => ⟨r,a,hr,hs.shrink,hs.pos,hs.small,hw⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Tip.lean
/-! # Uniform extension of the inverse maps to the driving point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {M : ℕ} {r a y t : ℝ}

theorem time_lip (b : ℝ → ℝ) (hb : Continuous b) (z : ℂ) :
    LipschitzWith (L (ix z.im)) (back b z) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun t =>
    (backwards_deriv (ix z.im) hb z t).differentiableAt)
  intro s
  rw [(backwards_deriv _ hb z s).deriv,nnNorm_neg]
  exact field_bound _ _ _ _

theorem tip_cont (hb : Continuous b) (hy : 0 < y) :
    ContinuousOn (fun t => tipAt b t y) (Ici 0) := by
  let c : ℝ → C(ℝ,ℝ) := fun t => ⟨turn b t,turn_cont hb t⟩
  have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry _
    ((hb.comp (continuous_fst.sub continuous_snd)).sub (hb.comp continuous_fst))
  have he : ContinuousOn (fun t => back (turn b t) (pole y) t) (Ici 0) := by
    intro t ht
    let n := ix (pole y).im
    have h₁ : Continuous (fun s => back (turn b s) (pole y) t) :=
      (back_continuous n (pole y) ht).comp hc
    have h₂ : Continuous (fun s => (L n:ℝ) * dist s t +
        dist (back (turn b s) (pole y) t) (back (turn b t) (pole y) t)) :=
      (continuous_const.mul (continuous_id.dist continuous_const)).add (h₁.dist continuous_const)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h₂.continuousAt.eventually (gt_mem_nhds
      (by simpa using hε : (L n:ℝ) * dist t t +
       dist (back (turn b t) (pole y) t) (back (turn b t) (pole y) t) < ε)))] with s hs
    exact (dist_triangle _ (back (turn b s) (pole y) t) _).trans_lt
      ((add_le_add_left ((time_lip _ (turn_cont hb s) (pole y)).dist_le_mul s t) _).trans_lt hs)
  exact (hb.ofReal.continuousOn.add he).congr (fun _ ht => tip_eq hb ht hy)

def trace (b : ℝ → ℝ) (t : ℝ) := limUnder (𝓝[>] (0:ℝ)) (tipAt b t)

def Extends (b : ℝ → ℝ) : Prop :=
  ∀ M : ℕ, TendstoUniformlyOn (fun y t => tipAt b t y) (trace b)
    (𝓝[>] (0:ℝ)) (Icc 0 (M:ℝ))

def Cones (b : ℝ → ℝ) : Prop :=
  ∀ M : ℕ, ∀ ε > 0, ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 (M:ℝ), ∀ x : ℝ, |x| ≤ M*y →
    dist (trace b t) (target b t x y) < ε

theorem Band.vertical (hr : 0 < r) (h : Band b M r a) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (M:ℝ), ∀ y ∈ Icc (r^(n+1)) (r^n),
      dist (tipAt b t (r^n)) (tipAt b t y) ≤ 2*a^n := by
  filter_upwards [h] with n hn
  intro t ht y hy
  have hy' := (pow_pos hr (n+1)).trans_le hy.1
  simpa only [target_zero] using hn t ht y hy 0 (by rw [abs_zero]; positivity)

theorem uniform_limit (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (ha' : a < 1)
    (h : Band b M r a) :
    TendstoUniformlyOn (fun y t => tipAt b t y) (trace b) (𝓝[>] (0:ℝ)) (Icc 0 (M:ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.vertical hr)
  let f := fun (t : ℝ) (n : ℕ) => tipAt b t (r^n)
  let l := fun t => limUnder atTop (f t)
  have hstep (t) (ht : t ∈ Icc 0 (M:ℝ)) (n) (hn : N ≤ n) (i : ℕ) :
      dist (f t (i+n)) (f t (i+1+n)) ≤ 2*a^n*a^i := by
    rw [show i+1+n=i+n+1 by omega]
    apply (hN (i+n) (by omega) t ht _ ⟨le_rfl,pow_le_pow_of_le_one hr.le hr'.le
      (Nat.le_succ _)⟩).trans
    rw [pow_add]
    exact le_of_eq (by ring)
  have hc (t) (ht : t ∈ Icc 0 (M:ℝ)) : Tendsto (f t) atTop (𝓝 (l t)) := by
    have hh : CauchySeq (f t) := (cauchySeq_shift N).mp
      (cauchySeq_of_le_geometric a _ ha' (hstep t ht N le_rfl))
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hh
    unfold l
    rwa [hx.limUnder_eq]
  have he : TendstoUniformlyOn (fun y t => tipAt b t y) l (𝓝[>] (0:ℝ)) (Icc 0 (M:ℝ)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ha₀ := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'
    have hh : Tendsto (fun n : ℕ => 2*a^n/(1-a)+2*a^n) atTop (𝓝 0) := by
      simpa using ((ha₀.const_mul 2).div_const (1-a)).add (ha₀.const_mul 2)
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds hε))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (pow_pos hr (max N K)))] with y hy hy'
    obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (show 0 < y from hy)
      ((le_of_lt hy').trans (pow_le_one₀ hr.le hr'.le)) hr hr'
    have hn : max N K ≤ n := by
      by_contra! hu
      exact (show y < r^(max N K) from hy').not_ge ((pow_le_pow_of_le_one hr.le hr'.le hu).trans h₁.le)
    intro t ht
    have hd := dist_le_of_le_geometric_of_tendsto a _ ha' (hstep t ht n (le_max_left _ _ |>.trans hn))
      ((tendsto_add_atTop_iff_nat n).mpr (hc t ht)) 0
    rw [zero_add,pow_zero,mul_one,dist_comm] at hd
    exact (dist_triangle _ (f t n) _).trans_lt ((add_le_add hd
      (hN n ((le_max_left _ _).trans hn) t ht y ⟨h₁.le,h₂⟩)).trans_lt
      (hK n ((le_max_right _ _).trans hn)))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with y hy
  intro t ht
  have hlim : Tendsto (tipAt b t) (𝓝[>] (0:ℝ)) (𝓝 (l t)) := he.tendsto_at ht
  rw [trace,hlim.limUnder_eq]
  exact hy t ht

theorem cone_limit (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (ha' : a < 1)
    (h : ∀ M, Band b M r a) : Cones b := by
  intro M ε hε
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').const_mul 4
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h M).and
    (hh.eventually (gt_mem_nhds (show (4:ℝ)*0 < ε/2 by linarith))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pow_pos hr N)),
    Metric.tendstoUniformlyOn_iff.mp (uniform_limit hr hr' ha ha' (h M)) _ (half_pos hε)] with y hy hy' ht'
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (show 0 < y from hy)
    ((le_of_lt hy').trans (pow_le_one₀ hr.le hr'.le)) hr hr'
  have hn : N ≤ n := by
    by_contra! hu
    exact (show y < r^N from hy').not_ge ((pow_le_pow_of_le_one hr.le hr'.le hu).trans h₁.le)
  intro t ht x hx
  have hu := (hN n hn).1 t ht y ⟨h₁.le,h₂⟩
  have hv := hu 0 (by rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hy))
  rw [target_zero] at hv
  apply (dist_triangle _ (tipAt b t y) _).trans_lt
  have hd := dist_triangle_left (tipAt b t y) (target b t x y) (tipAt b t (r^n))
  have hh' : 4*a^n < ε/2 := (hN n hn).2
  linarith [hu x hx,ht' t ht]

end Thesis.TraceFlow

end
end

-- Source: Stage6/Trace.lean
/-! # The Brownian inverse-tip limit and its first geometric properties -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g t u y : ℝ} {b : ℝ → ℝ}

theorem extension_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Extends (drive B g w) := by
  obtain ⟨C,hc,he⟩ := continuous_version hB
  filter_upwards [he,bands_ae hc hg hg'] with w hw hh
  rw [same_driver hw g]
  obtain ⟨r,a,hr,hr',ha,ha',hu⟩ := hh
  exact fun M => uniform_limit hr hr' ha ha' (hu M)

theorem Extends.limit (h : Extends b) (ht : 0 ≤ t) :
    Tendsto (tipAt b t) (𝓝[>] (0:ℝ)) (𝓝 (trace b t)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt t
  exact (h M).tendsto_at ⟨ht,hM.le⟩

theorem Extends.cont (h : Extends b) (hb : Continuous b) :
    ContinuousOn (trace b) (Ici 0) := by
  intro t ht
  obtain ⟨M,hM⟩ := exists_nat_gt t
  have hc : ContinuousOn (trace b) (Icc 0 (M:ℝ)) :=
    (h M).continuousOn (Eventually.frequently
      (Eventually.mono self_mem_nhdsWithin fun y hy => (tip_cont hb hy).mono Icc_subset_Ici_self))
  exact (hc t ⟨ht,hM.le⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hM)))

theorem trace_zero (hb : Continuous b) : trace b 0 = b 0 := by
  have he : Tendsto (fun y => (b 0:ℂ) + pole y) (𝓝[>] (0:ℝ)) (𝓝 (b 0:ℂ)) := by
    have hc : Continuous (fun y => (b 0:ℂ) + pole y) := by unfold pole; fun_prop
    simpa [pole] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply Tendsto.limUnder_eq
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [tip_eq hb le_rfl hy,back_zero]

theorem tip_mem (hb : Continuous b) (ht : 0 ≤ t) (hy : 0 < y) :
    tipAt b t y ∈ surviving b t ∧ G b t (tipAt b t y) = (b t:ℂ) + pole y := by
  have ha : (b t:ℂ) + pole y ∈ Geometry.upper := by simpa [Geometry.upper,pole_im] using hy
  exact ⟨(conformal hb ht).back ha,(conformal hb ht).right ha⟩

theorem Extends.closed_upper (h : Extends b) (hb : Continuous b) (ht : 0 ≤ t) :
    0 ≤ (trace b t).im :=
  ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (h.limit ht))
    (Eventually.mono self_mem_nhdsWithin fun _ hy =>
      le_of_lt ((tip_mem hb ht hy).1.1 : (0:ℝ) < _))

theorem Extends.exits (h : Extends b) (hb : Continuous b) (ht : 0 ≤ t) :
    trace b t ∉ Domain b t := by
  intro hz
  have hc := (holomorphic hb ht).continuousOn.continuousAt ((open_domain hb t).mem_nhds hz)
  have hp : Continuous (fun y => (b t:ℂ) + pole y) := by unfold pole; fun_prop
  have hl : Tendsto (G b t ∘ tipAt b t) (𝓝[>] (0:ℝ)) (𝓝 (b t:ℂ)) := by
    have he : Tendsto (fun y => (b t:ℂ) + pole y) (𝓝[>] (0:ℝ)) (𝓝 (b t:ℂ)) := by
      simpa [pole] using hp.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    exact he.congr' (Eventually.mono self_mem_nhdsWithin fun y hy => (tip_mem hb ht hy).2.symm)
  exact (solved hz hb).avoids t ⟨ht,le_rfl⟩
    (sub_eq_zero.mpr (tendsto_nhds_unique (hc.tendsto.comp (h.limit ht)) hl))

theorem Extends.avoids (h : Extends b) (hb : Continuous b) {z : ℂ}
    (hz : Survives b z) (ht : 0 ≤ t) : trace b t ≠ z :=
  fun he => h.exits hb ht (he.symm ▸ hz.mem t)

/-- A single continuous trace for the given Brownian driver. -/
theorem brownian_trace (hB : IsBrownianReal B P) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∀ᵐ w ∂P, let b := drive B (√κ) w
      Extends b ∧ ContinuousOn (trace b) (Ici 0) ∧ trace b 0 = 0 ∧
      ∀ t ≥ 0, 0 ≤ (trace b t).im ∧ trace b t ∉ Domain b t := by
  filter_upwards [hB.cont,hB.eval_zero_ae_eq_zero,extension_ae hB (sqrt_pos_of_pos hk)
    (by nlinarith [sq_sqrt hk.le])] with w hc hw he
  have hb : Continuous (drive B (√κ) w) :=
    continuous_const.mul (hc.comp continuous_real_toNNReal)
  exact ⟨he,he.cont hb,by simp [trace_zero hb,drive,Thesis.Sampling.raw,hw],
    fun t ht => ⟨he.closed_upper hb ht,he.exits hb ht⟩⟩

theorem cones_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Cones (drive B g w) := by
  obtain ⟨C,hc,he⟩ := continuous_version hB
  filter_upwards [he,bands_ae hc hg hg'] with w hw hh
  rw [same_driver hw g]
  obtain ⟨r,a,hr,hr',ha,ha',hu⟩ := hh
  exact cone_limit hr hr' ha ha' hu

end Thesis.TraceFlow

end
end

-- Source: Stage6/OneSide.lean
/-! # A half-plane trajectory which stays to one side of the driver -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g : ℝ}

def sensor (n : ℕ) (g : ℝ) (p : Point) :=
  layer (n+1) + min (1/2) (max 0 (Chordal.X g p))

theorem sensor_hit (n : ℕ) (g : ℝ) (p : Point) :
    strip (sensor n g p) ≤ layer (n+1) ↔ Chordal.X g p ≤ 0 := by
  have hl : layer (n+1) ≤ 1/2 := by
    unfold layer
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : sensor n g p ≤ 1 := (add_le_add hl (min_le_left _ _)).trans (by norm_num)
  rw [strip,min_eq_left (by linarith [Real.two_le_pi] : sensor n g p ≤ π - sensor n g p)]
  simp [sensor,min_le_iff]

theorem positive_orbit (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (T : ℝ) :
    ∀ᵐ w ∂P, ∃ r z, Orbit g r z ∧ (∀ t, W (z t) = raw B t w) ∧
      ∀ t ∈ Icc 0 T, 0 < Chordal.X g (z t) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hl : T < ((n+1 : ℕ):ℝ) := by push_cast; linarith
  let A := {w | ¬ ∃ r z, Orbit g r z ∧ (∀ t, W (z t) = raw B t w) ∧
      ∀ t ∈ Icc 0 T, 0 < Chordal.X g (z t)}
  have hm := scale_strict hg hg'
  have hz : scale g 0 = 0 := by simp [scale]
  have h₀ : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl,pi_pos.le⟩
  have hp : π/2 ∈ Icc (0:ℝ) π := ⟨pi_div_two_pos.le,(half_lt_self pi_pos).le⟩
  have hq : 0 < scale g (π/2) := hz ▸ hm h₀ hp pi_div_two_pos
  have hb (r) (hr : 0 < r) : scale g (π/2) * P.real A ≤ scale g (arctan r) := by
    obtain ⟨C,hv⟩ := exists_version hB hg hg' hr
    let e := (flow C g).chain r
    have h : System P g r e := hv.system
    let f := fun t w => sensor n g (e.point t w)
    let V := gate f (n+1)
    have hc : Continuous (sensor n g) := by unfold sensor Chordal.X Chordal.H W; fun_prop
    have hd (w) : Continuous (fun t => f t w) := hc.comp (h.cont w)
    have hs : IsStoppingTime (past e.driver h.measurable) (time V) :=
      stopping_gate (fun t => (hc.measurable.comp (h.adapted t).measurable).stronglyMeasurable) hd _
    have hh (w) : 0 ≤ V w := (first_bounds (hd w) _).1
    rw [← h.optional hg hg' hr hs hh]
    have hnn : 0 ≤ᵐ[P] fun w => score g e (V w) w :=
      Eventually.of_forall fun w => hz.ge.trans (hm.monotoneOn h₀
        (Ioo_subset_Icc_self (inside _ _)) (inside _ _).1.le)
    refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae ?_)) hq.le)
      (mul_meas_ge_le_integral_of_nonneg hnn (h.score_int hg hg' hs) _)
    filter_upwards [hv.same,h.equation] with w hw he
    intro ha
    have hn' : ¬ ∀ t ∈ Icc 0 T, 0 < Chordal.X g (e.point t w) :=
      fun ht => ha ⟨r,_,he,fun t => (hw t.toNNReal).symm,ht⟩
    push Not at hn'
    obtain ⟨s,hss,hx⟩ := hn'
    have ht : V w ≤ T := (first_iff (hd w) hl).mpr ⟨s,hss,(sensor_hit _ _ _).mpr hx⟩
    have hv' : Chordal.X g (e.point (V w) w) ≤ 0 := by
      rcases first_mem (hd w) (n+1) with he'|he'
      · exact ((ht.trans_lt hl).ne he').elim
      exact (sensor_hit _ _ _).mp he'.2
    apply hm.monotoneOn hp (Ioo_subset_Icc_self (inside _ _))
    unfold theta Loewner.angle
    apply le_sub_iff_add_le.mpr
    apply add_le_of_nonpos_right
    exact le_of_not_gt fun hpos => (arctan_pos.mp hpos).not_ge
      (div_nonpos_of_nonpos_of_nonneg hv' (he.height _ (hh w)).le)
  have he : Tendsto (fun r => scale g (arctan r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [hz,Function.comp_def] using ((scale_test hg hg').cont.comp continuous_arctan).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hh := ge_of_tendsto he (Eventually.mono self_mem_nhdsWithin hb)
  apply ae_iff.mpr
  exact (measureReal_eq_zero_iff (μ := P) (s := A)).mp (le_antisymm (nonpos_of_mul_nonpos_right hh hq) measureReal_nonneg)

end Thesis.TraceFlow

end
end

-- Source: Stage6/Fence.lean
/-! # Scaled real barriers on both sides of every rational restart -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {g d c : ℝ}

def Shield (b : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ T : ℝ, ∀ ε > 0, ∃ f : ℝ → ℝ, Continuous f ∧ f 0 < ε ∧
    (∀ s ∈ Icc 0 T, b s < f s) ∧
    ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧ v * (f s - b s) ≤ c

theorem shield_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hd : g < d) (hd' : d < 2) :
    ∀ᵐ w ∂P, Shield (drive B g w) (2*(g/d)^2) := by
  have hp := hg.trans hd
  let u (n : ℕ) : ℝ≥0 := ⟨(layer n)^2, sq_nonneg _⟩
  have hu (n) : 0 < u n := NNReal.coe_pos.mp (sq_pos_of_pos (layer_pos n))
  have h := ae_all_iff.mpr fun n => ae_all_iff.mpr fun M : ℕ =>
    positive_orbit (hB.smul (hu n).ne') hp hd' (M/(u n:ℝ))
  filter_upwards [h] with w hw
  intro T ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt T
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists
  obtain ⟨r,z,hz,hw',hx⟩ := hw n M
  let a := (u n:ℝ)
  let k := g/d * layer n
  have ha : 0 < a := NNReal.coe_pos.mpr (hu _)
  have hl := layer_pos n
  have hk : 0 < k := mul_pos (div_pos hg hp) hl
  let f := fun s => k * Chordal.H (z (s/a))
  have hgap (s) (hs : 0 ≤ s) :
      f s - drive B g w s = k * Chordal.X d (z (s/a)) := by
    have htime : u n * (s / a).toNNReal = s.toNNReal := by
      rw [Real.toNNReal_div hs,show a.toNNReal = u n by simp [a],mul_div_cancel₀ _ (hu n).ne']
    unfold f Chordal.X drive
    rw [hw']
    simp only [raw,htime,show √(u n:ℝ) = layer n from sqrt_sq hl.le,k]
    field_simp
  have hx' (s) (hs : s ∈ Icc 0 T) : 0 < Chordal.X d (z (s/a)) :=
    hx _ ⟨div_nonneg hs.1 ha.le,div_le_div_of_nonneg_right (hs.2.trans hM.le) ha.le⟩
  refine ⟨f,continuous_const.mul (hz.cont.fst.fst.comp (continuous_id.div_const a)),?_,?_,?_⟩
  · simp only [f,zero_div,hz.start,Chordal.H,mul_one]
    exact (mul_lt_of_lt_one_left hl ((div_lt_one hp).mpr hd)).trans hn
  · intro s hs
    exact sub_pos.mp ((hgap s hs.1).symm ▸ mul_pos hk (hx' _ hs))
  · intro s hs
    have h₁ := hx' s (Ioo_subset_Icc_self hs)
    have h₂ := ((hz.real _ (div_pos hs.1 ha)).comp s ((hasDerivAt_id' s).div_const a)).const_mul k
    refine ⟨_,h₂,?_⟩
    rw [hgap _ hs.1.le,vx,show k = g/d * layer n from rfl,show a = layer n ^ 2 from rfl]
    have h₃ : 0 < (Chordal.X d (z (s / layer n ^ 2))) ^ 2 + (Chordal.Y (z (s / layer n ^ 2))) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos h₁) (sq_nonneg _)
    field_simp
    nlinarith [sq_nonneg (Chordal.Y (z (s / layer n ^ 2)))]

def Fence (b : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ q : ℚ, 0 ≤ (q:ℝ) → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    Shield (fun s => σ * (b (q+s) - b q)) c

theorem fences (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, ∃ c, 0 < c ∧ c < 2 ∧ Fence (drive B g w) c := by
  obtain ⟨d,hd,hd'⟩ := exists_between hg'
  have h := ae_all_iff.mpr fun q : ℚ =>
    (shield_ae (hB.shift (q:ℝ).toNNReal) hg hd hd').and
    (shield_ae (hB.shift (q:ℝ).toNNReal).neg hg hd hd')
  filter_upwards [h] with w hw
  have hp := div_pos hg (hg.trans hd)
  refine ⟨2*(g/d)^2,by positivity,by nlinarith [(div_lt_one (hg.trans hd)).mpr hd],?_⟩
  intro q hq σ hσ T ε hε
  let B₁ := fun t v => B ((q:ℝ).toNNReal+t) v - B (q:ℝ).toNNReal v
  let A := if σ = 1 then B₁ else -B₁
  have ha : Shield (drive A g w) (2*(g/d)^2) := by
    unfold A
    split
    · exact (hw q).1
    · exact (hw q).2
  have he (s) (hs : 0 ≤ s) : σ * (drive B g w (q+s) - drive B g w q) = drive A g w s := by
    rcases hσ with rfl|rfl <;> norm_num [drive,raw,A,B₁,Real.toNNReal_add hq hs] <;> ring
  obtain ⟨f,hf,h₀,h₁,h₂⟩ := ha T ε hε
  refine ⟨f,hf,h₀,fun s hs => (he s hs.1).trans_lt (h₁ s hs),fun s hs => ?_⟩
  simp only [he _ hs.1.le]
  exact h₂ s hs

end Thesis.TraceFlow

end
end

-- Source: Stage6/Collision.lean
/-! # Small gaps prior to a collision and comparison with a real barrier -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {z : ℂ} {s t T c ε : ℝ}

theorem earlier (hz : z ∈ Domain b T) (ht : t ≤ T) : z ∈ Domain b t := by
  obtain ⟨n,h⟩ := hz
  exact ⟨n,fun _ hs => h _ (Icc_subset_Icc_right ht hs)⟩

theorem gap_lower (hz : z ∈ Domain b T) (hb : Continuous b) :
    ∃ δ > 0, ∀ t ∈ Icc 0 T, δ < ‖G b t z - b t‖ := by
  obtain ⟨n,h⟩ := hz
  refine ⟨_,layer_pos n,fun t ht => ?_⟩
  rw [h.eq_sol hb ht]
  exact h.safe_sol ht

theorem small_gap (hb : Continuous b) (h₀ : z ≠ (b 0:ℂ)) (h : z ∉ Domain b T)
    (hε : 0 < ε) :
    ∃ s ∈ Ioc 0 T, z ∈ Domain b s ∧ ‖G b s z - b s‖ < ε := by
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min (norm_sub_pos_iff.mpr h₀) hε))).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hn
  let f := fun s => ‖sol n b z s - b s‖
  have hf : Continuous f := ((sol_cont n hb z).sub hb.ofReal).norm
  have hstart : layer n < f 0 := by simpa [f,sol_zero,layer] using h₁
  let A := Icc 0 T ∩ {s | f s ≤ layer n}
  have hA : A.Nonempty := by
    have hh : ¬ Safe n b z T := fun he => h ⟨n,he⟩
    unfold Safe at hh
    push Not at hh
    obtain ⟨s,hs,he⟩ := hh
    rw [atTime,max_eq_left hs.1] at he
    exact ⟨s,hs,he⟩
  obtain ⟨s,⟨hs,he⟩,hmin⟩ := (isCompact_Icc.inter_right
    (isClosed_le hf continuous_const)).exists_isLeast hA
  have he' : f s ≤ layer n := he
  have hs' : 0 < s := hs.1.lt_of_ne fun h0 => hstart.not_ge (h0.symm ▸ he')
  have hd (t) (ht : t ∈ Ico 0 s) : layer n < f t :=
    lt_of_not_ge fun hl => ht.2.not_ge (hmin ⟨⟨ht.1,ht.2.le.trans hs.2⟩,hl⟩)
  have hv : layer n ≤ f s := by
    by_contra! hh
    obtain ⟨u,hu,hu'⟩ := exists_between hh
    obtain ⟨t,ht,het⟩ := intermediate_value_Icc' hs'.le hf.continuousOn
      (show u ∈ Icc (f s) (f 0) from ⟨hu.le,hu'.le.trans hstart.le⟩)
    have ht' := ht.2.lt_of_ne fun h' => hu.ne (h' ▸ het)
    exact hu'.not_ge (het ▸ (hd t ⟨ht.1,ht'⟩).le)
  have hh : Solution b z s (sol n b z) := by
    refine ⟨sol_zero _ _ _,(sol_cont _ hb _).continuousOn,?_,?_⟩
    · intro t ht
      apply norm_pos_iff.mp
      rcases ht.2.eq_or_lt with rfl|ht'
      · exact (layer_pos n).trans_le hv
      exact (layer_pos n).trans (hd t ⟨ht.1,ht'⟩)
    · intro t ht
      rw [← field_eq (show layer n ≤ ‖sol n b z t - b t‖ from (hd t ht).le)]
      exact (sol_deriv n hb z t).hasDerivWithinAt
  have hz := hh.unique_on hb hs'.le
  refine ⟨s,⟨hs',hs.2⟩,hz.1,?_⟩
  rw [← show sol n b z s = G b s z from hz.2 ⟨hs'.le,le_rfl⟩]
  exact he'.trans_lt h₂

theorem decreasing_height (hb : Continuous b) (hz : z ∈ Domain b T) (hi : 0 ≤ z.im)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T) : (G b t z).im ≤ (G b s z).im := by
  obtain ⟨n,h⟩ := hz
  obtain ⟨f,hf,-,he⟩ := height_formula n hb z
  rw [h.eq_sol hb hs,h.eq_sol hb ⟨hs.1.trans ht.1,ht.2⟩,he,he]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hf ht.1)) hi

theorem barrier_compare {f u : ℝ → ℝ} (hc : 0 < c)
    (hf : Continuous f) (hu : ContinuousOn u (Icc 0 T)) (h₀ : f 0 < u 0)
    (hp : ∀ t ∈ Icc 0 T, b t < u t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt f v t ∧ v * (f t - b t) ≤ c)
    (he : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt u v t ∧ c ≤ v * (u t - b t))
    (ht : 0 ≤ T) : f T ≤ u T := by
  by_contra! hh
  let F := u - f
  have hn : F T < 0 := sub_neg.mpr hh
  have neg (x) (hx : x ∈ Ioo 0 T) (hx' : F x < 0) :
      ∃ v > 0, HasDerivAt F v x := by
    obtain ⟨v,hv,hv'⟩ := hd x hx
    obtain ⟨w,hw,hw'⟩ := he x hx
    have hu' := sub_pos.mpr (hp x (Ioo_subset_Icc_self hx))
    have hw₀ := pos_of_mul_pos_left (hc.trans_le hw') hu'.le
    refine ⟨w-v,sub_pos.mpr ?_,hw.sub hv⟩
    have hh' : u x < f x := sub_neg.mp hx'
    exact lt_of_mul_lt_mul_right (hv'.trans_lt (hw'.trans_lt
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hh' _) hw₀))) (by linarith)
  have aux (x) (hx : x ∈ Ioo 0 T) (hx' : F x < 0) :
      ∃ y ∈ Icc 0 x, F y < F x := by
    obtain ⟨v,hv,hv'⟩ := neg x hx hx'
    have hl := (hasDerivAt_iff_tendsto_slope.mp hv').mono_left (nhdsLT_le_nhdsNE _)
    obtain ⟨y,hy,hy',hy''⟩ := ((hl.eventually (lt_mem_nhds hv)).and
      (Eventually.and (show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1) :
        ∀ᶠ y in 𝓝[<] x, 0 < y))).exists
    have hy₀ : y < x := hy'
    rw [slope_def_field] at hy
    exact ⟨y,⟨hy''.le,hy₀.le⟩,sub_neg.mp
      (by simpa using (lt_div_iff_of_neg (sub_neg.mpr hy₀)).mp hy)⟩
  have ht' : 0 < T := ht.lt_of_ne fun e => h₀.not_ge (e.symm ▸ hh.le)
  have hc' : ContinuousWithinAt F (Icc 0 T) T :=
    (hu.sub hf.continuousOn) T (right_mem_Icc.mpr ht)
  have hmem : ∀ᶠ x in 𝓝[<] T, x ∈ Ioo (0:ℝ) T :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht')) self_mem_nhdsWithin
  have hc'' := hc'.mono_of_mem_nhdsWithin (hmem.mono fun _ h => Ioo_subset_Icc_self h)
  obtain ⟨w,hw,hw'⟩ := (hmem.and (hc''.tendsto.eventually (gt_mem_nhds hn))).exists
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hw.1.le)
    ((hu.sub hf.continuousOn).mono (Icc_subset_Icc_right hw.2.le))
  have ha' : F a < 0 := lt_of_le_of_lt (hmin (right_mem_Icc.mpr hw.1.le)) hw'
  have h₁ : 0 < a := ha.1.lt_of_ne fun e =>
    (show 0 < F 0 from sub_pos.mpr h₀).not_ge (e.symm ▸ ha'.le)
  obtain ⟨y,hy,hy'⟩ := aux a ⟨h₁,ha.2.trans_lt hw.2⟩ ha'
  exact hy'.not_ge (hmin (Icc_subset_Icc_right ha.2 hy))

end Thesis.TraceFlow

end
end

-- Source: Stage6/Approach.lean
/-! # Approach to a swallowed point inside a fixed cone -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {z : ℂ} {s t T c ε σ : ℝ} {M : ℕ}

def offset (b : ℝ → ℝ) (z : ℂ) (t : ℝ) := (G b t z).re - b t

theorem offset_le (b : ℝ → ℝ) (z : ℂ) (t σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    σ * offset b z t ≤ ‖G b t z - b t‖ := by
  have h : |offset b z t| ≤ ‖G b t z - b t‖ := by
    simpa [offset] using Complex.abs_re_le_norm (G b t z - b t)
  rcases hσ with rfl|rfl
  · rw [one_mul]; exact (le_abs_self _).trans h
  rw [neg_one_mul]; exact (neg_le_abs _).trans h

theorem offset_sign (hb : Continuous b) (hz : z ∈ Domain b T) (hs : 0 ≤ s)
    (h₀ : 0 < σ * offset b z s)
    (hn : ∀ t ∈ Icc s T, 0 < |offset b z t|) :
    ∀ t ∈ Icc s T, 0 < σ * offset b z t := by
  have hc : ContinuousOn (fun t => σ * offset b z t) (Icc s T) :=
    continuousOn_const.mul (((solved hz hb).cont.re.sub hb.continuousOn).mono
      (Icc_subset_Icc_left hs))
  intro t ht
  by_contra! he
  obtain ⟨a,ha,ha'⟩ := isPreconnected_Icc.intermediate_value
    (show t ∈ Icc s T from ht) (left_mem_Icc.mpr (ht.1.trans ht.2)) hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨he,h₀.le⟩)
  exact (abs_pos.mp (hn _ ha)) ((mul_eq_zero.mp ha').resolve_left (left_ne_zero_of_mul h₀.ne'))

theorem along_deriv (hb : Continuous b) (hz : z ∈ Domain b T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun v => (G b v z).re)
      (2*offset b z t / (offset b z t ^ 2 + (G b t z).im ^ 2)) t := by
  obtain ⟨n,hn⟩ := hz
  convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hn.time hb ht) using 1
  simp [Complex.div_re,Complex.normSq_apply,offset,pow_two]

theorem drift_floor {x y : ℝ} (hc : c < 2) (hm : c ≤ (2-c)*(M:ℝ)^2)
    (hx : (M:ℝ)*y < |x|) (hy : 0 ≤ y) (hσ : σ = 1 ∨ σ = -1) :
    c ≤ σ * (2*x/(x^2+y^2)) * (σ*x) := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hy) hx.le 2
  rw [sq_abs,mul_pow] at hh
  have hh' : c*y^2 ≤ (2-c)*x^2 := (mul_le_mul_of_nonneg_right hm (sq_nonneg y)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (sub_pos.mpr hc).le)
  have hp := (mul_nonneg (Nat.cast_nonneg _) hy).trans_lt hx
  have ha : 0 < x^2+y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp hp)) (sq_nonneg _)
  have hσ' : σ^2 = 1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ ha]
  nlinarith [congrArg (fun u : ℝ => u * (2*x^2)) hσ']

theorem gap_after {q : ℚ} (hb : Continuous b) (hc : 0 < c) (hc' : c < 2)
    (hf : Fence b c) (hi : 0 ≤ z.im) (hm : c ≤ (2-c)*(M:ℝ)^2)
    (hq : 0 ≤ (q:ℝ)) (hq' : (q:ℝ) ≤ T) (hz : z ∈ Domain b q)
    (h : ∀ t ∈ Icc (q:ℝ) T, z ∈ Domain b t →
      (M:ℝ) * (G b t z).im < |offset b z t|) :
    ∃ δ > 0, ∀ t ∈ Icc (q:ℝ) T, z ∈ Domain b t → δ ≤ ‖G b t z - b t‖ := by
  have hy (s) (hs : (q:ℝ) ≤ s) (hs' : z ∈ Domain b s) : 0 ≤ (G b s z).im := by
    obtain ⟨n,hh⟩ := hs'
    obtain ⟨f,-,-,he⟩ := height_formula n hb z
    rw [hh.eq_sol hb ⟨hq.trans hs,le_rfl⟩,he]
    exact mul_nonneg hi (exp_pos _).le
  have hn (s) (hs : s ∈ Icc (q:ℝ) T) (hs' : z ∈ Domain b s) :=
    (mul_nonneg (Nat.cast_nonneg _) (hy s hs.1 hs')).trans_lt (h s hs hs')
  obtain ⟨σ,hσ,hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * offset b z q := by
    rcases (abs_pos.mp (hn q (left_mem_Icc.mpr hq') hz)).lt_or_gt with h₁|h₁
    · exact ⟨-1,.inr rfl,by simpa using h₁⟩
    exact ⟨1,.inl rfl,by simpa using h₁⟩
  let a := fun s : ℝ => σ * (b (q+s) - b q)
  have ha : Continuous a := continuous_const.mul ((hb.comp
    (continuous_const.add continuous_id)).sub continuous_const)
  obtain ⟨f,hcont,hstart,hlt,hd⟩ := hf q hq σ hσ (T-q) _ hpos
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (sub_nonneg.mpr hq')) (hcont.sub ha).continuousOn
  refine ⟨f r - a r,sub_pos.mpr (hlt _ hr),?_⟩
  intro t ht ht'
  let u := fun s : ℝ => σ * ((G b (q+s) z).re - b q)
  have hid (s : ℝ) : u s - a s = σ * offset b z (q+s) := by unfold u a offset; ring
  have htime (s) (hs : s ∈ Icc 0 (t-q)) : (q:ℝ)+s ∈ Icc (q:ℝ) t := by
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hu : ContinuousOn u (Icc 0 (t-q)) := continuousOn_const.mul
    ((((solved ht' hb).cont.re.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => ⟨hq.trans (htime s hs).1,(htime s hs).2⟩))).sub continuousOn_const)
  have hp := offset_sign hb ht' hq hpos (fun s hs =>
    hn _ (Icc_subset_Icc_right ht.2 hs) (earlier ht' hs.2))
  have hw : f (t-q) ≤ u (t-q) := by
    refine barrier_compare (b := a) hc hcont hu (by simpa [u,offset] using hstart)
      (fun s hs => sub_pos.mp ((hid s).symm ▸ hp _ (htime _ hs)))
      (fun s hs => hd s ⟨hs.1,hs.2.trans_le (sub_le_sub ht.2 le_rfl)⟩) ?_
      (sub_nonneg.mpr ht.1)
    intro s hs
    have hs' := htime s (Ioo_subset_Icc_self hs)
    have hs₀ : (q:ℝ)+s ∈ Ioo 0 t := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have der := (((along_deriv hb ht' hs₀).comp s
      ((hasDerivAt_id' s).const_add (q:ℝ))).sub_const (b q)).const_mul σ
    rw [mul_one] at der
    refine ⟨_,der,?_⟩
    rw [hid]
    exact drift_floor hc' hm (h _ (Icc_subset_Icc_right ht.2 hs') (earlier ht' hs'.2))
      (hy _ hs'.1 (earlier ht' hs'.2)) hσ
  have hl : f r - a r ≤ f (t-q) - a (t-q) :=
    hmin ⟨sub_nonneg.mpr ht.1,sub_le_sub ht.2 le_rfl⟩
  refine hl.trans ((sub_le_sub hw (le_refl (a (t-q)))).trans ?_)
  rw [hid,add_sub_cancel]
  exact offset_le _ _ _ _ hσ

theorem aperture (hc : c < 2) (T : ℝ) :
    ∃ M : ℕ, T ≤ M ∧ c ≤ (2-c)*(M:ℝ)^2 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max T (max 1 (c/(2-c))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hM
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₂
  refine ⟨M,h₁.le,((div_lt_iff₀ (sub_pos.mpr hc)).mp h₄).le.trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sub_pos.mpr hc).le

theorem approach (hb : Continuous b) (hc : 0 < c) (hc' : c < 2) (hf : Fence b c)
    (hi : 0 ≤ z.im) (h₀ : z ≠ (b 0:ℂ)) (hz : z ∉ Domain b T)
    (hm : c ≤ (2-c)*(M:ℝ)^2) (hε : 0 < ε) :
    ∃ t ∈ Icc 0 T, z ∈ Domain b t ∧ (G b t z).im ∈ Ioo 0 ε ∧
      |offset b z t| ≤ M * (G b t z).im := by
  obtain ⟨s,hs,hs',hgap⟩ := small_gap hb h₀ hz hε
  have hy : (G b s z).im < ε := (LoewnerFlow.gap (b s) _).trans_lt hgap
  have hm' : Icc (0:ℝ) s ∈ 𝓝[<] s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.1)] with x hx hx'
    exact ⟨le_of_lt hx',le_of_lt hx⟩
  have ht := ((solved hs' hb).cont.im s (right_mem_Icc.mpr hs.1.le)).mono_of_mem_nhdsWithin hm'
  obtain ⟨u,hu,hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (ht.tendsto.eventually (gt_mem_nhds hy))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hs.1 (show u < s from hu))
  have hq₀ := (max_lt_iff.mp hq).1.le
  have hq₁ := earlier hs' hq'.le
  have hq₂ : (G b q z).im < ε := hu' ⟨(max_lt_iff.mp hq).2,hq'⟩
  by_contra he
  have hwide (t) (htt : t ∈ Icc (q:ℝ) T) (hd : z ∈ Domain b t) :
      M * (G b t z).im < |offset b z t| := by
    by_contra! hl
    have ht₀ := hq₀.trans htt.1
    have hp : 0 < (G b t z).im := by
      by_contra! hn
      have ha := hl.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn)
      have heq := abs_nonpos_iff.mp ha
      obtain ⟨n,h⟩ := hd
      obtain ⟨f,-,-,hh⟩ := height_formula n hb z
      have hi' : 0 ≤ (G b t z).im := by
        rw [h.eq_sol hb ⟨ht₀,le_rfl⟩,hh]
        exact mul_nonneg hi (exp_pos _).le
      apply (solved (show z ∈ Domain b t from ⟨n,h⟩) hb).avoids t ⟨ht₀,le_rfl⟩
      exact Complex.ext (by simpa [offset] using heq) (by simp [hi'.antisymm hn])
    exact he ⟨t,⟨ht₀,htt.2⟩,hd,⟨hp,(decreasing_height hb hd hi ⟨hq₀,htt.1⟩
      (right_mem_Icc.mpr htt.1)).trans_lt hq₂⟩,hl⟩
  obtain ⟨δ,hδ,hδ'⟩ := gap_after hb hc hc' hf hi hm hq₀ (hq'.le.trans hs.2) hq₁ hwide
  obtain ⟨d,hd,hd'⟩ := gap_lower hq₁ hb
  obtain ⟨t,ht,ht',hgap'⟩ := small_gap hb h₀ hz (lt_min hδ hd)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hgap'
  rcases le_total (q:ℝ) t with hl|hl
  · exact h₁.not_ge (hδ' t ⟨hl,ht.2⟩ ht')
  exact h₂.not_ge (hd' t ⟨ht.1.le,hl⟩).le

end Thesis.TraceFlow

end
end

-- Source: Stage6/Generation.lean
/-! # Exact identification of every finite Loewner domain -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {z : ℂ} {t T g : ℝ}

structure Generated (b : ℝ → ℝ) : Prop where
  cont : Continuous b
  start : b 0 = 0
  extends_tip : Extends b
  real : ∀ x : ℝ, x ≠ 0 → ∀ T ≥ 0, (x:ℂ) ∈ Domain b T
  cuts : ∀ T ≥ 0, surviving b T = Geometry.upper \ trace b '' Icc 0 T

theorem target_G (hb : Continuous b) (ht : 0 ≤ t) (hz : z ∈ surviving b t) :
    target b t (offset b z t) (G b t z).im = z := by
  unfold target
  rw [show (b t:ℂ)+((offset b z t:ℂ)+pole (G b t z).im) = G b t z by
    apply Complex.ext <;> simp [offset,pole]]
  exact (conformal hb ht).left hz

theorem generation {c : ℝ} (hb : Continuous b) (h₀ : b 0 = 0) (he : Extends b)
    (hcone : Cones b) (hc : 0 < c) (hc' : c < 2) (hf : Fence b c) : Generated b := by
  refine ⟨hb,h₀,he,?_,?_⟩
  · intro x hx T _
    by_contra hz
    obtain ⟨M,-,hM⟩ := aperture hc' T
    obtain ⟨t,ht,hd,hp,-⟩ := approach hb hc hc' hf (by simp)
      (by simpa [h₀] using hx : (x:ℂ) ≠ (b 0:ℂ)) hz hM one_pos
    have hh := (stays_real hb ht.1 hd).mpr (Complex.ofReal_im _)
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hh
    exact hp.1.ne' hh
  intro T hT
  ext z
  constructor
  · rintro ⟨hi,hd⟩
    refine ⟨hi,?_⟩
    rintro ⟨s,hs,rfl⟩
    exact he.exits hb hs.1 (earlier hd hs.2)
  rintro ⟨hi,ha⟩
  refine ⟨hi,?_⟩
  change 0 < z.im at hi
  by_contra hz
  have hne : z ≠ (b 0:ℂ) := fun h => by simp [h] at hi
  obtain ⟨M,hT',hM⟩ := aperture hc' T
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
    (show ContinuousOn (fun s => dist (trace b s) z) (Icc 0 T) by
      simp only [dist_eq_norm]
      exact (((he.cont hb).mono Icc_subset_Ici_self).sub continuousOn_const).norm)
  have hp : 0 < dist (trace b s) z := dist_pos.mpr (fun h => ha ⟨s,hs,h⟩)
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hcone M _ hp)
  obtain ⟨t,ht,hd,hy,hx⟩ := approach hb hc hc' hf hi.le hne hz hM hε
  have hh' : dist (trace b t) (target b t (offset b z t) (G b t z).im) < dist (trace b s) z :=
    hh hy t ⟨ht.1,ht.2.trans hT'⟩ _ hx
  rw [target_G hb ht.1 ⟨hi,hd⟩] at hh'
  exact hh'.not_ge (hmin ht)

theorem generated_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Generated (drive B g w) := by
  filter_upwards [hB.cont,hB.eval_zero_ae_eq_zero,extension_ae hB hg hg',
    cones_ae hB hg hg',fences hB hg hg'] with w hw h₀ he hd hf
  obtain ⟨c,hc,hc',hf⟩ := hf
  exact generation (continuous_const.mul (hw.comp continuous_real_toNNReal))
    (by simp [drive,Sampling.raw,h₀]) he hd hc hc' hf

theorem Generated.zero (h : Generated b) : trace b 0 = 0 := by
  simp [trace_zero h.cont,h.start]

theorem Generated.path (h : Generated b) : ContinuousOn (trace b) (Ici 0) :=
  h.extends_tip.cont h.cont

theorem Generated.tip_dichotomy (h : Generated b) (ht : 0 ≤ t) :
    trace b t = 0 ∨ trace b t ∈ Geometry.upper := by
  rcases (h.extends_tip.closed_upper h.cont ht).eq_or_lt with he|he
  · left
    have hz : ((trace b t).re:ℂ) = trace b t := Complex.ext rfl he
    by_contra hne
    exact h.extends_tip.exits h.cont ht (hz ▸ h.real _ (fun hx => hne (hz.symm.trans
      (by simp [hx]))) t ht)
  exact .inr he

end Thesis.TraceFlow

end
end

-- Source: Stage6/Squeeze.lean
/-! # A compactness argument for monotone horizontal trajectories -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {a d l r ε t : ℝ} {z : ℂ}

theorem horizontal_mono (hb : Continuous b) (hz : z ∈ Domain b t)
    (ha : 0 ≤ a) (hd : d ≤ t) (had : a ≤ d)
    (hn : ∀ s ∈ Icc a d, 0 < |offset b z s|) :
    MonotoneOn (fun s => (G b s z).re) (Icc a d) ∨
    AntitoneOn (fun s => (G b s z).re) (Icc a d) := by
  have hh : ContinuousOn (fun s => (G b s z).re) (Icc a d) :=
    (solved hz hb).cont.re.mono (Icc_subset_Icc ha hd)
  rcases (abs_pos.mp (hn _ (left_mem_Icc.mpr had))).lt_or_gt with h|h
  · right
    have hs := offset_sign (σ := -1) hb (earlier hz hd) ha (by simpa using h) hn
    refine (strictAntiOn_of_deriv_neg (convex_Icc _ _) hh ?_).antitoneOn
    intro s hss
    rw [interior_Icc] at hss
    rw [(along_deriv hb hz ⟨ha.trans_lt hss.1,hss.2.trans_le hd⟩).deriv]
    have hl : offset b z s < 0 := by simpa using hs s (Ioo_subset_Icc_self hss)
    exact div_neg_of_neg_of_pos (by linarith)
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hl.ne) (sq_nonneg _))
  left
  have hs := offset_sign (σ := 1) hb (earlier hz hd) ha (by simpa using h) hn
  refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) hh ?_).monotoneOn
  intro s hss
  rw [interior_Icc] at hss
  rw [(along_deriv hb hz ⟨ha.trans_lt hss.1,hss.2.trans_le hd⟩).deriv]
  have hl : 0 < offset b z s := by simpa using hs s (Ioo_subset_Icc_self hss)
  positivity

theorem dense_squeeze {f : ℝ → ℝ → ℝ} (hb : Continuous b) (hal : a < l) (hrd : r < d)
    (hm : ∀ᶠ y in 𝓝[>] (0:ℝ), MonotoneOn (f y) (Icc a d) ∨ AntitoneOn (f y) (Icc a d))
    (hl : ∀ q : ℚ, (q:ℝ) ∈ Ioo a d →
      Tendsto (fun y => f y q) (𝓝[>] (0:ℝ)) (𝓝 (b q))) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ Icc l r, |f y s - b s| < ε := by
  apply isCompact_Icc.induction_on (p := fun S => ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ S, |f y s - b s| < ε)
  · simp
  · exact fun _ _ h h' => h'.mono fun _ hy s hs => hy s (h hs)
  · intro U V hU hV
    filter_upwards [hU,hV] with y hy hy'
    exact fun s hs => hs.elim (hy s) (hy' s)
  intro s hs
  have hs' := Ioo_mem_nhds (hal.trans_le hs.1) (hs.2.trans_lt hrd)
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨v,w,hvw,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs'
    (Metric.tendsto_nhds.mp (hb.continuousAt (x := s)).tendsto _ hδ))
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hvw.1
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hvw.2
  have hu := hh (show (p:ℝ) ∈ Ioo v w from ⟨hp,hp'.trans hvw.2⟩)
  have hv := hh (show (q:ℝ) ∈ Ioo v w from ⟨hvw.1.trans hq,hq'⟩)
  refine ⟨Icc (p:ℝ) q,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hp' hq),?_⟩
  filter_upwards [hm,Metric.tendsto_nhds.mp (hl p hu.1) _ hδ,
    Metric.tendsto_nhds.mp (hl q hv.1) _ hδ] with y hy hy₁ hy₂
  intro x hx
  have hx' := hh (show x ∈ Ioo v w from ⟨hp.trans_le hx.1,hx.2.trans_lt hq'⟩)
  have h₁ : |f y p - b x| < ε := by
    rw [← Real.dist_eq]
    have h₁ : dist (b p) (b s) < ε/3 := hu.2
    have h₂ : dist (b x) (b s) < ε/3 := hx'.2
    linarith [dist_triangle (f y p) (b p) (b x),dist_triangle_right (b p) (b x) (b s)]
  have h₂ : |f y q - b x| < ε := by
    rw [← Real.dist_eq]
    have h₁ : dist (b q) (b s) < ε/3 := hv.2
    have h₂ : dist (b x) (b s) < ε/3 := hx'.2
    linarith [dist_triangle (f y q) (b q) (b x),dist_triangle_right (b q) (b x) (b s)]
  rw [abs_lt] at h₁ h₂ ⊢
  have hp₀ := Ioo_subset_Icc_self hu.1
  have hq₀ := Ioo_subset_Icc_self hv.1
  have hx₀ := Ioo_subset_Icc_self hx'.1
  rcases hy with hy|hy <;> constructor <;>
    linarith [hy hp₀ hx₀ hx.1,hy hx₀ hq₀ hx.2]

theorem fast_crossing (hb : Continuous b) (hz : z ∈ Domain b t)
    (hl : 0 ≤ l) (hr : r ≤ t) (hlr : l < r)
    (hw : ∀ s ∈ Icc l r, |(G b s z).im| < |offset b z s|)
    (hn : ∀ s ∈ Icc l r, |offset b z s| < ε) :
    1 ≤ |((G b r z).re - (G b l z).re)/(r-l)| * ε := by
  have hc : ContinuousOn (fun s => (G b s z).re) (Icc l r) :=
    (solved hz hb).cont.re.mono (Icc_subset_Icc hl hr)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ hlr hc
    (fun s hs => along_deriv hb hz ⟨hl.trans_lt hs.1,hs.2.trans_le hr⟩)
  have hs' := Ioo_subset_Icc_self hs
  rw [← he]
  have hx : 0 < |offset b z s| := (abs_nonneg _).trans_lt (hw _ hs')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn s hs').le (abs_nonneg _))
  rw [← abs_mul,div_mul_eq_mul_div]
  have hp : 0 < offset b z s ^ 2 + (G b s z).im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp hx)) (sq_nonneg _)
  apply le_trans _ (le_abs_self _)
  rw [le_div_iff₀ hp]
  nlinarith [sq_lt_sq.mpr (hw _ hs')]

theorem cannot_follow {Z : ℝ → ℂ} (hb : Continuous b)
    (ha : 0 ≤ a) (hd : d ≤ t) (had : a < d)
    (hz : ∀ᶠ y in 𝓝[>] (0:ℝ), Z y ∈ Domain b t ∧
      ∀ s ∈ Icc a d, |(G b s (Z y)).im| < |offset b (Z y) s|)
    (hl : ∀ q : ℚ, (q:ℝ) ∈ Ioo a d →
      Tendsto (fun y => (G b q (Z y)).re) (𝓝[>] (0:ℝ)) (𝓝 (b q))) : False := by
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn had
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hp'
  let f := fun y s => (G b s (Z y)).re
  have hm : ∀ᶠ y in 𝓝[>] (0:ℝ), MonotoneOn (f y) (Icc a d) ∨ AntitoneOn (f y) (Icc a d) :=
    hz.mono fun _ hy => horizontal_mono hb hy.1 ha hd had.le
      (fun s hs => (abs_nonneg _).trans_lt (hy.2 s hs))
  have ht := (((hl q ⟨hp.trans hq,hq'⟩).sub (hl p ⟨hp,hp'⟩)).div_const ((q:ℝ)-p)).abs
  let C := |(b q - b p)/((q:ℝ)-p)| + 1
  have hc : 0 < C := by unfold C; positivity
  have hh := ht.eventually (gt_mem_nhds (show |(b q - b p)/((q:ℝ)-p)| < C by unfold C; linarith))
  obtain ⟨y,hy,hy',hy''⟩ := (hz.and (hh.and (dense_squeeze hb hp hq' hm hl (inv_pos.mpr hc)))).exists
  have he := fast_crossing hb hy.1 (ha.trans hp.le) (hq'.le.trans hd) hq
    (fun s hs => hy.2 _ (Icc_subset_Icc hp.le hq'.le hs)) hy''
  rw [← div_eq_mul_inv,le_div_iff₀ hc,one_mul] at he
  exact (not_lt.mpr he) hy'

end Thesis.TraceFlow

end
end

-- Source: Stage6/Capacity.lean
/-! # A positive time removes an interior point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Chordal
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {t : ℝ}

theorem disk_shrink {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u disk)
    (hm : MapsTo u disk Geometry.upper) :
    ‖deriv u 0‖ ≤ 2 * (u 0).im := by
  have hp : 0 < (u 0).im := hm center_mem
  have he := (disk_chart hp).symm
  have hh := Complex.norm_deriv_le_one_of_mapsTo_ball (he.hol.comp hd hm)
    (by rw [Function.comp_apply,cayley_center]
        exact fun z hz => ball_subset_closedBall (he.into (hm hz))) one_pos
  rw [deriv_comp 0 (cayley_at hp).differentiableAt
    (hd.differentiableAt (isOpen_ball.mem_nhds center_mem)),(cayley_at hp).deriv,
    norm_mul,norm_div,norm_one,width hp,one_div,inv_mul_le_iff₀ (by positivity),mul_one] at hh
  exact hh

theorem Generated.grows (h : Generated b) (hm : Survives b (mark 1)) (ht : 0 < t) :
    ∃ s ∈ Ioc 0 t, trace b s ∈ Geometry.upper := by
  have hev : Evolution 1 1 b (G b) := by
    have he : (fun s => 1 * b s) = b := by simp
    simpa only [he] using (Survives.evolution (g := 1) (r := 1) h.cont (he.symm ▸ hm))
  let z := fun s => observation 1 (b s) (G b s)
  obtain ⟨hu,hd⟩ := hm.time_cont h.cont
  have ho : Orbit 1 1 z := hev.orbit h.start
    ((hu.re.prodMk (hu.im.prodMk hd.norm)).prodMk h.cont)
  have hs : StrictMonoOn (U 1 ∘ z) (Ici (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (ho.clock_cont one_pos)
    intro s hs
    rw [interior_Ici] at hs
    rw [(ho.clock one_pos hs).deriv]
    exact (Loewner.coefficients 1 (Chordal.X 1 (z s)) (ho.height s (le_of_lt hs))).1
  have hclock : U 1 (z 0) < U 1 (z t) := hs (show (0:ℝ) ∈ Ici 0 from le_rfl) ht.le ht
  rw [ho.clock_zero one_pos] at hclock
  by_contra he
  have heq : surviving b t = Geometry.upper := by
    rw [h.cuts _ ht.le]
    refine Subset.antisymm sdiff_subset fun w hw => ⟨hw,?_⟩
    rintro ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with h₀|h₀
    · simp [← h₀,h.zero,Geometry.upper] at hw
    exact he ⟨s,⟨h₀,hs.2⟩,hw⟩
  have hh := conformal h.cont ht.le
  rw [heq] at hh
  have hu' := ((translate (b t)).comp (hh.comp (movement one_pos)))
  have ha : AtMark 1 (z t) (G b t) :=
    ⟨differentiableAt_of_deriv_ne_zero (hev.regular _ ht.le),rfl,rfl,rfl⟩
  have hle : ‖deriv (shifted 1 1 (z t) (G b t)) 0‖ ≤
      2 * (shifted 1 1 (z t) (G b t) 0).im := by
    have hfunc : shifted 1 1 (z t) (G b t) =
        (fun w : ℂ => w - b t) ∘ (G b t ∘ move 1) := by
      funext w; simp [shifted,z,observation,W]
    rw [hfunc]
    exact disk_shrink hu'.hol hu'.into
  rw [ha.spatial one_pos,ha.im] at hle
  have hl : 1 ≤ Chordal.Y (z t) / (1*J (z t)) :=
    (one_le_div (by simpa using ho.jac t ht.le)).mpr (by linarith)
  exact hclock.not_ge (neg_nonpos.mpr (log_nonneg hl))

end Thesis.TraceFlow

end
end

-- Source: Stage6/Restart.lean
/-! # How the tip transforms at a deterministic restart time -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {s t y g : ℝ}

def fresh (b : ℝ → ℝ) (s u : ℝ) := b (s + max u 0) - b s

omit [MeasurableSpace Ω] in
theorem fresh_drive (B : ℝ≥0 → Ω → ℝ) (g : ℝ) (w : Ω) (hs : 0 ≤ s) :
    fresh (drive B g w) s =
    drive (fun t v => B (s.toNNReal+t) v - B s.toNNReal v) g w := by
  funext u
  simp [fresh,drive,Sampling.raw,Real.toNNReal_add hs (le_max_right u 0),
    show (max u 0).toNNReal = u.toNNReal by ext; simp, mul_sub]

theorem rational_restarts (hB : IsBrownianReal B P) (g : ℝ) {F : (ℝ → ℝ) → Prop}
    (h : ∀ C : ℝ≥0 → Ω → ℝ, IsBrownianReal C P → ∀ᵐ w ∂P, F (drive C g w)) :
    ∀ᵐ w ∂P, ∀ q : ℚ, 0 ≤ (q:ℝ) → F (fresh (drive B g w) q) := by
  apply ae_all_iff.mpr
  intro q
  filter_upwards [h _ (hB.shift (q:ℝ).toNNReal)] with w hw
  intro hq
  rw [fresh_drive B g w hq]
  exact hw

theorem pull_tip (hb : Continuous b) (hs : s ∈ Icc 0 t) (hy : 0 < y) :
    G b s (tipAt b t y) = (b s:ℂ) + tipAt (fresh b s) (t-s) y := by
  have hc : Continuous (fresh b s) :=
    (hb.comp (continuous_const.add (continuous_id.max continuous_const))).sub continuous_const
  have hv := sub_nonneg.mpr hs.2
  have ht := hs.1.trans hs.2
  have he := pull hb ht (ppos hy)
    (show t-s ∈ Icc 0 t from ⟨hv,sub_le_self _ hs.1⟩)
  rw [sub_sub_cancel] at he
  have hh : (b t:ℂ) + back (turn b t) (pole y) (t-s) ∈ Geometry.upper := by
    simpa [Geometry.upper] using (ppos hy).trans_le (back_height (turn_cont hb t) (ppos hy) hv)
  have hturn : EqOn (turn b t) (turn (fresh b s) (t-s)) (Icc 0 (t-s)) := by
    intro u hu
    rw [turn,turn,fresh,fresh,max_eq_left hv,max_eq_left (sub_nonneg.mpr hu.2),
      add_sub_cancel,show s + (t-s-u) = t-u by ring]
    ring
  have heq : back (turn b t) (pole y) (t-s) = back (turn (fresh b s) (t-s)) (pole y) (t-s) :=
    back_causal _ (turn_cont hb t) (turn_cont hc _) _ hturn hv
  rw [show tipAt b t y = _ from he.symm,(conformal hb hs.1).right hh,
    tip_eq hc hv hy,heq,fresh,max_eq_left hv,add_sub_cancel,Complex.ofReal_sub]
  abel

def afterTip (b : ℝ → ℝ) (s t : ℝ) := (b s:ℂ) + trace (fresh b s) (t-s)

theorem pull_limit (h : Generated b) (hs : s ∈ Icc 0 t) (hf : Generated (fresh b s)) :
    Tendsto (fun y => G b s (tipAt b t y)) (𝓝[>] (0:ℝ)) (𝓝 (afterTip b s t)) := by
  exact ((hf.extends_tip.limit (sub_nonneg.mpr hs.2)).const_add (b s:ℂ)).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ hy => (pull_tip h.cont hs hy).symm)

theorem tip_survives (h : Generated b) (hs : s ∈ Icc 0 t) (hf : Generated (fresh b s))
    (hi : trace (fresh b s) (t-s) ∈ Geometry.upper) :
    trace b t ∈ surviving b s := by
  have hh : afterTip b s t ∈ Geometry.upper := by simpa [afterTip,Geometry.upper] using hi
  have hc := conformal h.cont hs.1
  have ht := hs.1.trans hs.2
  have hl := (hc.inv.continuousOn.continuousAt (upper_open.mem_nhds hh)).tendsto.comp
    (pull_limit h hs hf)
  have he : trace b t = inverse b s (afterTip b s t) := by
    apply tendsto_nhds_unique (h.extends_tip.limit ht)
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hz := (tip_mem h.cont ht hy).1
    exact hc.left ⟨hz.1,earlier hz.2 hs.2⟩
  rw [he]
  exact hc.back hh

theorem return_limit (h : Generated b) (ht : trace b t = 0) (hs : s ∈ Icc 0 t)
    (hf : Generated (fresh b s)) :
    Tendsto (fun y => G b s (tipAt b t y)) (𝓝[>] (0:ℝ)) (𝓝 (b s:ℂ)) := by
  rcases hf.tip_dichotomy (sub_nonneg.mpr hs.2) with hz|hi
  · simpa only [afterTip,hz,add_zero] using pull_limit h hs hf
  have hh := (tip_survives h hs hf hi).1
  simp [ht,Geometry.upper] at hh

end Thesis.TraceFlow

end
end

-- Source: Stage6/Interior.lean
/-! # At every strictly positive time the tip lies in the open half-plane -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {t g : ℝ}

theorem Generated.away (h : Generated b) (hm : Survives b (mark 1)) (ht : 0 < t) :
    ∃ a : ℚ, ∃ d ε : ℝ, 0 < (a:ℝ) ∧ (a:ℝ) < d ∧ d < t ∧ 0 < ε ∧
      ∀ s ∈ Icc (a:ℝ) d, ε < ‖trace b s‖ := by
  obtain ⟨s,hs,hz⟩ := h.grows hm (half_pos ht)
  have hs' := hs.2.trans_lt (half_lt_self ht)
  have hp : 0 < ‖trace b s‖ := lt_of_lt_of_le hz (Complex.im_le_norm _)
  have hc := (h.path.continuousAt (Ici_mem_nhds hs.1)).norm
  obtain ⟨l,r,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hs.1 hs') (hc.eventually (lt_mem_nhds (half_lt_self hp))))
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h₁.1
  have ha₀ := h₂ (show (a:ℝ) ∈ Ioo l r from ⟨ha,ha'.trans h₁.2⟩)
  exact ⟨a,s,_,ha₀.1.1,ha',hs',half_pos hp,fun v hv =>
    (h₂ (show v ∈ Ioo l r from ⟨ha.trans_le hv.1,hv.2.trans_lt h₁.2⟩)).2⟩

theorem wide_near_return {a d ε : ℝ} (h : Generated b) (hcone : Cones b)
    (ha : 0 ≤ a) (had : a < d) (hd : d < t) (hε : 0 < ε)
    (hh : ∀ s ∈ Icc a d, ε < ‖trace b s‖)
    (ht : trace b t = 0) (hf : Generated (fresh b a)) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), tipAt b t y ∈ Domain b t ∧
      ∀ s ∈ Icc a d, |(G b s (tipAt b t y)).im| < |offset b (tipAt b t y) s| := by
  have hat := (had.trans hd).le
  have ht₀ := ha.trans hat
  have hz := h.extends_tip.limit ht₀
  rw [ht] at hz
  have hl : Tendsto (fun y => (G b a (tipAt b t y)).im) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_im,Function.comp_def] using
      Complex.continuous_im.continuousAt.tendsto.comp (return_limit h ht ⟨ha,hat⟩ hf)
  obtain ⟨M,hM⟩ := exists_nat_gt (max d (1:ℝ))
  obtain ⟨hM₁,hM₂⟩ := max_lt_iff.mp hM
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hcone M _ (half_pos hε))
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hz _ (half_pos hε),
    hl.eventually (gt_mem_nhds (show 0 < δ from hδ))] with y hy hy' hy''
  have hv := (tip_mem h.cont ht₀ hy).1
  refine ⟨hv.2,fun s hs => ?_⟩
  have hs₀ := ha.trans hs.1
  have hs' := hs.2.trans hd.le
  have hd' : tipAt b t y ∈ surviving b s := ⟨hv.1,earlier hv.2 hs'⟩
  have hi : 0 < (G b s (tipAt b t y)).im := forward_upper h.cont hs₀ hd'
  rw [abs_of_pos hi]
  by_contra! he
  have hu : (G b s (tipAt b t y)).im < δ := (decreasing_height h.cont hv.2
    (le_of_lt hv.1) ⟨ha,hat⟩ ⟨hs.1,hs'⟩).trans_lt hy''
  have hl' : dist (trace b s) (target b s (offset b (tipAt b t y) s)
      (G b s (tipAt b t y)).im) < ε/2 :=
    hδ' ⟨hi,hu⟩ s ⟨hs₀,hs.2.trans hM₁.le⟩ _ (he.trans (le_mul_of_one_le_left hi.le hM₂.le))
  rw [target_G h.cont hs₀ hd'] at hl'
  have hx := dist_triangle (trace b s) (tipAt b t y) 0
  rw [dist_zero_right (trace b s)] at hx
  linarith [hh _ hs]

theorem no_return (h : Generated b) (hcone : Cones b) (hm : Survives b (mark 1))
    (hf : ∀ q : ℚ, 0 ≤ (q:ℝ) → Generated (fresh b q)) (ht : 0 < t) :
    trace b t ∈ Geometry.upper := by
  rcases h.tip_dichotomy ht.le with he|he
  · obtain ⟨a,d,ε,ha,had,hd,hε,hh⟩ := h.away hm ht
    have hz := wide_near_return h hcone ha.le had hd hε hh he (hf a ha.le)
    refine (cannot_follow h.cont ha.le hd.le had hz ?_).elim
    intro q hq
    have hq₀ := (ha.trans hq.1).le
    simpa only [Complex.ofReal_re,Function.comp_def] using
      Complex.continuous_re.continuousAt.tendsto.comp
        (return_limit h he ⟨hq₀,(hq.2.trans hd).le⟩ (hf q hq₀))
  exact he

theorem interior_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Generated (drive B g w) ∧ ∀ t > 0, trace (drive B g w) t ∈ Geometry.upper := by
  filter_upwards [generated_ae hB hg hg',cones_ae hB hg hg',
    non_swallowing hB hg hg' (by simp [mark] : 0 < (mark 1).im),
    rational_restarts hB g (fun _ hc => generated_ae hc hg hg')] with w hw hc hm hf
  exact ⟨hw,fun _ ht => no_return hw hc hm hf ht⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Simple.lean
/-! # The simple Brownian chordal trace on the full half-line -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {s t g κ : ℝ}

structure Simple (b : ℝ → ℝ) : Prop extends Generated b where
  interior : ∀ t > 0, trace b t ∈ Geometry.upper
  later : ∀ s ≥ 0, ∀ t > s, trace b t ∈ surviving b s

theorem Simple.injective (h : Simple b) : InjOn (trace b) (Ici 0) := by
  have hn (s t : ℝ) (hs : 0 ≤ s) (ht : s < t) : trace b s ≠ trace b t :=
    fun he => h.extends_tip.exits h.cont hs (he.symm ▸ (h.later s hs t ht).2)
  intro s hs t ht he
  exact le_antisymm (le_of_not_gt fun hst => hn _ _ ht hst he.symm)
    (le_of_not_gt fun hst => hn _ _ hs hst he)

theorem simple_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂P, Simple (drive B g w) := by
  filter_upwards [interior_ae hB hg hg',
    rational_restarts (F := fun u => Generated u ∧ ∀ t > 0, trace u t ∈ Geometry.upper)
      hB g (fun _ h => interior_ae h hg hg')] with w hw hf
  refine ⟨hw.1,hw.2,fun s hs t ht => ?_⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
  have hq₀ := hs.trans hq.le
  have he := hf q hq₀
  have hz := tip_survives hw.1 ⟨hq₀,hq'.le⟩ he.1 (he.2 _ (sub_pos.mpr hq'))
  exact ⟨hz.1,earlier hz.2 hq.le⟩

/-- All times, including the geometric identification of the domain, on one event. -/
theorem simple_trace (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4) :
    ∀ᵐ w ∂P, let b := drive B (√κ) w
      Extends b ∧ ContinuousOn (trace b) (Ici 0) ∧ InjOn (trace b) (Ici 0) ∧
      trace b 0 = 0 ∧ (∀ t > 0, trace b t ∈ Geometry.upper) ∧
      (∀ x : ℝ, x ≠ 0 → ∀ t ≥ 0, (x:ℂ) ∈ Domain b t) ∧
      ∀ t ≥ 0, surviving b t = Geometry.upper \ trace b '' Icc 0 t ∧
        Bihol (G b t) (inverse b t) (Geometry.upper \ trace b '' Icc 0 t) Geometry.upper := by
  filter_upwards [simple_ae hB (sqrt_pos_of_pos hk)
    (by nlinarith [sq_sqrt hk.le])] with w hw
  exact ⟨hw.extends_tip,hw.toGenerated.path,hw.injective,hw.toGenerated.zero,
    hw.interior,hw.real,fun t ht => ⟨hw.cuts _ ht,(hw.cuts _ ht) ▸ conformal hw.cont ht⟩⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Random.lean
/-! # Measurability of the trace as a random continuous path -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g t y : ℝ}

theorem tip_measurable (h : Driver P B) (g : ℝ) (ht : 0 ≤ t) (hy : 0 < y) :
    Measurable (fun w => tipAt (drive B g w) t y) := by
  have hd (s) : Measurable (fun w => drive B g w s) := measurable_const.mul (h.meas _)
  have hh (w) := tip_eq (h.scaled g w) ht hy
  simp_rw [hh]
  exact (Complex.continuous_ofReal.measurable.comp (hd t)).add
    (back_eval (fun w => turn_cont (h.scaled g w) t)
      (fun s _ => (hd _).sub (hd _)) _ (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩))

theorem eval_measurable (h : Driver P B) (hs : ∀ w, Simple (drive B g w)) (ht : 0 ≤ t) :
    Measurable (fun w => trace (drive B g w) t) := by
  have he : Tendsto Angle.layer atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall layer_pos⟩
  exact measurable_of_tendsto_metrizable (fun n => tip_measurable h g ht (layer_pos n))
    (tendsto_pi_nhds.mpr fun w => ((hs w).extends_tip.limit ht).comp he)

theorem nice_version (hB : IsBrownianReal B P) (g : ℝ) {F : (ℝ → ℝ) → Prop}
    (hh : ∀ᵐ w ∂P, F (drive B g w)) :
    ∃ C, Driver P C ∧ (∀ᵐ w ∂P, ∀ t, B t w = C t w) ∧ ∀ w, F (drive C g w) := by
  classical
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨A,ha,he⟩ := continuous_version hB
  have hA : ∀ᵐ w ∂P, F (drive A g w) := by
    filter_upwards [he,hh] with w hw hu
    rwa [← same_driver hw g]
  obtain ⟨S,hm,hs,hh'⟩ := full_set hA
  obtain ⟨v,hv⟩ := hs.exists
  let pick := fun w => if w ∈ S then w else v
  have hp : Measurable pick := Measurable.ite hm measurable_id measurable_const
  let C := fun t w => A t (pick w)
  have he' : ∀ᵐ w ∂P, ∀ t, A t w = C t w :=
    hs.mono fun w hw t => congrArg (A t) (ite_eq_left hw).symm
  have hc (w : Ω) : Continuous (fun t => C t w) := ha.paths (pick w)
  refine ⟨C,⟨fun t => (ha.meas t).comp hp,⟨ha.law.toIsPreBrownianReal.congr
    (fun t => he'.mono fun w hw => hw t),Eventually.of_forall hc⟩,
    hc,fun w => ha.starts (pick w)⟩,?_,?_⟩
  · exact (he.and he').mono fun w hw t => (hw.1 t).trans (hw.2 t)
  · intro w
    exact hh' (pick w) (by unfold pick; split <;> assumption)

theorem random_trace (hB : IsBrownianReal B P) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ γ : Ω → C(ℝ≥0,ℂ), Measurable γ ∧
      (∀ w, Function.Injective (γ w) ∧ γ w 0 = 0 ∧ ∀ t > 0, γ w t ∈ Geometry.upper) ∧
      ∀ᵐ w ∂P, Simple (drive B (√κ) w) ∧ ∀ t : ℝ≥0, γ w t = trace (drive B (√κ) w) t := by
  have hs := simple_ae hB (sqrt_pos_of_pos hk) (by nlinarith [sq_sqrt hk.le])
  obtain ⟨C,hc,he,hh⟩ := nice_version hB _ hs
  let γ : Ω → C(ℝ≥0,ℂ) := fun w => ⟨fun t => trace (drive C (√κ) w) t,
    (hh w).toGenerated.path.comp_continuous NNReal.continuous_coe (fun t => t.2)⟩
  refine ⟨γ,ContinuousMap.measurable_iff_eval.mpr fun t => eval_measurable hc hh t.2,?_,?_⟩
  · intro w
    exact ⟨fun s t h => NNReal.eq ((hh w).injective s.2 t.2 h),(hh w).toGenerated.zero,
      fun t ht => (hh w).interior _ (NNReal.coe_pos.mpr ht)⟩
  filter_upwards [he] with w hw
  rw [same_driver hw (√κ)]
  exact ⟨hh w,fun _ => rfl⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Cuts.lean
/-! # The actual finite cuts in the pinned disk -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r t : ℝ} {z : ℂ}

def pinned (b : ℝ → ℝ) (r t : ℝ) := unmove r (trace b t)
def edge (r : ℝ) := boundary '' Icc 0 r
def piece (b : ℝ → ℝ) (r t : ℝ) := edge r ∪ pinned b r '' Icc 0 t

theorem edge_unit (hz : z ∈ edge r) : ‖z‖ = 1 := by
  obtain ⟨x,-,rfl⟩ := hz
  exact boundary_unit _

theorem edge_compact (r : ℝ) : IsCompact (edge r) := by
  have hn (x : ℝ) : (x:ℂ) - conj Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  exact isCompact_Icc.image ((Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.sub continuous_const) hn)

theorem pin_start (h : Simple b) (_hr : 0 < r) : pinned b r 0 = boundary r := by
  rw [pinned,h.toGenerated.zero,unmove,boundary,cayley,cayley,mark,
    Complex.conj_I,map_add,map_mul,map_one,Complex.conj_ofReal,Complex.conj_I]
  have h₁ : (r:ℂ) - -Complex.I ≠ 0 := by intro he; simpa using congrArg Complex.im he
  have h₂ : (0:ℂ) - (1 + (r:ℂ)* -Complex.I) ≠ 0 := by
    intro he; simpa using congrArg Complex.re he
  rw [← neg_div,div_eq_div_iff h₂ h₁]
  ring_nf
  simp [Complex.I_sq]

theorem pin_cont (h : Simple b) (hr : 0 < r) : ContinuousOn (pinned b r) (Ici 0) := by
  have hn (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : trace b t - conj (mark r) ≠ 0 := by
    intro he
    have hp := h.extends_tip.closed_upper h.cont ht
    rw [sub_eq_zero.mp he,Complex.conj_im] at hp
    simp [mark] at hp
    linarith
  exact ((h.toGenerated.path.sub continuousOn_const).div
    (h.toGenerated.path.sub continuousOn_const) hn).neg

theorem pin_disk (h : Simple b) (hr : 0 < r) (ht : 0 < t) :
    pinned b r t ∈ disk := (movement hr).back (h.interior _ ht)

theorem piece_properties (h : Simple b) (hr : 0 < r) (hm : Survives b (mark r)) (t : ℝ) :
    IsCompact (piece b r t) ∧ (piece b r t).Nonempty ∧ (0:ℂ) ∉ piece b r t ∧
    (∀ z ∈ piece b r t, ‖z‖ ≤ 1) := by
  refine ⟨(edge_compact r).union (isCompact_Icc.image_of_continuousOn
    ((pin_cont h hr).mono Icc_subset_Ici_self)),⟨_,Or.inl (mem_image_of_mem _
      (left_mem_Icc.mpr hr.le))⟩,?_,?_⟩
  · rintro (hz|⟨s,hs,he⟩)
    · simpa using edge_unit hz
    rcases hs.1.eq_or_lt with h₀|h₀
    · have hh := boundary_unit r
      rw [← h₀,pin_start h hr] at he
      simp [he] at hh
    have hl := (movement hr).right (h.interior _ h₀)
    rw [← pinned,he,move_zero] at hl
    exact h.extends_tip.avoids h.cont hm hs.1 hl.symm
  · rintro z (hz|⟨s,hs,rfl⟩)
    · exact (edge_unit hz).le
    rcases hs.1.eq_or_lt with h₀|h₀
    · rw [← h₀,pin_start h hr,boundary_unit]
    exact (mem_ball_zero_iff.mp (pin_disk h hr h₀)).le

def segment (h : Simple b) (hr : 0 < r) (hm : Survives b (mark r)) (t : ℝ) : Trace :=
  let H := piece_properties h hr hm t
  ⟨⟨⟨piece b r t,H.1⟩,H.2.1⟩,H.2.2⟩

theorem segment_eq (h : Simple b) (hr : 0 < r) (hm : Survives b (mark r)) (t : ℝ) :
    hull (segment h hr hm t) = piece b r t := rfl

theorem piece_mono (b : ℝ → ℝ) (r : ℝ) : Monotone (piece b r) :=
  fun _ _ h => union_subset_union (Subset.refl _) (image_mono (Icc_subset_Icc_right h))

theorem piece_open (h : Simple b) (hr : 0 < r) (ht : 0 ≤ t) :
    disk \ piece b r t = disk ∩ move r ⁻¹' surviving b t := by
  rw [h.cuts _ ht]
  have hm := movement hr
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    refine ⟨hz,hm.into hz,?_⟩
    rintro ⟨s,hs,he⟩
    exact hz' (.inr ⟨s,hs,by rw [pinned,he,hm.left hz]⟩)
  rintro ⟨hz,-,ha⟩
  refine ⟨hz,?_⟩
  have hlt := mem_ball_zero_iff.mp hz
  rintro (he|⟨s,hs,rfl⟩)
  · exact hlt.ne (edge_unit he)
  rcases hs.1.eq_or_lt with h₀|h₀
  · rw [← h₀,pin_start h hr,boundary_unit] at hlt
    exact hlt.false
  exact ha ⟨s,hs,(hm.right (h.interior _ h₀)).symm⟩

theorem matches_piece (h : Simple b) (hr : 0 < r) (hm : Survives b (mark r)) (ht : 0 ≤ t) :
    Matches b r t (segment h hr hm t) := by
  rw [Matches,slitComponent,segment_eq,piece_open h hr ht]
  have hu : IsPreconnected Geometry.upper := (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have he := (conformal h.cont ht).comp
    ((movement hr).restrict (show surviving b t ⊆ Geometry.upper from inter_subset_left))
  have heq : (unmove r ∘ inverse b t) '' Geometry.upper = disk ∩ move r ⁻¹' surviving b t :=
    Subset.antisymm he.back.image_subset fun z hz => ⟨_,he.into hz,he.left hz⟩
  have hc := hu.image _ he.inv.continuousOn
  rw [heq] at hc
  refine hc.connectedComponentIn ⟨center_mem,?_⟩
  change move r 0 ∈ surviving b t
  rw [move_zero]
  exact ⟨by simpa [Geometry.upper] using hr,hm.mem _⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Clearance.lean
/-! # An omitted point bounds the conformal radius from above -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

theorem log_sqrt_bound {x : ℝ} (hx : 0 < x) : 2 * (2 - log x) * x ≤ 4 * √x := by
  have hs := sqrt_pos_of_pos hx
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt hx.le] at hl
  have he : (√x)⁻¹ * x = √x := by
    rw [inv_mul_eq_div,div_eq_iff hs.ne',Real.mul_self_sqrt hx.le]
  nlinarith [mul_le_mul_of_nonneg_right hl hx.le]

theorem omitted_bound {K : Trace} {a : ℂ} (ha : a ∈ hull K) : cr K ≤ 4 * √‖a‖ := by
  have h₀ : 0 < ‖a‖ := norm_pos_iff.mpr (fun h => K.2.1 (h ▸ ha))
  apply csSup_le ⟨_,zero_size K⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨L,hL,he⟩ := holomorphic_log (hu.hol.sub (differentiableOn_const a))
    (fun z hz => sub_ne_zero.mpr (show u z ≠ a from fun h => hu.avoid _ hz (h.symm ▸ ha)))
  have hex (z) (hz : z ∈ disk) : Complex.exp (L z) = u z - a := he _ hz
  let v := fun z => Complex.I * (2 - L z)
  have hv : DifferentiableOn ℂ v disk :=
    (differentiableOn_const _).mul ((differentiableOn_const _).sub hL)
  have hv' (z) : (v z).im = 2 - (L z).re := by simp [v]
  have hm : MapsTo v disk Geometry.upper := by
    intro z hz
    have hh := Real.add_one_le_exp (L z).re
    rw [← Complex.norm_exp,hex z hz] at hh
    change 0 < (v z).im
    rw [hv']
    linarith [norm_sub_le (u z) a,mem_ball_zero_iff.mp (hu.into hz),K.2.2 _ ha]
  have hm₀ := isOpen_ball.mem_nhds center_mem
  have hd := (hL.differentiableAt hm₀).hasDerivAt
  have he' : Complex.exp ∘ L =ᶠ[𝓝 (0:ℂ)] fun z => u z - a :=
    Eventually.mono hm₀ fun _ hz => hex _ hz
  have hd' := (Complex.hasDerivAt_exp _).comp 0 hd
  have heq : deriv u 0 = Complex.exp (L 0) * deriv L 0 :=
    ((hu.hol.differentiableAt hm₀).hasDerivAt.sub_const a).unique
      (hd'.congr_of_eventuallyEq he'.symm)
  have hn : ‖Complex.exp (L 0)‖ = ‖a‖ := by rw [hex 0 center_mem,hu.center,zero_sub,norm_neg]
  have hlog : (L 0).re = log ‖a‖ := by rw [← hn,Complex.norm_exp,log_exp]
  have hle := disk_shrink hv hm
  rw [hv',hlog,show deriv v 0 = _ from ((hd.const_sub 2).const_mul Complex.I).deriv,
    norm_mul,Complex.norm_I,one_mul,norm_neg] at hle
  rw [heq,norm_mul,hn,mul_comm]
  exact (mul_le_mul_of_nonneg_right hle h₀.le).trans (log_sqrt_bound h₀)

end Thesis.TraceFlow

end
end

-- Source: Stage6/Marked.lean
/-! # Separation from the marked point for the entire closed trace -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Chordal
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {b : ℝ → ℝ} {r g : ℝ}

def closedSet (b : ℝ → ℝ) (r : ℝ) :=
  closure (⋃ n : ℕ, piece b r n)

structure Marked (b : ℝ → ℝ) (r : ℝ) : Prop where
  path : Simple b
  pos : 0 < r
  good : Survives b (mark r)
  lower : 0 < ⨅ n : ℕ, cr (segment path pos good n)

def Marked.cut (h : Marked b r) (n : ℕ) := segment h.path h.pos h.good n

theorem Marked.compact (h : Marked b r) :
    IsCompact (closedSet b r) ∧ (closedSet b r).Nonempty ∧ (0:ℂ) ∉ closedSet b r ∧
    (∀ z ∈ closedSet b r, ‖z‖ ≤ 1) := by
  have hb : (⋃ n : ℕ, piece b r n) ⊆ closedBall (0:ℂ) 1 := by
    intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact mem_closedBall_zero_iff.mpr ((h.cut n).2.2 _ hn)
  have ha : closedSet b r ⊆ closedBall (0:ℂ) 1 := closure_minimal hb isClosed_closedBall
  refine ⟨(isCompact_closedBall _ _).closure_of_subset hb,
    ((h.cut 0).1.nonempty.mono ((subset_iUnion (fun n : ℕ => piece b r n) 0).trans
      subset_closure)),?_,fun _ hz => mem_closedBall_zero_iff.mp (ha hz)⟩
  let R := ⨅ n : ℕ, cr (h.cut n)
  have hd : closedSet b r ⊆ {z : ℂ | R ≤ 4 * √‖z‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_const
      (continuous_const.mul (continuous_sqrt.comp continuous_norm)))
    intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    have hR : BddBelow (range (fun n => cr (h.cut n))) := by
      refine ⟨0,?_⟩
      rintro _ ⟨i,rfl⟩
      exact (cr_unit _).1
    exact (ciInf_le hR n).trans (omitted_bound (K := h.cut n) hn)
  intro he
  have hh : R ≤ 4 * √‖(0:ℂ)‖ := hd he
  simp at hh
  exact h.lower.not_ge hh

def Marked.full (h : Marked b r) : Trace :=
  ⟨⟨⟨closedSet b r,h.compact.1⟩,h.compact.2.1⟩,h.compact.2.2⟩

theorem Marked.included (h : Marked b r) (n : ℕ) : hull (h.cut n) ⊆ hull h.full :=
  (subset_iUnion (fun m : ℕ => piece b r m) n).trans subset_closure

omit [MeasurableSpace Ω] in
theorem infimum_eq (hr : 0 < r) (w : Ω) (hs : Simple (drive B g w))
    (hm : Survives (drive B g w) (mark r))
    (ho : Orbit g r (fun t => ((flow B g).chain r).point t w)) :
    (⨅ n : ℕ, cr (segment hs hr hm n)) = terminal r ((flow B g).chain r) w := by
  unfold terminal
  apply iInf_congr
  intro n
  let p := ((flow B g).chain r).point n w
  have ht := Nat.cast_nonneg (α := ℝ) n
  have ha : AtMark r p (G (drive B g w) n) :=
    ⟨differentiableAt_of_deriv_ne_zero (regular hs.cont ht (hm.mem n)),rfl,rfl,rfl⟩
  have hu : Uniformizes (segment hs hr hm n) (shifted g r p (G (drive B g w) n)) :=
    (matches_piece hs hr hm ht).uniformizes hs.cont hr ht
  rw [ho.ratio_eq hr ht]
  exact ha.ratio hr (ho.jac _ ht) hu

theorem marked_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∀ᵐ w ∂P, Marked (drive B g w) r := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,h⟩ := exists_version hB hg hg' hr
  filter_upwards [h.same,simple_ae h.driver.law hg hg',h.system.equation,
    h.system.positive hg hg' hr] with w hw hs ho hp
  rw [same_driver hw g]
  exact ⟨hs,hr,h.good w,(infimum_eq hr w hs (h.good w) ho).symm ▸ hp⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Closure.lean
/-! # Hausdorff convergence and the terminal conformal radius -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r : ℝ}

theorem Marked.monotone (h : Marked b r) : Monotone (fun n => hull (h.cut n)) :=
  fun _ _ hmn => piece_mono _ _ (Nat.cast_le.mpr hmn)

theorem Marked.complete (h : Marked b r) : Tendsto h.cut atTop (𝓝 h.full) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let P := fun S : Set ℂ => ∀ᶠ n in atTop, ∀ z ∈ S, ∃ w ∈ hull (h.cut n), dist z w ≤ ε/2
  have he : P (hull h.full) := by
    apply h.full.1.isCompact.induction_on (p := P)
    · simp [P]
    · exact fun _ _ hsub hh => hh.mono fun _ hn z hz => hn z (hsub hz)
    · intro U V hU hV
      filter_upwards [hU,hV] with n hn hn'
      exact fun z hz => hz.elim (hn z) (hn' z)
    intro z hz
    have hp : 0 < ε/4 := by positivity
    obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp (show z ∈ closedSet b r from hz) _ hp
    obtain ⟨m,hm⟩ := mem_iUnion.mp hw
    refine ⟨ball z (ε/4),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hp),?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    intro x hx
    exact ⟨w,h.monotone hn hm,by linarith [mem_ball.mp hx,dist_triangle x z w]⟩
  filter_upwards [he] with n hn
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change hausdorffDist (hull (h.cut n)) (hull h.full) ≤ ε/2
  exact hausdorffDist_le_of_mem_dist (half_pos hε).le
    (fun x hx => ⟨x,h.included n hx,by simpa using (half_pos hε).le⟩) hn

theorem Marked.radius (h : Marked b r) : cr h.full = ⨅ n : ℕ, cr (h.cut n) := by
  have hm : Antitone (fun n => cr (h.cut n)) := by
    intro m n hmn
    apply csSup_le ⟨_,zero_size _⟩
    rintro _ ⟨f,hf,rfl⟩
    exact adm_le (K := h.cut m) ⟨hf.hol,hf.center,hf.into,
      fun z hz hu => hf.avoid z hz (h.monotone hmn hu)⟩
  have hb : BddBelow (range (fun n => cr (h.cut n))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (cr_unit _).1
  exact tendsto_nhds_unique (cr_continuous.continuousAt.tendsto.comp h.complete)
    (tendsto_atTop_ciInf hm hb)

theorem Marked.cuts (h : Marked b r) (n : ℕ) : Matches b r n (h.cut n) :=
  matches_piece h.path h.pos h.good (Nat.cast_nonneg _)

theorem closed_eq (b : ℝ → ℝ) (r : ℝ) :
    closedSet b r = closure (edge r ∪ pinned b r '' Ici 0) := by
  unfold closedSet
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact (union_subset_union (Subset.refl _) (image_mono Icc_subset_Ici_self)) hn
  rintro (hz|⟨s,hs,rfl⟩)
  · exact mem_iUnion.mpr ⟨0,.inl hz⟩
  obtain ⟨n,hn⟩ := exists_nat_gt s
  exact mem_iUnion.mpr ⟨n,.inr ⟨s,⟨hs,hn.le⟩,rfl⟩⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Propagation.lean
/-! # Uniform disk bounds along a connected component -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {R s : ℝ} {w : ℂ} {U : Set ℂ}

/-- A local bound that stays strictly below one, independent of the map. -/
theorem disk_bound {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u (ball 0 R))
    (hu : MapsTo u (ball 0 R) disk) (hw : ‖w‖ < R/5)
    (hs : ‖u 0‖ ≤ s) (hs' : s < 1) :
    ‖u w‖ ≤ √((1+s)/2) := by
  have hr : 0 < R := by linarith [norm_nonneg w]
  have hw' : w ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  let f := fun z => u z * conj (u w)
  have hle (z : ℂ) : (f z).re ≤ ‖u z‖ := by
    apply (Complex.re_le_norm _).trans
    unfold f
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp (hu hw')).le
  have hm : 0 < 1-(f 0).re := by linarith [hle 0]
  have hf := hd.mul (differentiableOn_const (conj (u w)))
  have hh : MapsTo (fun z => f z - f 0) (ball 0 R) {z | z.re ≤ 1 - (f 0).re} := by
    intro z hz
    change (f z - f 0).re ≤ 1 - (f 0).re
    rw [Complex.sub_re]
    linarith [hle z,mem_ball_zero_iff.mp (hu hz)]
  have ha := Complex.borelCaratheodory_zero hm (hf.sub (differentiableOn_const _))
    hh hr hw' (sub_self _)
  have hb : (f w - f 0).re ≤ (1 - (f 0).re)/2 := by
    apply (Complex.re_le_norm _).trans (ha.trans ?_)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hm (show 0 < R-5*‖w‖ by linarith)]
  have he : (f w).re = ‖u w‖^2 := by
    unfold f
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [Complex.sub_re,he] at hb
  exact le_sqrt_of_sq_le (by linarith [hle 0])

def BoundedAt (f : ℕ → ℂ → ℂ) (z : ℂ) := ∃ s < 1, ∀ n, ‖f n z‖ ≤ s

theorem propagate {f : ℕ → ℂ → ℂ} {x y : ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (f n) U) (hu : ∀ n, MapsTo (f n) U disk)
    (hx : ball x R ⊆ U) (hy : dist y x < R/5) (hh : BoundedAt f x) : BoundedAt f y := by
  obtain ⟨s,hs,hs'⟩ := hh
  have hp : 0 ≤ s := (norm_nonneg _).trans (hs' 0)
  refine ⟨√((1+s)/2),by nlinarith [sq_sqrt (by positivity : 0 ≤ (1+s)/2)],fun n => ?_⟩
  have hm : MapsTo (fun z => z+x) (ball 0 R) U :=
    fun z hz => hx (by simpa [mem_ball,dist_eq_norm] using hz)
  have hh' := disk_bound ((hd n).comp (by fun_prop) hm) ((hu n).comp hm)
    (w := y-x) (by rwa [dist_eq_norm] at hy) (by simpa using hs' n) hs
  simpa using hh'

theorem bounded_component {f : ℕ → ℂ → ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : (0:ℂ) ∈ U)
    (hd : ∀ n, DifferentiableOn ℂ (f n) U) (hu : ∀ n, MapsTo (f n) U disk)
    (hz : ∀ n, f n 0 = 0) (hw : w ∈ U) : BoundedAt f w := by
  have he : BoundedAt f 0 ↔ BoundedAt f w := by
    refine hc.induction₂ (fun x y => BoundedAt f x ↔ BoundedAt f y) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) h₀ hw
    intro x hx
    obtain ⟨R,hR,hr⟩ := Metric.isOpen_iff.mp ho x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity : 0 < R/10))]
      with y hy
    have hl := mem_ball.mp hy
    have hh : ball y (R/2) ⊆ U := by
      intro z hz
      apply hr
      exact mem_ball.mpr (by linarith [mem_ball.mp hz,dist_triangle z y x])
    exact ⟨propagate hd hu hr (by linarith),propagate hd hu hh (by rw [dist_comm]; linarith)⟩
  exact he.mp ⟨0,one_pos,fun n => by simp [hz]⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Boundary.lean
/-! # Boundary neighborhoods for a trace that escapes to infinity -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {z : ℂ} {r x t : ℝ}

def Escapes (b : ℝ → ℝ) := Tendsto (fun t => ‖trace b t‖) atTop atTop

theorem reflected (hb : Continuous b) (ht : 0 ≤ t) (hz : z ∈ Domain b t) :
    conj z ∈ Domain b t := by
  have hs := solved hz hb
  apply (domain_iff hb ht).mpr
  refine ⟨fun s => conj (G b s z),by simp [G_zero],Complex.continuous_conj.comp_continuousOn hs.cont,
    fun s h => ?_,fun s h => ?_⟩
  · intro he
    apply hs.avoids s h
    simpa using congrArg (starRingEnd ℂ) he
  · have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hs.ode s h)
    change HasDerivWithinAt (fun v => conj (G b v z)) (conj (2 / (G b s z - b s))) (Ici s) s at hd
    simpa [map_ofNat] using hd

theorem outside (h : Simple b) (ht : 0 ≤ t) (hz : 0 ≤ z.im)
    (ha : z ∉ trace b '' Ici 0) : z ∈ Domain b t := by
  rcases hz.eq_or_lt with he|hi
  · have he' : (z.re:ℂ) = z := Complex.ext rfl he
    have hn : z.re ≠ 0 := by
      intro hx
      apply ha
      exact ⟨0,le_rfl,by rw [h.toGenerated.zero,← he',hx,Complex.ofReal_zero]⟩
    exact he' ▸ h.real _ hn t ht
  have hv : z ∈ surviving b t := by
    rw [h.cuts _ ht]
    exact ⟨hi,fun he => ha (image_mono Icc_subset_Ici_self he)⟩
  exact hv.2

theorem Escapes.near (he : Escapes b) (h : Simple b) (hx : x ≠ 0) :
    ∀ᶠ z in 𝓝 (x:ℂ), z ∉ trace b '' Ici 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (he.eventually (eventually_gt_atTop (‖(x:ℂ)‖+1)))
  have hc := isCompact_Icc.image_of_continuousOn
    (h.toGenerated.path.mono (show Icc (0:ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self))
  have hn : (x:ℂ) ∉ trace b '' Icc 0 T := by
    rintro ⟨s,hs,hs'⟩
    exact h.extends_tip.exits h.cont hs.1 (hs'.symm ▸ h.real _ hx s hs.1)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖(x:ℂ)‖))] with z hz hz'
  rintro ⟨s,hs,rfl⟩
  rcases le_total s T with hl|hl
  · exact hz ⟨s,⟨hs,hl⟩,rfl⟩
  exact (hT s hl).not_ge (le_of_lt hz')

theorem Escapes.collar (he : Escapes b) (h : Simple b)
    (hx : x ≠ 0) (hx' : x ≠ r) : Collar b r x := by
  have ha : (x-r)/x ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx') hx
  have hc : ContinuousAt (move r) (boundary x) := by
    unfold move
    exact continuousAt_const.add ((by fun_prop : ContinuousAt (fun z : ℂ =>
      (r:ℂ) * Complex.I * (1-z)) (boundary x)).div (by fun_prop) (boundary_den hx))
  have hp : ∀ᶠ z in 𝓝 (move r (boundary x)), z ∉ trace b '' Ici 0 := by
    rw [move_boundary r hx]
    exact he.near h ha
  have hp' : ∀ᶠ z in 𝓝 (conj (move r (boundary x))), z ∉ trace b '' Ici 0 := by
    rwa [move_boundary r hx,Complex.conj_ofReal,← move_boundary r hx]
  filter_upwards [hc.eventually hp,(Complex.continuous_conj.continuousAt.comp hc).eventually hp']
    with z hz hz' n
  have ht := Nat.cast_nonneg (α := ℝ) n
  rcases le_total 0 (move r z).im with hl|hl
  · exact outside h ht hl hz
  have hh := outside h ht (z := conj (move r z)) (by simpa using hl) hz'
  simpa using reflected h.cont ht hh

end Thesis.TraceFlow

end
end

-- Source: Stage6/Endpoint.lean
/-! # Parametrizing the chord followed by the real closing interval -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r t : ℝ}

theorem boundary_cont : Continuous boundary := by
  have hn (x : ℝ) : (x:ℂ) - conj Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  exact (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.sub continuous_const) hn

theorem Escapes.endpoint (he : Escapes b) (r : ℝ) :
    Tendsto (pinned b r) atTop (𝓝 (boundary 0)) := by
  have hh : Tendsto (fun t => ‖trace b t - conj (mark r)‖) atTop atTop := by
    refine tendsto_atTop.mpr fun x => ?_
    filter_upwards [he.eventually (eventually_ge_atTop (x + ‖conj (mark r)‖))] with t ht
    linarith [norm_le_norm_sub_add (trace b t) (conj (mark r))]
  have hz := (tendsto_const_nhds (x := ‖mark r - conj (mark r)‖)).div_atTop hh
  have h₀ : boundary 0 = -1 := by
    simp [boundary,cayley,Complex.I_ne_zero]
  rw [h₀,tendsto_iff_norm_sub_tendsto_zero]
  apply hz.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with t ht
  have hn := norm_pos_iff.mp ht
  rw [pinned,unmove,cayley,← norm_div]
  congr 1
  field_simp
  ring

def toTime (s : ℝ) := max 0 s / (1-s)

theorem toTime_pos (hs : t < 1) : 0 ≤ toTime t :=
  div_nonneg (le_max_left _ _) (sub_pos.mpr hs).le

theorem toTime_top : Tendsto toTime (𝓝[<] (1:ℝ)) atTop := by
  have hh : Tendsto (fun s => 1-s) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hd : Continuous (fun s : ℝ => 1-s) := by fun_prop
    refine ⟨by simpa using hd.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto,?_⟩
    exact Eventually.mono self_mem_nhdsWithin fun _ hs => sub_pos.mpr hs
  apply Filter.tendsto_atTop.mpr
  intro x
  filter_upwards [hh.inv_tendsto_nhdsGT_zero.eventually (eventually_ge_atTop (x+1)),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (one_pos : (0:ℝ) < 1))] with s hs hl hr
  change x+1 ≤ (1-s)⁻¹ at hs
  rw [toTime,max_eq_right (le_of_lt hr),le_div_iff₀ (sub_pos.mpr hl)]
  rw [← one_div,le_div_iff₀ (sub_pos.mpr hl)] at hs
  linarith

def joinPath (b : ℝ → ℝ) (r s : ℝ) : ℂ :=
  if s < 1 then pinned b r (toTime s) else boundary ((s-1)*r)

theorem join_cont (h : Marked b r) (he : Escapes b) : Continuous (joinPath b r) := by
  have hc : Continuous (fun s : ℝ => boundary ((s-1)*r)) :=
    boundary_cont.comp ((continuous_id.sub continuous_const).mul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro s
  rcases lt_trichotomy s 1 with hs|rfl|hs
  · have hu : ContinuousAt toTime s :=
      (continuousAt_const.max continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (sub_pos.mpr hs).ne'
    have hl : Tendsto toTime (𝓝 s) (𝓝[Ici 0] (toTime s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.mono (gt_mem_nhds hs) fun _ hv => toTime_pos hv⟩
    apply ContinuousAt.congr_of_eventuallyEq
      (show ContinuousAt (pinned b r ∘ toTime) s from
        ((pin_cont h.path h.pos _ (toTime_pos hs)).tendsto.comp hl))
    filter_upwards [gt_mem_nhds hs] with v hv
    exact ite_eq_left hv
  · rw [continuousAt_iff_continuous_left'_right']
    have h₁ : joinPath b r 1 = boundary 0 := by simp [joinPath]
    constructor
    · rw [ContinuousWithinAt,h₁]
      exact ((he.endpoint r).comp toTime_top).congr'
        (Eventually.mono self_mem_nhdsWithin fun _ hv => (ite_eq_left hv).symm)
    · apply hc.continuousWithinAt.congr
      · exact fun _ hv => ite_eq_right (not_lt.mpr (le_of_lt hv))
      · exact ite_eq_right (lt_irrefl _)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with v hv
  exact ite_eq_right (not_lt.mpr (le_of_lt hv))

end Thesis.TraceFlow

end
end

-- Source: Stage6/Loop.lean
/-! # A closed chordal loop with the prescribed image -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r : ℝ}

def walk (b : ℝ → ℝ) (r : ℝ) (s : unitInterval) := joinPath b r (2*(s:ℝ))

theorem walk_cont (h : Marked b r) (he : Escapes b) : Continuous (walk b r) :=
  (join_cont h he).comp (continuous_const.mul continuous_subtypeVal)

theorem walk_start (h : Marked b r) : walk b r 0 = boundary r := by
  change joinPath b r (2*0) = _
  simp [joinPath,toTime,pin_start h.path h.pos]

theorem walk_end (b : ℝ → ℝ) (r : ℝ) : walk b r 1 = boundary r := by
  change joinPath b r (2*1) = _
  norm_num [joinPath]

theorem walk_image (h : Marked b r) :
    range (walk b r) = edge r ∪ pinned b r '' Ici 0 := by
  have hr := h.pos
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    rw [walk,joinPath]
    split
    · rename_i hs
      exact .inr ⟨_,toTime_pos hs,rfl⟩
    rename_i hs
    exact .inl ⟨_,⟨mul_nonneg (sub_nonneg.mpr (le_of_not_gt hs)) hr.le,
      mul_le_of_le_one_left hr.le (by linarith [s.2.2])⟩,rfl⟩
  rintro (⟨x,hx,rfl⟩|⟨t,ht,rfl⟩)
  · have ha := div_nonneg hx.1 hr.le
    have hb := (div_le_one hr).mpr hx.2
    refine ⟨⟨(1+x/r)/2,by constructor <;> linarith⟩,?_⟩
    change joinPath b r (2*((1+x/r)/2)) = _
    rw [joinPath,ite_eq_right (by linarith : ¬ 2*((1+x/r)/2) < 1)]
    congr 1
    field_simp
    ring
  change 0 ≤ t at ht
  have hp : 0 < t+1 := by positivity
  have hl := div_nonneg ht hp.le
  have hu := (div_lt_one hp).mpr (lt_add_one t)
  refine ⟨⟨t/(t+1)/2,by constructor <;> linarith⟩,?_⟩
  change joinPath b r (2*(t/(t+1)/2)) = _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),joinPath,ite_eq_left hu,
    toTime,max_eq_right hl]
  congr 1
  rw [div_eq_iff (sub_pos.mpr hu).ne']
  field_simp
  ring

theorem walk_hull (h : Marked b r) (he : Escapes b) :
    range (walk b r) = hull h.full := by
  have hc := (isCompact_range (walk_cont h he)).isClosed
  change _ = closedSet b r
  rw [closed_eq,← walk_image h,hc.closure_eq]

def loop (h : Marked b r) (he : Escapes b) : Loop where
  path := walk b r
  continuous := walk_cont h he
  closed := (walk_start h).trans (walk_end _ _).symm
  trace := h.full
  image := walk_hull h he

end Thesis.TraceFlow

end
end

-- Source: Stage6/Arc.lean
/-! # Orientation and uniqueness of the passage along the closing interval -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r x y : ℝ}

theorem boundary_injective : Function.Injective boundary := by
  have hn (u : ℝ) : (u:ℂ) - conj Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  intro u v he
  have hh := (div_eq_div_iff (hn u) (hn v)).mp he
  have hv := congrArg Complex.im hh
  simp at hv
  linarith

theorem arc_formula (x y : ℝ) :
    (boundary y / boundary x).re = ((1+x*y)^2 - (y-x)^2)/((1+x*y)^2+(y-x)^2) ∧
    (boundary y / boundary x).im = 2*(1+x*y)*(y-x)/((1+x*y)^2+(y-x)^2) := by
  let p : ℝ := 1 + x*y
  let d : ℝ := y-x
  have hv : boundary y / boundary x =
      ((p:ℂ)+d*Complex.I)/((p:ℂ)-d*Complex.I) := by
    rw [boundary,boundary,cayley,cayley,Complex.conj_I,div_div_eq_mul_div,
      div_mul_eq_mul_div,div_div]
    congr 1 <;> apply Complex.ext <;> simp [p,d] <;> ring
  rw [hv,Complex.div_re,Complex.div_im,← add_div,← sub_div]
  simp [Complex.normSq_apply]
  change (p*p+-(d*d))/(p*p+d*d) = (p^2-d^2)/(p^2+d^2) ∧
    (d*p + p*d)/(p*p+d*d) = 2*p*d/(p^2+d^2)
  constructor <;> congr 1 <;> ring

theorem arc_pos (hr : r ≤ 1) (hx : x ∈ Ioo 0 r) (hy : y ∈ Icc 0 r) :
    0 < (boundary y / boundary x).re := by
  rw [(arc_formula _ _).1]
  have hh := mul_nonneg hx.1.le hy.1
  have hl : |y-x| < |1+x*y| := by
    rw [abs_of_pos (show 0 < 1+x*y by linarith),abs_lt]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  exact div_pos (sub_pos.mpr (sq_lt_sq.mpr hl))
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _))

theorem pin_ne (h : Marked b r) (hx : r ≠ x) {s : ℝ} (hs : 0 ≤ s) :
    pinned b r s ≠ boundary x := by
  rcases hs.eq_or_lt with rfl|hp
  · rw [pin_start h.path h.pos]
    exact mt (fun he => boundary_injective he) hx
  intro he
  have hh := mem_ball_zero_iff.mp (pin_disk h.path h.pos hp)
  rw [he,boundary_unit] at hh
  exact hh.false

theorem closing (h : Marked b r) (he : Escapes b) (hr : r ≤ 1) :
    ClosingArc r (loop h he) := by
  refine ⟨?_,?_⟩
  · intro x hx
    let a : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    have ha : walk b r a = boundary 0 := by
      change joinPath b r (2*(1/2)) = _
      norm_num [joinPath]
    refine ⟨a,1,a.2.2,?_,?_,?_,?_⟩
    · intro s hs
      have hh : (1:ℝ)/2 ≤ s.val := hs.1
      have hl : 0 ≤ 2*(s:ℝ)-1 := by linarith
      have hu : 2*(s:ℝ)-1 ≤ 1 := by linarith [s.2.2]
      change ‖walk b r s‖ = 1 ∧ 0 < (walk b r s / boundary x).re
      rw [walk,joinPath,ite_eq_right (by linarith : ¬ 2*(s:ℝ) < 1)]
      exact ⟨boundary_unit _,arc_pos hr hx
        ⟨mul_nonneg hl h.pos.le,mul_le_of_le_one_left h.pos.le hu⟩⟩
    · change (walk b r a / boundary x).im < 0
      rw [ha,(arc_formula _ _).2]
      simp only [mul_zero,add_zero,mul_one,zero_sub,neg_sq]
      exact div_neg_of_neg_of_pos (by linarith [hx.1]) (by positivity)
    · change 0 < (walk b r 1 / boundary x).im
      rw [walk_end,(arc_formula _ _).2]
      have hp := h.pos
      have hh := hx.1
      have hd := sub_pos.mpr hx.2
      positivity
    · intro s hs
      change walk b r s ≠ boundary x
      rcases hs with hs|hs
      · rcases hs.eq_or_lt with rfl|hs
        · rw [ha]; exact mt (fun he => boundary_injective he) hx.1.ne
        have hv : (s:ℝ) < 1/2 := hs
        have hs' : 2*(s:ℝ) < 1 := by linarith
        rw [walk,joinPath,ite_eq_left hs']
        exact pin_ne h hx.2.ne' (toTime_pos hs')
      have hh : s = 1 := le_antisymm s.2.2 hs
      rw [hh,walk_end]
      exact mt (fun he => boundary_injective he) hx.2.ne'
  · intro x hx
    have hn : x ∉ Icc 0 r := fun hu => hx.elim (fun h => h.not_ge hu.1) (fun h => h.not_ge hu.2)
    rw [← (loop h he).image]
    change boundary x ∉ range (walk b r)
    rw [walk_image h]
    rintro (⟨y,hy,hy'⟩|⟨s,hs,hs'⟩)
    · exact hn (boundary_injective hy' ▸ hy)
    exact pin_ne h (fun hx' => hn (by rw [← hx']; exact right_mem_Icc.mpr h.pos.le)) hs hs'

end Thesis.TraceFlow

end
end

-- Source: Stage6/Frontier.lean
/-! # A simple arc cannot trap the marked component inside the disk -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

/-- A nonvanishing map agreeing with the identity on the circle cannot fill it. -/
theorem no_filling {F : ℂ → ℂ} (hc : Continuous F) (h₀ : ∀ z, F z ≠ 0)
    (he : ∀ z : ℂ, ‖z‖ = 1 → F z = z) : False := by
  have hu : ContractibleSpace (univ : Set ℂ) :=
    (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace ⟨0,mem_univ _⟩
  have hs : IsSimplyConnected (univ : Set ℂ) := by unfold IsSimplyConnected; infer_instance
  obtain ⟨L,hL,hl⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ hc.continuousOn
    (by rintro ⟨z,-,hz⟩; exact h₀ z hz)
  have hL' := continuousOn_univ.mp hL
  let D := fun t : ℝ => L (Complex.exp (t * Complex.I)) - t*Complex.I - L 1
  have hd : Continuous (fun t => (D t).im) := by unfold D; fun_prop
  have hd₀ : (D 0).im = 0 := by simp [D]
  have hd₁ : (D (2*π)).im = -(2*π) := by simp [D,Complex.exp_two_pi_mul_I]
  obtain ⟨t,-,ht⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 2*π by positivity)
    hd.continuousOn (show -π ∈ Icc _ _ from by rw [hd₁,hd₀]; constructor <;> linarith [pi_pos])
  have hh (w : ℂ) (hw : ‖w‖ = 1) : Complex.exp (L w) = w := (hl (mem_univ w)).trans (he _ hw)
  have h : Complex.exp (D t) = 1 := by
    unfold D
    rw [Complex.exp_sub,Complex.exp_sub,hh _ (Complex.norm_exp_ofReal_mul_I _),hh _ norm_one,
      div_self (Complex.exp_ne_zero _),div_one]
  change (D t).im = -π at ht
  have hr := congrArg Complex.re h
  rw [Complex.exp_re,ht,cos_neg,cos_pi,Complex.one_re] at hr
  linarith [Real.exp_pos (D t).re]

theorem arc_extension {p : unitInterval → ℂ} (hp : Continuous p) (hi : Function.Injective p)
    (hn : ∀ s, p s ≠ 0) (h₁ : (1:ℂ) ∉ range p) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, f z ≠ 0) ∧ f 1 = 1 ∧ ∀ s, f (p s) = p s := by
  obtain ⟨u,hu⟩ := ContinuousMap.exists_extension' (hp.isClosedEmbedding hi)
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(unitInterval,ℝ))
  let v := fun z => (⟨max 0 (min (u z) 1),
    le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩ : unitInterval)
  have hv : Continuous v := Continuous.subtype_mk (by fun_prop) _
  have he (s) : v (p s) = s := by
    have hh : u (p s) = (s:ℝ) := congrFun hu s
    exact Subtype.ext ((congrArg (fun x => max 0 (min x 1)) hh).trans
      (by simp [min_eq_left s.2.2,max_eq_right s.2.1]))
  obtain ⟨w,hw,hw',-⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_range hp).isClosed isClosed_singleton (disjoint_singleton_right.mpr h₁)
  let f := fun z => p (v z) / Complex.exp ((w z:ℂ) * Complex.log (p (v 1)))
  refine ⟨f,(hp.comp hv).div (by fun_prop) (fun _ => Complex.exp_ne_zero _),
    fun z => div_ne_zero (hn _) (Complex.exp_ne_zero _),?_,?_⟩
  · have h : w 1 = 1 := hw' (mem_singleton _)
    simp [f,h,Complex.exp_log (hn _),(hn _)]
  · intro s
    have h : w (p s) = 0 := hw (mem_range_self _)
    simp [f,h,he s]

theorem exposed {p : unitInterval → ℂ} (hp : Continuous p) (hi : Function.Injective p)
    (hn : ∀ s, p s ≠ 0) (h₁ : (1:ℂ) ∉ range p) :
    ∃ z : ℂ, z ∈ closure (connectedComponentIn (disk \ range p) 0) ∧
      ‖z‖ = 1 ∧ z ≠ 1 ∧ z ∉ range p := by
  classical
  let U := connectedComponentIn (disk \ range p) (0:ℂ)
  have ho : IsOpen U := (isOpen_ball.sdiff (isCompact_range hp).isClosed).connectedComponentIn
  have hz : (0:ℂ) ∈ U := mem_connectedComponentIn ⟨center_mem,by rintro ⟨s,hs⟩; exact hn s hs⟩
  have hsub : U ⊆ disk \ range p := connectedComponentIn_subset _ _
  have hd : U ⊆ disk := hsub.trans sdiff_subset
  obtain ⟨f,hf,hf₀,hf₁,hfp⟩ := arc_extension hp hi hn h₁
  by_contra hh
  have hfr : ∀ z ∈ frontier U, f z = id z := by
    rw [ho.frontier_eq]
    rintro z ⟨ha,ha'⟩
    by_cases h : z ∈ range p
    · obtain ⟨s,rfl⟩ := h
      exact hfp s
    by_cases h' : z = 1
    · subst z; exact hf₁
    have hl := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall (closure_mono hd ha))
    rcases hl.eq_or_lt with hle|hlt
    · exact (hh ⟨z,ha,hle,h',h⟩).elim
    have hc : IsPreconnected (insert z U) := isPreconnected_connectedComponentIn.subset_closure
      (subset_insert _ _) (insert_subset ha subset_closure)
    exact (ha' (hc.subset_connectedComponentIn (F := disk \ range p) (mem_insert_of_mem z hz)
      (insert_subset ⟨mem_ball_zero_iff.mpr hlt,h⟩ hsub) (mem_insert _ _))).elim
  apply no_filling (hf.piecewise hfr continuous_id)
  · intro z
    by_cases hh' : z ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hh']; exact hf₀ z
    rw [piecewise_eq_of_notMem _ _ _ hh']
    exact fun h => hh' ((show z = 0 from h).symm ▸ hz)
  · intro z hnorm
    have hout : z ∉ U := fun h => (mem_ball_zero_iff.mp (hd h)).ne hnorm
    exact piecewise_eq_of_notMem _ _ _ hout

end Thesis.TraceFlow

end
end

-- Source: Stage6/Chord.lean
/-! # An exposed nonendpoint on the boundary of the marked component -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r : ℝ}

theorem boundary_ne (x : ℝ) : boundary x ≠ 1 := by
  have hh : (x:ℂ) - conj Complex.I ≠ 0 := by intro h; simpa using congrArg Complex.im h
  intro he
  have hn := (div_eq_one_iff_eq hh).mp he
  have h := congrArg Complex.im hn
  norm_num at h

theorem boundary_point {z : ℂ} (hu : ‖z‖ = 1) (hn : z ≠ 1) : ∃ x, boundary x = z := by
  have hd : 1-z ≠ 0 := sub_ne_zero.mpr hn.symm
  have him : (original z).im = 0 := by
    rw [original,Complex.div_im,← sub_div]
    have hh : z.re*z.re + z.im*z.im = 1 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_pow]
    apply div_eq_zero_iff.mpr
    left
    simp
    nlinarith
  refine ⟨(original z).re,?_⟩
  have he : ((original z).re:ℂ) = original z := Complex.ext rfl him.symm
  have hh : original z - conj Complex.I ≠ 0 := by
    intro h
    have hv := congrArg Complex.im h
    simp [him] at hv
  rw [boundary,he,cayley,div_eq_iff hh,Complex.conj_I,original]
  field_simp
  ring_nf

def chord (b : ℝ → ℝ) (r : ℝ) (s : unitInterval) := joinPath b r s

theorem chord_end (b : ℝ → ℝ) (r : ℝ) : chord b r 1 = boundary 0 := by
  change joinPath b r 1 = _
  simp [joinPath]

theorem chord_start (h : Marked b r) : chord b r 0 = boundary r := by
  change joinPath b r 0 = _
  simp [joinPath,toTime,pin_start h.path h.pos]

theorem chord_middle (h : Marked b r) (s : unitInterval) (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) < 1) :
    chord b r s ∈ disk := by
  rw [chord,joinPath,ite_eq_left hs']
  exact pin_disk h.path h.pos (div_pos (lt_max_of_lt_right hs) (sub_pos.mpr hs'))

theorem chord_injective (h : Marked b r) : Function.Injective (chord b r) := by
  have aux (s t : unitInterval) (hst : s < t) : chord b r s ≠ chord b r t := by
    have hl : (s:ℝ) < (t:ℝ) := hst
    have hs := hl.trans_le t.2.2
    rcases t.2.2.eq_or_lt with ht|ht
    · have ht' : t = 1 := Subtype.ext ht
      rw [ht',chord_end,chord,joinPath,ite_eq_left hs]
      exact pin_ne h h.pos.ne' (toTime_pos hs)
    rcases s.2.1.eq_or_lt with hs₀|hs₀
    · have hs' : s = 0 := Subtype.ext hs₀.symm
      rw [hs',chord_start h]
      intro he
      have hh := mem_ball_zero_iff.mp (chord_middle h t (s.2.1.trans_lt hl) ht)
      rw [← he,boundary_unit] at hh
      exact hh.false
    have ht₀ := hs₀.trans hl
    have ha : 0 < toTime s := div_pos (lt_max_of_lt_right hs₀) (sub_pos.mpr hs)
    have hb : 0 < toTime t := div_pos (lt_max_of_lt_right ht₀) (sub_pos.mpr ht)
    have hu : toTime s < toTime t := by
      rw [toTime,toTime,max_eq_right hs₀.le,max_eq_right ht₀.le,
        div_lt_div_iff₀ (sub_pos.mpr hs) (sub_pos.mpr ht)]
      nlinarith
    intro he
    rw [chord,chord,joinPath,joinPath,ite_eq_left hs,ite_eq_left ht,pinned,pinned] at he
    have hi := (movement h.pos).right.injOn (h.path.interior _ ha) (h.path.interior _ hb) he
    exact hu.ne (h.path.injective ha.le hb.le hi)
  intro s t he
  exact le_antisymm (le_of_not_gt fun h => aux _ _ h he.symm)
    (le_of_not_gt fun h => aux _ _ h he)

theorem chord_image (b : ℝ → ℝ) (r : ℝ) :
    range (chord b r) = insert (boundary 0) (pinned b r '' Ici 0) := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    rcases s.2.2.eq_or_lt with hs|hs
    · exact .inl ((congrArg _ (show s = 1 from Subtype.ext hs)).trans (chord_end b r))
    exact .inr ⟨_,toTime_pos hs,(ite_eq_left hs).symm⟩
  rintro (rfl|⟨s,hs,rfl⟩)
  · exact ⟨1,chord_end b r⟩
  change 0 ≤ s at hs
  have ha := div_nonneg hs (by positivity : (0:ℝ) ≤ s+1)
  have hh := (div_lt_one (by positivity : 0 < s+1)).mpr (lt_add_one s)
  refine ⟨⟨s/(s+1),ha,hh.le⟩,?_⟩
  change joinPath b r (s/(s+1)) = _
  rw [joinPath,ite_eq_left hh,toTime,max_eq_right ha]
  congr 1
  rw [div_eq_iff (sub_pos.mpr hh).ne']
  field_simp
  ring

theorem touches (h : Marked b r) (he : Escapes b) :
    ∃ x : ℝ, x ≠ 0 ∧ x ≠ r ∧ boundary x ∈ closure (slitComponent h.full) := by
  have hp : Continuous (chord b r) := (join_cont h he).comp continuous_subtypeVal
  have ha : hull h.full = edge r ∪ pinned b r '' Ici 0 := (walk_hull h he).symm.trans (walk_image h)
  have hn (s) : chord b r s ≠ 0 := by
    intro hz
    apply h.full.2.1
    change (0:ℂ) ∈ hull h.full
    have hv := mem_range_self (f := chord b r) s
    rw [chord_image,hz] at hv
    rw [ha]
    rcases hv with hx|hx
    · exact .inl (hx.symm ▸ mem_image_of_mem boundary (left_mem_Icc.mpr h.pos.le))
    exact .inr hx
  have h₁ : (1:ℂ) ∉ range (chord b r) := by
    rintro ⟨s,hs⟩
    rcases s.2.1.eq_or_lt with h₀|h₀
    · rw [show s = 0 from Subtype.ext h₀.symm,chord_start h] at hs
      exact boundary_ne _ hs
    rcases s.2.2.eq_or_lt with h₂|h₂
    · rw [show s = 1 from Subtype.ext h₂,chord_end] at hs
      exact boundary_ne _ hs
    have hl := mem_ball_zero_iff.mp (chord_middle h s h₀ h₂)
    simp [hs] at hl
  obtain ⟨z,hz,hz',hz'',hz₀⟩ := exposed hp (chord_injective h) hn h₁
  obtain ⟨x,rfl⟩ := boundary_point hz' hz''
  refine ⟨x,fun hx => hz₀ ⟨1,(chord_end _ _).trans (congrArg boundary hx.symm)⟩,
    fun hx => hz₀ ⟨0,(chord_start h).trans (congrArg boundary hx.symm)⟩,?_⟩
  have hd : disk \ hull h.full = disk \ range (chord b r) := by
    rw [ha,chord_image]
    ext z
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · rintro (hh|hh)
      · exact hz.2 (.inl (hh.symm ▸ mem_image_of_mem boundary (left_mem_Icc.mpr h.pos.le)))
      exact hz.2 (.inr hh)
    · rintro (hh|hh)
      · exact (mem_ball_zero_iff.mp hz.1).ne (edge_unit hh)
      exact hz.2 (.inr hh)
  rwa [slitComponent,hd]

end Thesis.TraceFlow

end
end

-- Source: Stage6/Access.lean
/-! # Access to the boundary by admissible analytic disks -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {b : ℝ → ℝ} {r : ℝ} {z : ℂ}

theorem Marked.charts (h : Marked b r) (n : ℕ) :
    ∃ f g, Bihol f g (slitComponent (h.cut n)) disk ∧ f 0 = 0 := by
  have hm := (movement h.pos).restrict (show surviving b n ⊆ Geometry.upper from inter_subset_left)
  rw [← h.cuts n] at hm
  have hc := (conformal h.path.cont (Nat.cast_nonneg _)).comp hm
  have hp := hc.into (center_in (h.cut n))
  exact ⟨_,_,(disk_chart hp).symm.comp hc,cayley_center _⟩

theorem Marked.reach (h : Marked b r) (hz : z ∈ slitComponent h.full) :
    ∃ u, Admissible h.full u ∧ ∃ v ∈ disk, u v = z := by
  choose f g hf h₀ using h.charts
  have hs (n) : slitComponent h.full ⊆ slitComponent (h.cut n) :=
    connectedComponentIn_mono _ (sdiff_subset_sdiff (Subset.refl _) (h.included n))
  obtain ⟨a,ha,hb⟩ := bounded_component (slit_open h.full) isPreconnected_connectedComponentIn
    (center_in h.full) (fun n => (hf n).hol.mono (hs n))
    (fun n => (hf n).into.mono_left (hs n)) h₀ hz
  obtain ⟨s,hs₁,hs₂⟩ := exists_between ha
  have hs₀ := (norm_nonneg _).trans_lt ((hb 0).trans_lt hs₁)
  obtain ⟨d,hd,hd'⟩ := gap_at_origin h.full
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h.complete _ (show 0 < clearance d s from exp_pos _)).exists
  have had : Admissible (h.cut n) (g n) := by
    have hm := ((hf n).back).mono_right (connectedComponentIn_subset _ _)
    exact ⟨(hf n).inv,by simpa [h₀ n] using (hf n).left (center_in _),
      fun _ hv => (hm hv).1,fun _ hv => (hm hv).2⟩
  have hg := shrink had hd (fun w hw => (by linarith [hd' _ (h.included n hw)]))
    ⟨hs₀,hs₂⟩ ((dist_comm _ _).trans_lt hn)
  refine ⟨_,hg,f n z / (s:ℂ),mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs₀,div_lt_one hs₀]
    exact (hb n).trans_lt hs₁
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hs₀.ne')]
    exact (hf n).left (hs n hz)

theorem Marked.access (h : Marked b r) (hz : z ∈ closure (slitComponent h.full)) :
    Access h.full z := by
  intro δ hδ
  obtain ⟨x,hx,hx'⟩ := Metric.mem_closure_iff.mp hz δ hδ
  obtain ⟨u,hu,v,hv,rfl⟩ := h.reach hx
  exact ⟨u,hu,v,hv,(dist_comm _ _).trans_lt hx'⟩

theorem Marked.sides (h : Marked b r) (he : Escapes b) :
    Encloses r h.full ∨ Exterior r h.full := by
  obtain ⟨x,h₀,h₁,hx⟩ := touches h he
  rcases h₀.lt_or_gt with hl|hl
  · exact .inr ⟨x,.inl hl,h.access hx⟩
  rcases h₁.lt_or_gt with hu|hu
  · exact .inl ⟨x,⟨hl,hu⟩,h.access hx⟩
  exact .inr ⟨x,.inr hu,h.access hx⟩

theorem Marked.slits (h : Marked b r) (he : Escapes b) : Slits b r h.full h.cut :=
  ⟨h.cuts,h.included,h.complete,h.sides he,fun _ hx hx' => he.collar h.path hx hx'⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Measurable.lean
/-! # Measurability of the closed set in the Hausdorff metric -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g r : ℝ}

theorem by_distance {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : Ω → X} {u : Ω → Y}
    (hf : Measurable f) (hu : ∀ w v, dist (u w) (u v) ≤ dist (f w) (f v)) :
    Measurable u := by
  choose V hV using fun x : range f => x.2
  have hl : LipschitzWith 1 (u ∘ V) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    change _ ≤ dist x.val y.val
    rw [← hV x,← hV y]
    exact hu _ _
  have he : u = (u ∘ V) ∘ rangeFactorization f := by
    funext w
    apply dist_le_zero.mp
    exact (hu w _).trans (by rw [hV]; exact (dist_self _).le)
  rw [he]
  exact hl.continuous.measurable.comp hf.rangeFactorization

theorem pinned_measurable (h : Driver P B) (hs : ∀ w, Simple (drive B g w))
    {s : ℝ} (ht : 0 ≤ s) (r : ℝ) :
    Measurable (fun w => pinned (drive B g w) r s) := by
  have he := eval_measurable h hs ht
  exact ((he.sub measurable_const).div (he.sub measurable_const)).neg

theorem cut_measurable (h : Driver P B) (hs : ∀ w, Marked (drive B g w) r) (n : ℕ) :
    Measurable (fun w => (hs w).cut n) := by
  let I := Icc 0 (n:ℝ)
  let f : Ω → C(I,ℂ) := fun w => ⟨fun s => pinned (drive B g w) r s,
    ((pin_cont (hs w).path (hs w).pos).mono Icc_subset_Ici_self).domRestrict⟩
  have hf : Measurable f := ContinuousMap.measurable_iff_eval.mpr
    fun s => pinned_measurable h (fun w => (hs w).path) s.2.1 _
  have hle (w v) : ∀ z ∈ hull ((hs w).cut n), ∃ u ∈ hull ((hs v).cut n),
      dist z u ≤ dist (f w) (f v) := by
    rintro z (he|⟨s,ht,rfl⟩)
    · exact ⟨z,.inl he,by rw [dist_self]; exact dist_nonneg⟩
    exact ⟨_,.inr ⟨s,ht,rfl⟩,ContinuousMap.dist_apply_le_dist (f := f w) (g := f v) ⟨s,ht⟩⟩
  refine by_distance hf (fun w v => ?_)
  change hausdorffDist (hull ((hs w).cut n)) (hull ((hs v).cut n)) ≤ _
  exact hausdorffDist_le_of_mem_dist dist_nonneg (hle w v) (by rw [dist_comm (f w)]; exact hle v w)

theorem full_measurable (h : Driver P B) (hs : ∀ w, Marked (drive B g w) r) :
    Measurable (fun w => (hs w).full) :=
  measurable_of_tendsto_metrizable (cut_measurable h hs)
    (tendsto_pi_nhds.mpr fun w => (hs w).complete)

end Thesis.TraceFlow

end
end

-- Source: Stage6/Radius.lean
/-! # Conditional law of the geometric radius of the constructed trace -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Chordal Thesis.Sampling Thesis.Angle Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g r : ℝ}

def Sample (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g r : ℝ) (K : Ω → Trace) : Prop :=
  Measurable K ∧ ∀ᵐ w ∂P, Marked (drive B g w) r ∧
    hull (K w) = closedSet (drive B g w) r ∧
    Rad (K w) / 2 = terminal r ((flow B g).chain r) w

theorem disk_sample (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∃ K, Sample P B g r K := by
  obtain ⟨C,hc,he,hh⟩ := nice_version hB g (F := fun b => Marked b r) (marked_ae hB hg hg' hr)
  have hv : Version P B g r C := ⟨hc,he,fun w => (hh w).good⟩
  refine ⟨fun w => (hh w).full,full_measurable hc hh,?_⟩
  filter_upwards [he,hv.points,hv.system.equation] with w hw hp ho
  rw [same_driver hw g]
  refine ⟨hh w,rfl,?_⟩
  rw [factor_two,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),(hh w).radius,
    show (⨅ n : ℕ, cr ((hh w).cut n)) = _ from infimum_eq hr w (hh w).path (hh w).good ho]
  simp only [terminal,hp]

def sideLaw (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g : ℝ) (K : ℝ → Ω → Trace) (r : ℝ) :=
  (ProbabilityTheory.cond P (left g ((flow B g).chain r))).map (fun w => Rad (K r w) / 2)

theorem Sample.law {K : ℝ → Ω → Trace} (h : Sample P B g r (K r)) :
    sideLaw P B g K r = family P g (flow B g).chain r := by
  apply Measure.map_congr
  exact (h.2.mono fun _ hw => hw.2.2).filter_mono
    (cond_absolutelyContinuous (s := left g ((flow B g).chain r)) (μ := P)).ae_le

/-- The conditioning event here is the terminal side of the mark. -/
theorem trace_radius (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∃ K, (∀ r > 0, Sample P B g r (K r)) ∧
    ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1) ∧
      Weak (sideLaw P B g K) ρ ∧ ∀ a : ℝ,
      (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta g a - 2)) ∂ρ) =
        if g / 2 < a ∧ a < Q g + 2/g then
          ENNReal.ofReal (Real.Gamma (2*a/g-1) * Real.Gamma (8/g^2+1-2*a/g) /
            Real.Gamma (8/g^2-1))
        else ∞ := by
  classical
  have he (r : ℝ) : ∃ K, 0 < r → Sample P B g r K := by
    by_cases hr : 0 < r
    · obtain ⟨K,hK⟩ := disk_sample hB hg hg' hr
      exact ⟨K,fun _ => hK⟩
    obtain ⟨K,-⟩ := disk_sample hB hg hg' one_pos
    exact ⟨K,fun h => (hr h).elim⟩
  choose K hK using he
  refine ⟨K,hK,?_⟩
  have hw (ρ) : Weak (sideLaw P B g K) ρ ↔ Weak (family P g (flow B g).chain) ρ := by
    have heq (f : ℝ → ℝ) : (fun r => ∫ x, f x ∂sideLaw P B g K r) =ᶠ[𝓝[>] (0:ℝ)]
        fun r => ∫ x, f x ∂family P g (flow B g).chain r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [(hK r hr).law]
    exact ⟨fun h f hf => (h f hf).congr' (heq f),fun h f hf => (h f hf).congr' (heq f).symm⟩
  simp_rw [hw]
  exact brownian_radius hB hg hg'

end Thesis.TraceFlow

end
end

-- Source: Stage6/RandomLoop.lean
/-! # Measurability of the winding and size events for the constructed loops -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g r : ℝ}

def curve (l : Loop) : C(unitInterval,ℂ) := ⟨l.path,l.continuous⟩

theorem winding_measurable {c : Ω → Loop} (hc : Measurable (fun w => curve (c w))) :
    MeasurableSet (winds c) := by
  let U : Set C(unitInterval,ℂ) := ⋃ l : Loop, ⋃ δ > (0:ℝ),
    ⋃ (_ : ∀ d, Near l d δ → Winds d), ball (curve l) δ
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have he : winds c = (fun w => curve (c w)) ⁻¹' U := by
    ext w
    simp only [winds,mem_ofPred_eq,mem_preimage,U,mem_iUnion,mem_ball]
    constructor
    · intro hw
      obtain ⟨δ,hδ,ha⟩ := stable_winding (c w)
      exact ⟨c w,δ,hδ,fun d hd => (ha d hd).mpr hw,by simpa using hδ⟩
    rintro ⟨l,δ,-,hh,hd⟩
    rw [dist_comm] at hd
    exact hh _ ⟨Homeomorph.refl _,rfl,rfl,fun t =>
      (ContinuousMap.dist_apply_le_dist t).trans_lt hd⟩
  rw [he]
  exact ho.measurableSet.preimage hc

theorem large_measurable {c : Ω → Loop} (hc : Measurable (fun w => curve (c w))) :
    MeasurableSet (large c) := by
  let U : Set C(unitInterval,ℂ) := ⋃ t : unitInterval, {u | ‖1-u t‖ < 2*‖1+u t‖}
  have ho : IsOpen U := by
    apply isOpen_iUnion
    intro t
    have he : Continuous (fun u : C(unitInterval,ℂ) => u t) := by fun_prop
    exact isOpen_lt (continuous_const.sub he).norm (continuous_const.mul (continuous_const.add he).norm)
  have he : large c = (fun w => curve (c w)) ⁻¹' U := by
    ext w
    simp [large,Large,U,curve]
  rw [he]
  exact ho.measurableSet.preimage hc

theorem loop_measurable (h : Driver P B) (hm : ∀ w, Marked (drive B g w) r)
    (he : ∀ w, Escapes (drive B g w)) :
    RandomLoop (fun w => loop (hm w) (he w)) := by
  have hu : Measurable (fun w => curve (loop (hm w) (he w))) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w => walk (drive B g w) r t)
    by_cases ht : 2*(t:ℝ) < 1
    · simp only [walk,joinPath,ite_eq_left ht]
      exact pinned_measurable h (fun w => (hm w).path) (toTime_pos ht) _
    simp only [walk,joinPath,ite_eq_right ht]
    exact measurable_const
  exact ⟨full_measurable h hm,winding_measurable hu,large_measurable hu⟩

end Thesis.TraceFlow

end
end

-- Source: Stage6/Proposition.lean
/-! # Revised Proposition 1.1.5 with ordinary trace data constructed -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry Thesis.Chordal Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

variable {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g κ r : ℝ}

/-- The chosen version agrees with the explicit parametrization at every time. -/
def ClosedSample (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g r : ℝ) (c : Ω → Loop) :=
  TraceData P B g r c ∧ ∀ᵐ w ∂P, (c w).path = walk (drive B g w) r

theorem close_sample (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (he : ∀ᵐ w ∂P, Escapes (drive B g w)) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ c, ClosedSample P B g r c := by
  obtain ⟨C,hc,hw,h⟩ := nice_version hB g (F := fun b => Marked b r ∧ Escapes b)
    ((marked_ae hB hg hg' hr.1).and he)
  let c := fun w => loop (h w).1 (h w).2
  refine ⟨c,⟨loop_measurable hc (fun w => (h w).1) (fun w => (h w).2),
    Eventually.of_forall fun w => closing (h w).1 (h w).2 hr.2,?_⟩,?_⟩
  · filter_upwards [hw] with w hh
    rw [same_driver hh g]
    exact ⟨_,(h w).1.slits (h w).2⟩
  filter_upwards [hw] with w hh
  rw [same_driver hh g]
  rfl

theorem closed_samples (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (he : ∀ᵐ w ∂P, Escapes (drive B g w)) :
    ∃ c : ℝ → Ω → Loop, ∀ r ∈ Ioc (0:ℝ) 1, ClosedSample P B g r (c r) := by
  classical
  have h (r : ℝ) : ∃ c, r ∈ Ioc (0:ℝ) 1 → ClosedSample P B g r c := by
    by_cases hr : r ∈ Ioc (0:ℝ) 1
    · obtain ⟨c,hc⟩ := close_sample hB hg hg' he hr
      exact ⟨c,fun _ => hc⟩
    obtain ⟨c,-⟩ := close_sample hB hg hg' he (right_mem_Ioc.mpr one_pos)
    exact ⟨c,fun h' => (hr h').elim⟩
  choose c hc using h
  exact ⟨c,hc⟩

theorem winding_eq {c : Ω → Loop} (hB : IsBrownianReal B P) (hg : 0 < g)
    (hg' : g < 2) (hr : 0 < r) (h : ClosedSample P B g r c) :
    winds c =ᵐ[P] left g ((flow B g).chain r) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc⟩ := exists_version hB hg hg' hr
  exact ((h.1.chordal hc hr).side hg hg' hr).trans hc.left_eq.symm

/-- Only transience and the limiting bubble input remain here. The closed
samples and the side identification are conclusions. -/
theorem proposition_1_1_5 (Ξ : Type*) [MeasurableSpace Ξ]
    (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4)
    (he : ∀ᵐ w ∂P, Escapes (drive B (√κ) w)) :
    ∃ c : ℝ → Ω → Loop, (∀ r ∈ Ioc (0:ℝ) 1, ClosedSample P B (√κ) r (c r) ∧
      winds (c r) =ᵐ[P] left (√κ) ((flow B (√κ)).chain r)) ∧
    ∀ (ν : Measure Ξ) [IsFiniteMeasure ν] (l : Ξ → Loop), RandomLoop l →
      Coalesces (√κ) P c ν l → ∀ α : ℝ,
      (∫⁻ w, ENNReal.ofReal ((Rad (l w).trace / 2) ^ (2 * delta (√κ) α - 2))
        ∂(ProbabilityTheory.cond ν (winds l))) =
        if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
          ENNReal.ofReal (Real.Gamma (2*α/√κ - 1) * Real.Gamma (8/κ+1-2*α/√κ) /
            Real.Gamma (8/κ-1))
        else ∞ := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨c,hc⟩ := closed_samples hB hg hg' he
  refine ⟨c,fun r hr => ⟨hc r hr,winding_eq hB hg hg' hr.1 (hc r hr)⟩,fun ν _ l hl h α => ?_⟩
  apply LoewnerFlow.proposition_1_1_5 hB hk hk' _ hl h α
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with r hr hr'
  exact (hc r ⟨hr,le_of_lt hr'⟩).1

end Thesis.TraceFlow

end
end

-- Source: Stage6/Vertical.lean
/-! # Exact tip and trace for the vertical slit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory ProbabilityTheory Thesis.LoewnerFlow Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.TraceFlow

theorem vertical_tip {t y : ℝ} (ht : 0 ≤ t) (hy : 0 < y) :
    tipAt (fun _ => 0) t y = pole (√(y^2+4*t)) := by
  let u := fun s => pole (√(y^2+4*(t-s)))
  have hp (s) (hs : s ≤ t) : 0 < y^2+4*(t-s) := by
    have := sub_nonneg.mpr hs
    positivity
  have he : Solution (fun _ => 0) (u 0) t u := by
    refine ⟨rfl,by unfold u pole; fun_prop,?_,?_⟩
    · intro s hs
      simp [u,pole,Complex.I_ne_zero,(sqrt_pos_of_pos (hp _ hs.2)).ne']
    intro s hs
    have ha := hp s hs.2.le
    have hd := ((((hasDerivAt_id' s).const_sub t).const_mul 4).const_add
      (y^2)).sqrt ha.ne'
    apply HasDerivAt.hasDerivWithinAt
    convert! hd.ofReal_comp.mul_const Complex.I using 1
    have hn : (√(y^2+4*(t-s)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos ha).ne'
    simp [u,pole]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  obtain ⟨hh,hg⟩ := he.unique_on continuous_const ht
  have hu : 0 < (u 0).im := by
    unfold u
    rw [pole_im]
    exact sqrt_pos_of_pos (hp 0 ht)
  have hin := (conformal continuous_const ht).left ⟨hu,hh⟩
  rw [← show u t = G (fun _ => 0) t (u 0) from hg ⟨ht,le_rfl⟩] at hin
  simpa [tipAt,u,sqrt_sq hy.le] using hin

theorem vertical_trace {t : ℝ} (ht : 0 ≤ t) :
    trace (fun _ => 0) t = pole (√(4*t)) := by
  have hc : Continuous (fun y : ℝ => pole (√(y^2+4*t))) := by unfold pole; fun_prop
  have hl := hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at hl
  apply Tendsto.limUnder_eq
  exact hl.congr' (Eventually.mono self_mem_nhdsWithin fun _ hy => (vertical_tip ht hy).symm)

end Thesis.TraceFlow

end
end
