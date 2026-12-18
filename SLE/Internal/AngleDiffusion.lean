module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import SLE.Internal.ExitLaw

-- Source: Stage2/Angle.lean
/-!
# Revised §5.2.1, the angle generator

The clock is minus log conformal radius. Its diffusion coefficient is
γ / 2. The coordinate x = (1 - cos θ) / 2 removes the singular cotangent
from the drift on the open interval.
-/
@[expose] public section
noncomputable section
open Real Set Filter Topology Thesis.Exit Thesis.Radius
namespace Thesis.Angle

def coord (z : ℝ) := (1 - cos z) / 2
def drift (g z : ℝ) := (g^2 - 4) / 4 * (cos z / sin z)
def disc (k t : ℝ) := exp (-k * t)

theorem coord_mem (z : ℝ) : coord z ∈ Icc (0:ℝ) 1 := by
  unfold coord
  constructor <;> linarith [neg_one_le_cos z, cos_le_one z]

theorem coord_interior {z : ℝ} (hz : z ∈ Ioo 0 π) : coord z ∈ Ioo (0:ℝ) 1 := by
  have h := sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have h1 := coord_mem z
  have hp : 0 < coord z * (1 - coord z) := by
    unfold coord
    nlinarith [sin_sq_add_cos_sq z, sq_pos_of_pos h]
  exact ⟨lt_of_le_of_ne h1.1 (by intro he; rw [← he] at hp; norm_num at hp),
    lt_of_le_of_ne h1.2 (by intro he; rw [he] at hp; norm_num at hp)⟩

theorem coord_deriv (z : ℝ) : HasDerivAt coord (sin z / 2) z := by
  unfold coord
  simpa using ((Real.hasDerivAt_cos z).const_sub 1).div_const 2

theorem drift_cont (g : ℝ) : ContinuousOn (drift g) (Ioo 0 π) := by
  exact continuousOn_const.mul (continuous_cos.continuousOn.div continuous_sin.continuousOn
    (fun _ hz => (sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'))

theorem disc_deriv (k t : ℝ) : HasDerivAt (disc k) (-k * disc k t) t := by
  unfold disc
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-k)).exp

theorem disc_pow (k : ℕ) (t : ℝ) : disc k t = (exp (-t))^k := by
  rw [disc, ← Real.exp_natCast_mul]
  congr 1
  ring

/-- The spatial eigenfunction in angle coordinates. -/
structure Test (g k : ℝ) (F : ℝ → ℝ) : Prop where
  cont : Continuous F
  d1 : ∀ z ∈ Ioo 0 π, HasDerivAt F (deriv F z) z
  d2 : ∀ z ∈ Ioo 0 π, HasDerivAt (deriv F) (deriv (deriv F) z) z
  eqn : ∀ z ∈ Ioo 0 π, drift g z * deriv F z + (g/2)^2/2 * deriv (deriv F) z = k * F z

variable {g k : ℝ} {F f : ℝ → ℝ}

theorem Test.first (h : Test g k F) : ContinuousOn (deriv F) (Ioo 0 π) :=
  fun z hz => (h.d2 z hz).continuousAt.continuousWithinAt

theorem Test.second (h : Test g k F) (hg : 0 < g) :
    ContinuousOn (deriv (deriv F)) (Ioo 0 π) := by
  have hc := ((continuousOn_const (c := k) |>.mul h.cont.continuousOn).sub
    ((drift_cont g).mul h.first)).div_const ((g/2)^2/2)
  apply hc.congr
  intro z hz
  apply (eq_div_iff (by positivity : (g/2)^2/2 ≠ 0)).mpr
  simp only [Pi.sub_apply, Pi.mul_apply]
  linarith [h.eqn z hz]

theorem angular_test (hg : 0 < g)
    (hf : Solves (shape g/2) (8*k/g^2) f) : Test g k (f ∘ coord) := by
  obtain ⟨hc, -, -, f₁, f₂, hh⟩ := hf
  have d (z : ℝ) (hz : z ∈ Ioo 0 π) :
      HasDerivAt (f ∘ coord) (f₁ (coord z) * (sin z / 2)) z :=
    (hh _ (coord_interior hz)).1.comp z (coord_deriv z)
  have e (z : ℝ) (hz : z ∈ Ioo 0 π) :
      HasDerivAt (deriv (f ∘ coord))
        (f₂ (coord z) * (sin z / 2) * (sin z / 2) + f₁ (coord z) * (cos z / 2)) z := by
    apply ((((hh _ (coord_interior hz)).2.1.comp z (coord_deriv z)).fun_mul
      ((hasDerivAt_sin z).div_const 2))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact (d y hy).deriv
  refine ⟨hc.comp_continuous (by unfold coord; fun_prop) coord_mem,
    fun z hz => (d z hz).differentiableAt.hasDerivAt,
    fun z hz => (e z hz).differentiableAt.hasDerivAt, ?_⟩
  intro z hz
  rw [(e z hz).deriv, (d z hz).deriv, Function.comp_apply]
  have hs := (sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
  have he := (hh _ (coord_interior hz)).2.2
  rw [show coord z * (1 - coord z) = sin z ^ 2 / 4 by
        unfold coord; nlinarith [sin_sq_add_cos_sq z],
      show 1 - 2 * coord z = cos z by unfold coord; ring] at he
  unfold shape at he
  unfold drift
  field_simp at he ⊢
  linarith only [he]

end Thesis.Angle

end
end

-- Source: Stage2/Loewner.lean
/-!
# Clock and angular coefficients before the time change

Write X+iY for the translated Loewner image and J for the derivative
modulus. These are a chain-rule proof for the clock and a pointwise
generator calculation. Applying stochastic calculus to the angle of the
actual Loewner process is a separate obligation.
-/
@[expose] public section
noncomputable section
open Real Set Thesis.Angle
namespace Thesis.Loewner

def speed (x y : ℝ) := 4*y^2/(x^2+y^2)^2
def angle (x y : ℝ) := π/2 - arctan (x/y)
def clock (r : ℝ) (Y J : ℝ → ℝ) (t : ℝ) := -log (Y t / (r*J t))

theorem start_angle {r : ℝ} (hr : 0 < r) : angle 1 r = arctan r := by
  rw [angle,one_div,arctan_inv_of_pos hr]
  ring

theorem starts_zero {r : ℝ} (hr : 0 < r) {Y J : ℝ → ℝ} (hy : Y 0 = r) (hj : J 0 = 1) :
    clock r Y J 0 = 0 := by simp [clock,hy,hj,hr.ne']

theorem radius_ratio {r t : ℝ} {Y J : ℝ → ℝ} (hr : 0 < r) (hy : 0 < Y t) (hj : 0 < J t) :
    exp (-clock r Y J t) = Y t / (r*J t) := by
  rw [clock,neg_neg, Real.exp_log (by positivity)]

theorem clock_rate {Y J : ℝ → ℝ} {r t x : ℝ}
    (hr : 0 < r) (hy : 0 < Y t) (hj : 0 < J t)
    (hY : HasDerivAt Y (-2*Y t/(x^2+(Y t)^2)) t)
    (hJ : HasDerivAt J (-2*J t*(x^2-(Y t)^2)/(x^2+(Y t)^2)^2) t) :
    HasDerivAt (clock r Y J) (speed x (Y t)) t := by
  have h := ((hY.div (hJ.const_mul r) (by dsimp; positivity)).log
    (by simp only [Pi.div_apply]; positivity)).neg
  convert! h using 1
  simp only [speed,Pi.div_apply]
  field_simp
  ring

theorem angle_x (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => angle z y) (-y/(x^2+y^2)) x := by
  convert! (((hasDerivAt_id' x).div_const y).arctan.const_sub (π/2)) using 1
  field_simp
  ring

theorem angle_y (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (angle x) (x/(x^2+y^2)) y := by
  convert! (((hasDerivAt_const y x).div (hasDerivAt_id' y) hy.ne').arctan.const_sub (π/2)) using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem angle_xx (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun z => angle z y)) (2*x*y/(x^2+y^2)^2) x := by
  rw [show deriv (fun z => angle z y) = fun z => -y/(z^2+y^2) from
    funext fun z => (angle_x z hy).deriv]
  convert! (hasDerivAt_const x (-y)).div (((hasDerivAt_id' x).pow 2).add_const (y^2))
    (by dsimp; positivity) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,Pi.pow_apply]
  ring

theorem cot_angle (x y : ℝ) : cos (angle x y) / sin (angle x y) = x/y := by
  rw [angle,cos_pi_div_two_sub,sin_pi_div_two_sub,← tan_eq_sin_div_cos,tan_arctan]

/-- Pointwise action of the two-dimensional generator on the angle, and
the corresponding infinitesimal variance. -/
theorem coefficients (g x : ℝ) {y : ℝ} (hy : 0 < y) :
    let X := fun z => angle z y
    0 < speed x y ∧
    2*x/(x^2+y^2) * deriv X x + (-2*y/(x^2+y^2)) * deriv (angle x) y +
      g^2/2 * deriv (deriv X) x = speed x y * drift g (angle x y) ∧
    (-g * deriv X x)^2 = speed x y * (g/2)^2 := by
  dsimp only
  rw [(angle_xx x hy).deriv,(angle_x x hy).deriv,(angle_y x hy).deriv, drift,cot_angle,speed]
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

end Thesis.Loewner

end
end

-- Source: Stage2/Taylor.lean
/-!
# A pathwise increment identity for the stopped angle

There are two terms with mean zero. The remaining coefficients are continuous
on compact interior charts, and vanish on the diagonal by the generator equation.
-/
@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace Thesis.Angle

variable {F : ℝ → ℝ} {g k x y t u : ℝ}

theorem Test.taylor (hf : Test g k F) (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) :
    ∃ r ∈ uIcc x y, F y = F x + deriv F x * (y-x) + deriv (deriv F) r / 2 * (y-x)^2 := by
  by_cases he : x = y
  · subst y; exact ⟨x,left_mem_uIcc,by ring⟩
  have hxy : min x y < max x y := by grind
  have hsub : Icc (min x y) (max x y) ⊆ Ioo (0:ℝ) π := by
    intro z hz
    exact ⟨(lt_min hx.1 hy.1).trans_le hz.1, hz.2.trans_lt (max_lt hx.2 hy.2)⟩
  let p := fun z => F z + (y-z)*deriv F z
  have hp : ContinuousOn p (Icc (min x y) (max x y)) :=
    hf.cont.continuousOn.add ((continuousOn_const.sub continuousOn_id).mul (hf.first.mono hsub))
  have hd (z) (hz : z ∈ Ioo (min x y) (max x y)) :
      HasDerivAt p ((y-z)*deriv (deriv F) z) z := by
    have h := hsub (Ioo_subset_Icc_self hz)
    convert (hf.d1 z h).add (((hasDerivAt_id' z).const_sub y).mul (hf.d2 z h)) using 1
    simp
  have hq (z : ℝ) : HasDerivAt (fun a => (y-a)^2) (-2*(y-z)) z := by
    convert ((hasDerivAt_id' z).const_sub y).pow 2 using 1
    simp
  obtain ⟨r,hr,hr'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope p _ hxy hp hd
    (fun a => (y-a)^2) _ (by fun_prop) (fun z _ => hq z)
  refine ⟨r,Ioo_subset_Icc_self hr,?_⟩
  have hn : y-r ≠ 0 := sub_ne_zero.mpr (by grind)
  apply mul_left_cancel₀ hn
  dsimp [p] at hr'
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h] at hr'
    linear_combination hr'/2
  · rw [min_eq_right h, max_eq_left h] at hr'
    linear_combination -hr'/2

theorem time_increment (k : ℝ) (htu : t ≤ u) :
    ∃ c ∈ Icc t u, disc k u - disc k t = -k * disc k c * (u-t) := by
  rcases htu.eq_or_lt with h|h
  · subst u; exact ⟨t,⟨le_rfl,le_rfl⟩,by ring⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (disc k) _ h
    (fun a _ => (disc_deriv k a).continuousAt.continuousWithinAt) (fun a _ => disc_deriv k a)
  exact ⟨c,Ioo_subset_Icc_self hc, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

def firstWeight (g k : ℝ) (F : ℝ → ℝ) (t x : ℝ) :=
  disc k t * deriv F x * (g/2)

def secondWeight (g k : ℝ) (F : ℝ → ℝ) (t x : ℝ) :=
  disc k t * deriv (deriv F) x / 2 * (g/2)^2

def rest (g k : ℝ) (F : ℝ → ℝ) (t u x y d : ℝ) :=
  disc k u * F y - disc k t * F x -
    (firstWeight g k F t x * d + secondWeight g k F t x * (d^2 - (u-t)))

/-- Left and right angles, two intermediate angles, two clock readings,
and the martingale increment. -/
abbrev Step := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def aCoeff (g k : ℝ) (F : ℝ → ℝ) (p : Step) :=
  let (x,y,r,v,t,c,d) := p
  (-k) * disc k c * F y + disc k t * (deriv F x * drift g v +
    deriv (deriv F) r / 2 * drift g v * (y-x+g/2*d) + deriv (deriv F) x / 2 * (g/2)^2)

def bCoeff (g k : ℝ) (F : ℝ → ℝ) (p : Step) :=
  let (x,_,r,_,t,_,_) := p
  disc k t * (deriv (deriv F) r - deriv (deriv F) x) / 2 * (g/2)^2

def errorSize (g k : ℝ) (F : ℝ → ℝ) (p : Step) := |aCoeff g k F p| + |bCoeff g k F p|

theorem Test.diagonal (hf : Test g k F) (hx : x ∈ Ioo 0 π) (t : ℝ) :
    errorSize g k F (x,x,x,x,t,t,0) = 0 := by
  have he : aCoeff g k F (x,x,x,x,t,t,0) = 0 := by
    simp only [aCoeff]
    linear_combination disc k t * hf.eqn x hx
  simp [errorSize, he, bCoeff]

theorem Test.increment (hf : Test g k F) (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π)
    (htu : t ≤ u) {v d : ℝ} (he : y - x = g/2*d + drift g v * (u-t)) :
    ∃ r ∈ uIcc x y, ∃ c ∈ Icc t u,
      |rest g k F t u x y d| ≤ errorSize g k F (x,y,r,v,t,c,d) * ((u-t)+d^2) := by
  obtain ⟨r,hr,hr'⟩ := hf.taylor hx hy
  obtain ⟨c,hc,hc'⟩ := time_increment k htu
  let p : Step := (x,y,r,v,t,c,d)
  have eq : rest g k F t u x y d = aCoeff g k F p * (u-t) + bCoeff g k F p * d^2 := by
    simp only [rest, firstWeight, secondWeight, aCoeff, bCoeff, p]
    linear_combination F y * hc' + disc k t * hr' +
      disc k t * (deriv F x + deriv (deriv F) r / 2 * (y-x+g/2*d)) * he
  refine ⟨r,hr,c,hc,?_⟩
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr htu),abs_of_nonneg (sq_nonneg d)]
  change _ ≤ (|aCoeff g k F p| + |bCoeff g k F p|) * _
  nlinarith [mul_nonneg (abs_nonneg (bCoeff g k F p)) (sub_nonneg.mpr htu),
    mul_nonneg (abs_nonneg (aCoeff g k F p)) (sq_nonneg d)]

end Thesis.Angle

end
end

-- Source: Stage2/Window.lean
/-!
# Compact localization in clock time

The auxiliary parameter runs from zero to one. T can be flat after the
stop. The drift increment is specified by the integral mean value property
of the angle equation. This formulation does not differentiate the noise.
-/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric
namespace Thesis.Angle

abbrev unit := Icc (0:ℝ) 1

structure Path (g a b L : ℝ) (Z T B : ℝ → ℝ) : Prop where
  angle : ∀ s ∈ unit, Z s ∈ Icc a b
  clock : ∀ s ∈ unit, T s ∈ Icc 0 L
  noise : ∀ s ∈ unit, |B s| ≤ L
  cz : ContinuousOn Z unit
  ct : ContinuousOn T unit
  cb : ContinuousOn B unit
  mono : MonotoneOn T unit
  start : T 0 = 0
  move : ∀ s ∈ unit, ∀ t ∈ unit, s ≤ t → ∃ v ∈ Icc s t,
    Z t - Z s = g/2 * (B t - B s) + drift g (Z v) * (T t - T s)

def box (a b L : ℝ) : Set Step :=
  Icc a b ×ˢ Icc a b ×ˢ Icc a b ×ˢ Icc a b ×ˢ Icc 0 L ×ˢ Icc 0 L ×ˢ Icc (-2*L) (2*L)

theorem box_compact (a b L : ℝ) : IsCompact (box a b L) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))))

variable {g k a b L s t : ℝ} {Z T B F : ℝ → ℝ}

theorem Test.error_cont (hf : Test g k F) (hg : 0 < g) (hab : Icc a b ⊆ Ioo 0 π) (L : ℝ) :
    ContinuousOn (errorSize g k F) (box a b L) := by
  have cx : ContinuousOn (fun p : Step => deriv F p.1) (box a b L) :=
    hf.first.comp continuousOn_fst (fun _ hp => hab hp.1)
  have cxx : ContinuousOn (fun p : Step => deriv (deriv F) p.1) (box a b L) :=
    (hf.second hg).comp continuousOn_fst (fun _ hp => hab hp.1)
  have crr : ContinuousOn (fun p : Step => deriv (deriv F) p.2.2.1) (box a b L) :=
    (hf.second hg).comp (by fun_prop) (fun _ hp => hab hp.2.2.1)
  have cv : ContinuousOn (fun p : Step => drift g p.2.2.2.1) (box a b L) :=
    (drift_cont g).comp (by fun_prop) (fun _ hp => hab hp.2.2.2.1)
  have cf := hf.cont
  unfold errorSize aCoeff bCoeff disc
  dsimp only
  fun_prop

def residue (g k : ℝ) (F Z T B : ℝ → ℝ) (s t : ℝ) :=
  rest g k F (T s) (T t) (Z s) (Z t) (B t - B s)

def cost (T B : ℝ → ℝ) (s t : ℝ) := T t - T s + (B t - B s)^2

theorem Path.step (h : Path g a b L Z T B) (hf : Test g k F)
    (hab : Icc a b ⊆ Ioo 0 π) (hs : s ∈ unit) (ht : t ∈ unit) (hst : s ≤ t) :
    ∃ v ∈ Icc s t, ∃ r ∈ uIcc (Z s) (Z t), ∃ c ∈ Icc (T s) (T t),
      (Z s,Z t,r,Z v,T s,c,B t - B s) ∈ box a b L ∧
      |residue g k F Z T B s t| ≤
        errorSize g k F (Z s,Z t,r,Z v,T s,c,B t - B s) * cost T B s t := by
  obtain ⟨v,hv,he⟩ := h.move s hs t ht hst
  obtain ⟨r,hr,c,hc,hh⟩ := hf.increment (hab (h.angle s hs)) (hab (h.angle t ht))
    (h.mono hs ht hst) he
  refine ⟨v,hv,r,hr,c,hc,⟨h.angle s hs,h.angle t ht,uIcc_subset_Icc (h.angle s hs)
    (h.angle t ht) hr,h.angle v ⟨hs.1.trans hv.1,hv.2.trans ht.2⟩,h.clock s hs,
    ⟨(h.clock s hs).1.trans hc.1,hc.2.trans (h.clock t ht).2⟩,?_⟩,hh⟩
  have h₁ := abs_le.mp (h.noise s hs)
  have h₂ := abs_le.mp (h.noise t ht)
  constructor <;> linarith

theorem Path.fine (h : Path g a b L Z T B) (hf : Test g k F)
    (hg : 0 < g) (hab : Icc a b ⊆ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ unit, ∀ t ∈ unit, s ≤ t → dist s t < δ →
      |residue g k F Z T B s t| ≤ ε * cost T B s t := by
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((box_compact a b L).uniformContinuousOn_of_continuous (hf.error_cont hg hab L)) ε hε
  obtain ⟨i,hi,hZ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cz) η hη
  obtain ⟨j,hj,hT⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.ct) η hη
  obtain ⟨l,hl,hB⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cb) η hη
  refine ⟨min i (min j l), by positivity, ?_⟩
  intro s hs t ht hst hh
  obtain ⟨hi',hj',hl'⟩ := show dist s t < i ∧ dist s t < j ∧ dist s t < l by
    simpa only [lt_min_iff] using hh
  obtain ⟨v,hv,r,hr,c,hc,hp,he⟩ := h.step hf hab hs ht hst
  have hL := (h.clock s hs).1.trans (h.clock s hs).2
  have hq : (Z s,Z s,Z s,Z s,T s,T s,(0:ℝ)) ∈ box a b L :=
    ⟨h.angle s hs,h.angle s hs,h.angle s hs,h.angle s hs,h.clock s hs,h.clock s hs,
     by constructor <;> linarith⟩
  have hz := hZ s hs t ht hi'
  have hr' := (dist_left_le_of_mem_uIcc hr).trans_lt hz
  have hv' := hZ s hs v ⟨hs.1.trans hv.1,hv.2.trans ht.2⟩
    ((dist_left_le_of_mem_uIcc (show v ∈ uIcc s t by rwa [uIcc_of_le hst])).trans_lt hi')
  have hc' := (dist_left_le_of_mem_uIcc (show c ∈ uIcc (T s) (T t) by
    rwa [uIcc_of_le (h.mono hs ht hst)])).trans_lt (hT s hs t ht hj')
  have hb' : dist 0 (B t - B s) < η := by
    simpa [Real.dist_eq, abs_sub_comm] using hB s hs t ht hl'
  have hb := hu _ hq _ hp (by simp only [Prod.dist_eq, max_lt_iff, dist_self]
                              exact ⟨hη,hz,hr',hv',hη,hc',hb'⟩)
  rw [hf.diagonal (hab (h.angle s hs)), Real.dist_eq, zero_sub, abs_neg] at hb
  apply he.trans
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb.le)
    (add_nonneg (sub_nonneg.mpr (h.mono hs ht hst)) (sq_nonneg _))

end Thesis.Angle

end
end

-- Source: Stage2/Fair.lean
/-!
# Predictable multipliers for the two driving martingales

All weights are evaluated at the left endpoint. No independence of the
random clock increments is used.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
namespace Thesis.Angle

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {B T Z : ℝ → Ω → ℝ} {s t g a b L : ℝ}

structure Fair (P : Measure Ω) (f : Ω → ℝ) : Prop where
  int : Integrable f P
  mean : (∫ w, f w ∂P) = 0

theorem Fair.add {U V : Ω → ℝ} (hu : Fair P U) (hv : Fair P V) :
    Fair P (fun w => U w + V w) :=
  ⟨hu.int.add hv.int, by rw [integral_add hu.int hv.int, hu.mean, hv.mean, add_zero]⟩

theorem Fair.sub {U V : Ω → ℝ} (hu : Fair P U) (hv : Fair P V) :
    Fair P (fun w => U w - V w) :=
  ⟨hu.int.sub hv.int, by rw [integral_sub hu.int hv.int, hu.mean, hv.mean, sub_zero]⟩

theorem Fair.sum {V : ℕ → Ω → ℝ} {n : ℕ} (hv : ∀ i ∈ Finset.range n, Fair P (V i)) :
    Fair P (fun w => ∑ i ∈ Finset.range n, V i w) := by
  have hi := fun i h => (hv i h).int
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun i h => (hv i h).mean

variable [IsProbabilityMeasure P]

theorem fair_increment (h : Martingale B ℱ P) (hst : s ≤ t)
    {W : Ω → ℝ} (hw : Measurable[ℱ s] W) {C : ℝ} (hb : ∀ᵐ w ∂P, |W w| ≤ C) :
    Fair P (fun w => W w * (B t w - B s w)) := by
  have hi (r : ℝ) : Integrable (W * B r) P :=
    (h.integrable r).bdd_mul (hw.mono (ℱ.le s) le_rfl).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb)
  have he : P[W * B t | ℱ s] =ᵐ[P] W * B s :=
    (condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable (hi t)
      (h.integrable t)).trans ((EventuallyEq.refl _ W).mul (h.condExp_ae_eq hst))
  simp_rw [mul_sub]
  refine ⟨(hi t).sub (hi s), ?_⟩
  erw [integral_sub (hi t) (hi s)]
  exact sub_eq_zero.mpr ((integral_condExp (ℱ.le s)).symm.trans (integral_congr_ae he))

/-- A compact piece of the time-changed angle process. The two martingale
properties specify the driving noise and its quadratic variation. -/
structure Window (P : Measure Ω) (ℱ : Filtration ℝ m) (g a b L : ℝ)
    (Z T B : ℝ → Ω → ℝ) : Prop where
  compact : Icc a b ⊆ Ioo 0 π
  cap : 0 ≤ L
  adapted : ∀ t, Measurable[ℱ t] (Z t)
  time : ∀ t, Measurable[ℱ t] (T t)
  mart : Martingale B ℱ P
  square : Martingale (fun t w => (B t w)^2 - T t w) ℱ P
  paths : ∀ᵐ w ∂P, Path g a b L (fun t => Z t w) (fun t => T t w) (fun t => B t w)

def centered (B T : ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) :=
  (B t w - B s w)^2 - (T t w - T s w)

theorem Window.center (h : Window P ℱ g a b L Z T B) (hs : s ∈ unit) (hst : s ≤ t)
    {W : Ω → ℝ} (hw : Measurable[ℱ s] W) {C : ℝ} (hb : ∀ᵐ w ∂P, |W w| ≤ C) :
    Fair P (fun w => W w * centered B T s t w) := by
  have hw' : Measurable[ℱ s] (fun w => W w * (2 * B s w)) :=
    hw.mul (measurable_const.mul (h.mart.stronglyMeasurable s).measurable)
  have hb' : ∀ᵐ w ∂P, |W w * (2 * B s w)| ≤ C * (2*L) := by
    filter_upwards [h.paths,hb] with w hp hc
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul hc (mul_le_mul_of_nonneg_left (hp.noise s hs) (by norm_num))
      (by positivity) ((abs_nonneg _).trans hc)
  have hz := (fair_increment h.square hst hw hb).sub (fair_increment h.mart hst hw' hb')
  convert hz using 1
  funext w
  unfold centered
  ring

end Thesis.Angle

end
end

-- Source: Stage2/Mesh.lean
/-!
# A uniform second moment bound for stopped quadratic sums

For each mesh write Q for the sum of ΔT + (ΔB)². The centered increments
are fair even when multiplied by a preceding partial sum. Expanding Q²
then gives a bound independent of the number of mesh intervals.
-/
@[expose] public section
noncomputable section
open Set Filter Real Finset MeasureTheory
namespace Thesis.Angle

def node (n i : ℕ) : ℝ := (i:ℝ) / (n+1)

theorem node_zero (n : ℕ) : node n 0 = 0 := by simp [node]
theorem node_last (n : ℕ) : node n (n+1) = 1 := by
  simp [node, show (n:ℝ)+1 ≠ 0 by positivity]

theorem node_mono (n : ℕ) : Monotone (node n) := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem node_mem {n i : ℕ} (hi : i ≤ n+1) : node n i ∈ unit :=
  ⟨(node_zero n).symm.le.trans (node_mono n (Nat.zero_le _)), (node_mono n hi).trans_eq (node_last n)⟩

theorem mesh_size (n i : ℕ) : dist (node n i) (node n (i+1)) = 1/((n:ℝ)+1) := by
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (node_mono n i.le_succ))]
  unfold node
  rw [Nat.cast_succ]
  ring

def mass (T B : ℝ → ℝ) (n j : ℕ) :=
  ∑ i ∈ range j, cost T B (node n i) (node n (i+1))

def charge (B T : ℝ → ℝ) (n i : ℕ) := (B (node n (i+1)) - B (node n i))^2 -
  (T (node n (i+1)) - T (node n i))

def varianceCap (L : ℝ) := (4*L + (L + (2*L)^2)) * (2*L)

variable {Z T B : ℝ → ℝ} {g a b L : ℝ} {n i j : ℕ}

theorem Path.cost_bound (h : Path g a b L Z T B) (hi : i < n+1) :
    cost T B (node n i) (node n (i+1)) ∈ Set.Icc 0 (L + (2*L)^2) := by
  have hs := node_mem hi.le
  have ht := node_mem hi
  refine ⟨add_nonneg (sub_nonneg.mpr (h.mono hs ht (node_mono n i.le_succ))) (sq_nonneg _),
    add_le_add (sub_le_self _ (h.clock _ hs).1 |>.trans (h.clock _ ht).2) ?_⟩
  exact sq_le_sq' (by linarith [abs_le.mp (h.noise _ hs), abs_le.mp (h.noise _ ht)])
    (by linarith [abs_le.mp (h.noise _ hs), abs_le.mp (h.noise _ ht)])

theorem Path.mass_le (h : Path g a b L Z T B) (hj : j ≤ n+1) :
    mass T B n j ∈ Set.Icc 0 (j * (L + (2*L)^2)) := by
  constructor
  · exact sum_nonneg fun i hi => (h.cost_bound ((mem_range.mp hi).trans_le hj)).1
  · simpa only [mass, card_range, nsmul_eq_mul] using sum_le_card_nsmul (range j) (fun i => cost T B (node n i) (node n (i+1)))
      (L + (2*L)^2) (fun _ hi => (h.cost_bound ((mem_range.mp hi).trans_le hj)).2)

theorem Path.clock_sum (h : Path g a b L Z T B) (n : ℕ) :
    (∑ i ∈ range (n+1), (T (node n (i+1)) - T (node n i))) = T 1 := by
  rw [sum_range_sub (fun i => T (node n i)), node_zero, node_last, h.start, sub_zero]

theorem Path.charge_sum (h : Path g a b L Z T B) (n : ℕ) :
    mass T B n (n+1) = ∑ i ∈ range (n+1), charge B T n i + 2*T 1 := by
  rw [← h.clock_sum n, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold cost charge
  ring

theorem Path.square_le (h : Path g a b L Z T B) (n : ℕ) :
    (mass T B n (n+1))^2 ≤
      (∑ i ∈ range (n+1), (2 * mass T B n i) * charge B T n i) +
        (4*L + (L+(2*L)^2)) * mass T B n (n+1) := by
  let M := mass T B n
  have eq : M 0 = 0 := by simp [M,mass]
  have le (i : ℕ) (hi : i ∈ range (n+1)) : M i ≤ M (n+1) := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hi).le)
      (fun j hj _ => (h.cost_bound (mem_range.mp hj)).1)
  have step (i : ℕ) (hi : i ∈ range (n+1)) :
      M (i+1)^2 - M i^2 ≤ 2*M i*charge B T n i +
        4*M (n+1)*(T (node n (i+1)) - T (node n i)) +
        (L+(2*L)^2)*cost T B (node n i) (node n (i+1)) := by
    have he : M (i+1) = M i + cost T B (node n i) (node n (i+1)) := sum_range_succ _ _
    have hh := h.cost_bound (mem_range.mp hi)
    have hsq := mul_le_mul_of_nonneg_right hh.2 hh.1
    have hm := mul_le_mul_of_nonneg_right (le i hi) (sub_nonneg.mpr
      (h.mono (node_mem (mem_range.mp hi).le) (node_mem (mem_range.mp hi)) (node_mono n i.le_succ)))
    rw [he]
    unfold cost charge at *
    nlinarith only [hsq,hm]
  have total := Finset.sum_le_sum step
  rw [sum_range_sub (fun i => M i^2),eq,zero_pow (by decide : 2 ≠ 0),sub_zero,
      sum_add_distrib,sum_add_distrib,← mul_sum, h.clock_sum,← mul_sum] at total
  refine total.trans ?_
  have hp : 0 ≤ M (n+1) := (h.mass_le le_rfl).1
  have ht := mul_le_mul_of_nonneg_left (h.clock 1 ⟨zero_le_one,le_rfl⟩).2 hp
  change _ + _ + _ * M (n+1) ≤ _ + _ * M (n+1)
  dsimp [M] at *
  linarith only [ht]

end Thesis.Angle

end
end

-- Source: Stage2/Variance.lean
/-! # Uniform integrability of the stopped quadratic sums -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
namespace Thesis.Angle

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {B T Z : ℝ → Ω → ℝ} {g a b L : ℝ}

def Qsum (T B : ℝ → Ω → ℝ) (n i : ℕ) (w : Ω) :=
  mass (fun t => T t w) (fun t => B t w) n i

theorem Window.meas_sum (h : Window P ℱ g a b L Z T B) (n i : ℕ) :
    Measurable[ℱ (node n i)] (Qsum T B n i) := by
  have hb (j : ℕ) (hj : j ≤ i) : Measurable[ℱ (node n i)] (B (node n j)) :=
    (h.mart.stronglyMeasurable _).measurable.mono (ℱ.mono (node_mono n hj)) le_rfl
  have ht (j : ℕ) (hj : j ≤ i) : Measurable[ℱ (node n i)] (T (node n j)) :=
    (h.time _).mono (ℱ.mono (node_mono n hj)) le_rfl
  unfold Qsum mass cost
  apply Finset.measurable_fun_sum
  intro j hj
  have he := Finset.mem_range.mp hj
  exact ((ht _ he).sub (ht _ he.le)).add (((hb _ he).sub (hb _ he.le)).pow_const 2)

variable [IsProbabilityMeasure P]

theorem Window.weighted (h : Window P ℱ g a b L Z T B) (n : ℕ) :
    Fair P (fun w => ∑ i ∈ Finset.range (n+1),
      (2*Qsum T B n i w) * centered B T (node n i) (node n (i+1)) w) := by
  apply Fair.sum (V := fun i w =>
    (2*Qsum T B n i w) * centered B T (node n i) (node n (i+1)) w)
  intro i hi
  have he := (Finset.mem_range.mp hi).le
  apply h.center (node_mem he) (node_mono n i.le_succ)
    (measurable_const.mul (h.meas_sum n i)) (C := 2*(i*(L+(2*L)^2)))
  filter_upwards [h.paths] with w hw
  have hl := hw.mass_le he
  change |2 * mass _ _ n i| ≤ _
  rw [abs_mul,abs_of_nonneg hl.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hl.2 (by norm_num)

theorem Window.mean_bound (h : Window P ℱ g a b L Z T B) (n : ℕ) :
    Integrable (Qsum T B n (n+1)) P ∧ (∫ w, Qsum T B n (n+1) w ∂P) ≤ 2*L := by
  let W (i : ℕ) (w : Ω) := centered B T (node n i) (node n (i+1)) w
  have hf : Fair P (fun w => ∑ i ∈ Finset.range (n+1), W i w) := by
    apply Fair.sum (V := W)
    intro i hi
    simpa only [one_mul, W] using h.center (node_mem (Finset.mem_range.mp hi).le)
      (node_mono n i.le_succ) (measurable_const (a := (1:ℝ)))
      (C := 1) (Eventually.of_forall fun w => by simp)
  have ht : Integrable (T 1) P := by
    apply (integrable_const (μ := P) L).mono'
      ((h.time _).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    filter_upwards [h.paths] with w hw
    have hp := hw.clock 1 ⟨zero_le_one,le_rfl⟩
    rw [Real.norm_eq_abs,abs_of_nonneg hp.1]
    exact hp.2
  have he : Qsum T B n (n+1) =ᵐ[P] fun w =>
      (∑ i ∈ Finset.range (n+1), W i w) + 2*T 1 w :=
    h.paths.mono fun _ hw => hw.charge_sum n
  refine ⟨(hf.int.add (ht.const_mul 2)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hf.int (ht.const_mul 2), hf.mean, zero_add]
  have hl : (fun w => 2*T 1 w) ≤ᵐ[P] fun _ => 2*L :=
    h.paths.mono fun w hw => mul_le_mul_of_nonneg_left (hw.clock 1 ⟨zero_le_one,le_rfl⟩).2
      (by norm_num : (0:ℝ) ≤ 2)
  simpa using integral_mono_ae (ht.const_mul 2) (integrable_const (2*L)) hl

theorem Window.variance (h : Window P ℱ g a b L Z T B) (n : ℕ) :
    Integrable (fun w => Qsum T B n (n+1) w ^ 2) P ∧
    (∫ w, Qsum T B n (n+1) w ^ 2 ∂P) ≤ varianceCap L := by
  obtain ⟨hi,he⟩ := h.mean_bound n
  have hq : Integrable (fun w => Qsum T B n (n+1) w ^ 2) P := by
    simp_rw [sq]
    refine hi.bdd_mul hi.aestronglyMeasurable (c := ((n+1:ℕ):ℝ) * (L+(2*L)^2)) ?_
    filter_upwards [h.paths] with w hw
    have hl := hw.mass_le (le_refl (n+1))
    rw [Real.norm_eq_abs, Qsum, abs_of_nonneg hl.1]
    exact hl.2
  refine ⟨hq,?_⟩
  let C := 4*L + (L + (2*L)^2)
  have hf := h.weighted n
  apply le_trans (integral_mono_ae hq (hf.int.add (hi.const_mul C))
    (h.paths.mono fun w hw => hw.square_le n))
  simp only [Pi.add_apply]
  rw [integral_add hf.int (hi.const_mul C),hf.mean,zero_add,integral_const_mul]
  have hL := h.cap
  exact mul_le_mul_of_nonneg_left he (by unfold C; positivity)

end Thesis.Angle

end
end

-- Source: Stage2/Errors.lean
/-!
# Vanishing partition errors in expectation

Divide the absolute error by the quadratic sum. The ratio is bounded,
converges to zero pathwise and is zero on a flat mesh. Apply dominated
convergence to its square and Young's inequality to the product.
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Thesis.Angle

def Controlled (R Q : ℕ → ℝ) (C : ℝ) : Prop :=
  (∀ n, 0 ≤ Q n ∧ |R n| ≤ C * Q n) ∧
  ∀ ε > 0, ∀ᶠ n in atTop, |R n| ≤ ε * Q n

variable {R Q : ℕ → ℝ} {C : ℝ}

theorem div_bound {r q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (h : |r| ≤ c*q) :
    |r/q| ≤ c := by
  rcases hq.eq_or_lt with h'|h'
  · simpa [← h'] using hc
  rw [abs_div,abs_of_pos h']
  exact (div_le_iff₀ h').mpr h

theorem Controlled.ratio (h : Controlled R Q C) :
    Tendsto (fun n => R n / Q n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.2 _ (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (div_bound (h.1 n).1 (half_pos hε).le hn).trans_lt (half_lt_self hε)

theorem Controlled.young (h : Controlled R Q C) (n : ℕ) (u : ℝ) :
    2*u*|R n| ≤ u^2 * (Q n)^2 + (R n / Q n)^2 := by
  have he : |R n / Q n| * Q n = |R n| := by
    rcases (h.1 n).1.eq_or_lt with he|he
    · have hr := (h.1 n).2
      rw [← he,mul_zero] at hr
      rw [← he,mul_zero]
      exact (abs_nonneg _).antisymm hr
    rw [abs_div,abs_of_pos he,div_mul_cancel₀ _ he.ne']
  rw [← he,← sq_abs (R n / Q n)]
  nlinarith only [sq_nonneg (u*Q n - |R n / Q n|)]

theorem zero_of_controlled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R Q : ℕ → Ω → ℝ} {d V : ℝ}
    (hi : ∀ n, Integrable (R n) P) (he : ∀ n, (∫ w, R n w ∂P) = d)
    (hq : ∀ n, Integrable (Q n) P)
    (hv : ∀ n, Integrable (fun w => Q n w ^ 2) P ∧ (∫ w, Q n w ^ 2 ∂P) ≤ V)
    (hc : 0 ≤ C) (hh : ∀ᵐ w ∂P, Controlled (fun n => R n w) (fun n => Q n w) C) :
    d = 0 := by
  let H (n : ℕ) (w : Ω) := (R n w / Q n w)^2
  have hm (n) : AEStronglyMeasurable (H n) P :=
    (((hi n).aemeasurable.div (hq n).aemeasurable).pow_const 2).aestronglyMeasurable
  have hb (n) : ∀ᵐ w ∂P, ‖H n w‖ ≤ C^2 := by
    filter_upwards [hh] with w hw
    rw [Real.norm_eq_abs,show H n w = (R n w / Q n w)^2 from rfl,abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((div_bound (hw.1 n).1 hc (hw.1 n).2).trans (le_abs_self _))
  have ht : Tendsto (fun n => ∫ w, H n w ∂P) atTop (𝓝 0) := by
    have lim : ∀ᵐ w ∂P, Tendsto (fun n => H n w) atTop (𝓝 ((fun _ => (0:ℝ)) w)) := by
      filter_upwards [hh] with w hw
      simpa using hw.ratio.pow 2
    simpa using tendsto_integral_of_dominated_convergence (fun _ => C^2) hm
      (integrable_const _) hb lim
  by_contra hn
  have hd := abs_pos.mpr hn
  let u := |d| / (|V| + 1)
  have hu : 0 < u := by unfold u; positivity
  have le (n : ℕ) : 2*u*|d| ≤ u^2*V + ∫ w, H n w ∂P := by
    have hiH := (integrable_const (μ := P) (C^2)).mono' (hm n) (hb n)
    have hle : ∀ᵐ w ∂P, 2*u*|R n w| ≤ u^2*(Q n w)^2 + H n w :=
      hh.mono fun _ hw => hw.young n u
    have h₁ := integral_mono_ae ((hi n).abs.const_mul (2*u))
      (((hv n).1.const_mul (u^2)).add hiH) hle
    simp only [Pi.add_apply] at h₁
    rw [integral_add ((hv n).1.const_mul (u^2)) hiH, integral_const_mul, integral_const_mul] at h₁
    have h₂ := abs_integral_le_integral_abs (μ := P) (f := R n)
    rw [he] at h₂
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*u)).trans
      (h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hv n).2 (sq_nonneg u)) _))
  have h := ge_of_tendsto (ht.const_add (u^2*V)) (Eventually.of_forall le)
  have heq : |d| = u * (|V|+1) := (div_mul_cancel₀ _ (by positivity : |V|+1 ≠ 0)).symm
  rw [heq] at h
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self V) (sq_nonneg u),
    mul_nonneg (sq_nonneg u) (abs_nonneg V)]

end Thesis.Angle

end
end

-- Source: Stage2/Payoff.lean
/-!
# Stopped discounted payoffs on an interior angular window

The only probabilistic identities used here are the two martingales in
Window. The expectation identity for exit solutions is a conclusion.
-/
@[expose] public section
noncomputable section
open Filter Topology Real Set MeasureTheory
namespace Thesis.Angle

variable {g a b L k s t : ℝ} {F : ℝ → ℝ}

def gain (g k : ℝ) (F : ℝ → ℝ) (Z T B : ℝ → ℝ) (s t : ℝ) :=
  firstWeight g k F (T s) (Z s) * (B t - B s) +
    secondWeight g k F (T s) (Z s) * ((B t - B s)^2 - (T t - T s))

def difference (g k : ℝ) (F Z T B : ℝ → ℝ) (n : ℕ) :=
  (disc k (T 1) * F (Z 1) - disc k (T 0) * F (Z 0)) -
    ∑ i ∈ Finset.range (n+1), gain g k F Z T B (node n i) (node n (i+1))

theorem difference_le {Z T B : ℝ → ℝ} (n : ℕ) {C : ℝ}
    (hb : ∀ i < n+1, |residue g k F Z T B (node n i) (node n (i+1))| ≤
      C * cost T B (node n i) (node n (i+1))) :
    |difference g k F Z T B n| ≤ C * mass T B n (n+1) := by
  have he : (∑ i ∈ Finset.range (n+1), residue g k F Z T B (node n i) (node n (i+1))) =
      difference g k F Z T B n := by
    unfold residue rest difference gain
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => disc k (T (node n i)) *
      F (Z (node n i))), node_zero, node_last]
  rw [← he, mass, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hi =>
    hb _ (Finset.mem_range.mp hi))

theorem Path.control {Z T B : ℝ → ℝ} (h : Path g a b L Z T B)
    (hf : Test g k F) (hg : 0 < g) (hab : Icc a b ⊆ Ioo 0 π)
    {C : ℝ} (hc : ∀ p ∈ box a b L, ‖errorSize g k F p‖ ≤ C) :
    Controlled (difference g k F Z T B) (fun n => mass T B n (n+1)) C := by
  constructor
  · intro n
    refine ⟨(h.mass_le (le_refl (n+1))).1, difference_le n ?_⟩
    intro i hi
    obtain ⟨v,-,r,-,c,-,hp,hh⟩ := h.step hf hab (node_mem hi.le) (node_mem hi)
      (node_mono n i.le_succ)
    exact hh.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hc _ hp)) (h.cost_bound hi).1)
  · intro ε hε
    obtain ⟨δ,hδ,hhh⟩ := h.fine hf hg hab hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hδ)] with n hn
    exact difference_le n fun i hi => hhh _ (node_mem hi.le) _ (node_mem hi)
      (node_mono n i.le_succ) (by rwa [mesh_size])

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {B T Z : ℝ → Ω → ℝ}

theorem Window.bound (h : Window P ℱ g a b L Z T B) (hs : s ∈ unit)
    {f : ℝ → ℝ → ℝ} (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Icc 0 L ×ˢ Icc a b)) : ∃ C, ∀ᵐ w ∂P, |f (T s w) (Z s w)| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨C, h.paths.mono fun w hw => ?_⟩
  simpa only [Real.norm_eq_abs] using hC (T s w,Z s w) ⟨hw.clock _ hs, hw.angle _ hs⟩

variable [IsProbabilityMeasure P]

theorem Window.gain_fair (h : Window P ℱ g a b L Z T B) (hg : 0 < g) (hf : Test g k F)
    (hs : s ∈ unit) (hst : s ≤ t) :
    Fair P (fun w => gain g k F (fun i => Z i w) (fun i => T i w) (fun i => B i w) s t) := by
  have h₁ : ContinuousOn (fun p : ℝ × ℝ => deriv F p.2) (Icc 0 L ×ˢ Icc a b) :=
    hf.first.comp continuousOn_snd (fun _ hp => h.compact hp.2)
  have h₂ : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv F) p.2) (Icc 0 L ×ˢ Icc a b) :=
    (hf.second hg).comp continuousOn_snd (fun _ hp => h.compact hp.2)
  obtain ⟨C,hC⟩ := h.bound hs (f := firstWeight g k F) (by unfold firstWeight disc; fun_prop)
  obtain ⟨D,hD⟩ := h.bound hs (f := secondWeight g k F) (by unfold secondWeight disc; fun_prop)
  have ht := h.time s
  have hz := h.adapted s
  have hm : Measurable[ℱ s] (fun w => firstWeight g k F (T s w) (Z s w)) := by
    unfold firstWeight disc
    fun_prop
  have hm' : Measurable[ℱ s] (fun w => secondWeight g k F (T s w) (Z s w)) := by
    unfold secondWeight disc
    fun_prop
  exact (fair_increment h.mart hst hm hC).add (h.center hs hst hm' hD)

theorem Window.integrable (h : Window P ℱ g a b L Z T B) (hf : Test g k F)
    (hs : s ∈ unit) : Integrable (fun w => disc k (T s w)*F (Z s w)) P := by
  have hc := hf.cont
  obtain ⟨C,hC⟩ := h.bound hs (f := fun t z => disc k t * F z) (by unfold disc; fun_prop)
  have ht := (h.time s).mono (ℱ.le s) le_rfl
  have hz := (h.adapted s).mono (ℱ.le s) le_rfl
  apply (integrable_const (μ := P) C).mono' (by unfold disc; fun_prop)
  simpa only [Real.norm_eq_abs] using hC

/-- The localized expectation identity, including random flat portions of the clock. -/
theorem Window.expectation (h : Window P ℱ g a b L Z T B) (hg : 0 < g) (hf : Test g k F)
    {z : ℝ} (hz : ∀ᵐ w ∂P, Z 0 w = z) :
    (∫ w, disc k (T 1 w) * F (Z 1 w) ∂P) = F z := by
  let D := fun (n : ℕ) w => difference g k F (fun i => Z i w) (fun i => T i w) (fun i => B i w) n
  let Y := fun t w => disc k (T t w) * F (Z t w)
  have h1 : Integrable (Y 1) P := h.integrable hf ⟨zero_le_one,le_rfl⟩
  have h0 : Integrable (Y 0) P := h.integrable hf ⟨le_rfl,zero_le_one⟩
  have he : (∫ w, Y 0 w ∂P) = F z := by
    have hh : Y 0 =ᵐ[P] fun _ => F z := by
      filter_upwards [h.paths,hz] with w hp he
      have ht : T 0 w = 0 := hp.start
      simp [Y,ht,he,disc]
    rw [integral_congr_ae hh]
    simp
  have hd (n : ℕ) : Integrable (D n) P ∧
      (∫ w, D n w ∂P) = (∫ w, Y 1 w ∂P) - F z := by
    let G := fun i w => gain g k F (fun j => Z j w) (fun j => T j w) (fun j => B j w)
      (node n i) (node n (i+1))
    have hh := Fair.sum (P := P) (V := G) (n := n+1) (fun i hi =>
      h.gain_fair hg hf (node_mem (Finset.mem_range.mp hi).le) (node_mono n i.le_succ))
    refine ⟨(h1.sub h0).sub hh.int, ?_⟩
    change (∫ w, ((Y 1 - Y 0) w - ∑ i ∈ Finset.range (n+1), G i w) ∂P) = _
    rw [integral_sub (h1.sub h0) hh.int,hh.mean,sub_zero]
    simp only [Pi.sub_apply]
    rw [integral_sub h1 h0,he]
  obtain ⟨C,hC⟩ := (box_compact a b L).exists_bound_of_continuousOn (hf.error_cont hg h.compact L)
  apply sub_eq_zero.mp
  exact zero_of_controlled (fun n => (hd n).1) (fun n => (hd n).2)
    (fun n => (h.mean_bound n).1) h.variance (abs_nonneg C)
    (h.paths.mono fun _ hp => hp.control hf hg h.compact (fun p hmem =>
      (hC p hmem).trans (le_abs_self _)))

end Thesis.Angle

end
end

-- Source: Stage2/Exhaustion.lean
/-!
# From a stopped angle equation to the windows and terminal angle

The nth stop is capped at n and otherwise occurs within 1/(n+1) of
one of the endpoints. It takes place in a compact subinterval that may
depend on n and the initial angle.
-/
@[expose] public section
noncomputable section
open Filter Topology Set Real MeasureTheory
namespace Thesis.Angle

def strip (z : ℝ) := min z (π-z)
def atStop (n : ℕ) (e t : ℝ) := min (max t 0 * n) e

/-- One realization in log-radius time. The equation is expressed as
an ordinary derivative after subtracting the additive noise. -/
structure Trajectory (g z τ : ℝ) (A W : ℝ → ℝ) (U : ℕ → ℝ) (hit : Bool) : Prop where
  initial : A 0 = z
  zero : W 0 = 0
  finite : 0 < τ
  cont : ContinuousOn A (Icc 0 τ)
  noiseCont : ContinuousOn W (Icc 0 τ)
  before : ∀ t ∈ Ico 0 τ, A t ∈ Ioo 0 π
  terminal : A τ = if hit then π else 0
  ode : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun u => A u - g/2 * W u) (drift g (A t)) t
  stop : ∀ n : ℕ, U n ∈ Icc 0 (n:ℝ) ∧ U n < τ ∧
    (U n = n ∨ strip (A (U n)) ≤ 1 / ((n:ℝ)+1))

variable {g z τ : ℝ} {A W : ℝ → ℝ} {U : ℕ → ℝ} {hit : Bool}

theorem Trajectory.exhaust (h : Trajectory g z τ A W U hit) :
    Tendsto U atTop (𝓝[Icc 0 τ] τ) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨?_,fun b hb =>
    Eventually.of_forall fun n => (h.stop n).2.1.trans hb⟩,Eventually.of_forall fun n =>
    ⟨(h.stop n).1.1,(h.stop n).2.1.le⟩⟩
  intro b hb
  by_cases h0 : b < 0
  · exact Eventually.of_forall fun n => h0.trans_le (h.stop n).1.1
  have hc : ContinuousOn (fun t => strip (A t)) (Icc 0 b) := by
    have ha := h.cont.mono (Icc_subset_Icc_right hb.le)
    unfold strip; fun_prop
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_of_not_gt h0)) hc
  have ha := h.before r ⟨hr.1,hr.2.trans_lt hb⟩
  have hp : 0 < strip (A r) := lt_min ha.1 (sub_pos.mpr ha.2)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop b),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)] with n hn hs
  by_contra! he
  rcases (h.stop n).2.2 with hh|hh
  · exact hn.not_ge (hh ▸ he)
  · exact hs.not_ge ((hmin (show U n ∈ Icc 0 b from ⟨(h.stop n).1.1,he⟩)).trans hh)

theorem Trajectory.move (h : Trajectory g z τ A W U hit) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t < τ) (hst : s ≤ t) :
    ∃ v ∈ Icc s t, A t - A s = g/2 * (W t - W s) + drift g (A v) * (t-s) := by
  rcases hst.eq_or_lt with he|he
  · subst t; exact ⟨s,⟨le_rfl,le_rfl⟩,by ring⟩
  have hc := (h.cont.sub (continuousOn_const.mul h.noiseCont :
    ContinuousOn (fun t => g/2 * W t) (Icc 0 τ))).mono (Icc_subset_Icc hs ht.le)
  obtain ⟨v,hv,hh⟩ := exists_hasDerivAt_eq_slope (fun t => A t - g/2 * W t)
    (fun t => drift g (A t)) he hc (fun u hu => h.ode u
      ⟨hs.trans_lt hu.1,hu.2.trans ht⟩)
  exact ⟨v,Ioo_subset_Icc_self hv, by linarith [(eq_div_iff (sub_ne_zero.mpr he.ne')).mp hh]⟩

theorem stop_zero {n : ℕ} {e : ℝ} (he : 0 ≤ e) : atStop n e 0 = 0 := by
  simp [atStop, min_eq_left he]

theorem stop_one {n : ℕ} {e : ℝ} (he : e ≤ n) : atStop n e 1 = e := by
  simp [atStop, min_eq_right he]

theorem Trajectory.localized (h : Trajectory g z τ A W U hit) (hg : 0 < g)
    {a b C : ℝ} (hc : 0 ≤ C) (hb : ∀ y ∈ Icc a b, |drift g y| ≤ C)
    (n : ℕ) (hz : ∀ t ∈ Icc 0 (U n), A t ∈ Icc a b) :
    Path g a b ((n:ℝ) + (π + C*n)/(g/2))
      (A ∘ atStop n (U n)) (atStop n (U n)) (W ∘ atStop n (U n)) := by
  let T := atStop n (U n)
  let L := (n:ℝ) + (π + C*n)/(g/2)
  have hL : (n:ℝ) ≤ L := le_add_of_nonneg_right (by positivity)
  have he := h.stop n
  have hT (t : ℝ) : T t ∈ Icc 0 (U n) :=
    ⟨le_min (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) he.1.1,min_le_right _ _⟩
  have ht : MapsTo T unit (Icc 0 τ) := fun t _ => ⟨(hT t).1,(hT t).2.trans he.2.1.le⟩
  have hcont : Continuous T := by unfold T atStop; fun_prop
  have hm : Monotone T := fun _ _ hxy => min_le_min
    (mul_le_mul_of_nonneg_right (max_le_max_right _ hxy) (Nat.cast_nonneg _)) le_rfl
  refine ⟨fun s _ => hz _ (hT s), fun s _ =>
    ⟨(hT s).1, ((hT s).2.trans he.1.2).trans hL⟩,?_,h.cont.comp hcont.continuousOn ht,
    hcont.continuousOn,h.noiseCont.comp hcont.continuousOn ht,hm.monotoneOn unit,
    stop_zero he.1.1,?_⟩
  · intro s _
    obtain ⟨v,hv,hv'⟩ := h.move (s := 0) le_rfl ((hT s).2.trans_lt he.2.1) (hT s).1
    rw [h.zero,sub_zero,sub_zero] at hv'
    have hvb := hb _ (hz v ⟨hv.1,hv.2.trans (hT s).2⟩)
    have h₁ := h.before (T s) ⟨(hT s).1,(hT s).2.trans_lt he.2.1⟩
    have h₂ := h.before 0 ⟨le_rfl,h.finite⟩
    have h₃ := mul_le_mul hvb ((hT s).2.trans he.1.2) (hT s).1 hc
    have h₄ : |A (T s) - A 0| ≤ π := by rw [abs_le]; constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    have h₅ : |g/2 * W (T s)| ≤ π + C*n := by
      rw [show g/2 * W (T s) = A (T s) - A 0 - drift g (A v) * T s by linarith]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (hT s).1]
      exact add_le_add h₄ h₃
    rw [abs_mul,abs_of_pos (by positivity : 0 < g/2),mul_comm] at h₅
    exact ((le_div_iff₀ (by positivity : 0 < g/2)).mpr h₅).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · intro s _ t _ hst
    obtain ⟨v,hv,hv'⟩ := h.move (hT s).1 ((hT t).2.trans_lt he.2.1) (hm hst)
    obtain ⟨r,hr,rfl⟩ := intermediate_value_Icc hst hcont.continuousOn hv
    exact ⟨r,hr,hv'⟩

end Thesis.Angle

end
end

-- Source: Stage2/Process.lean
/-!
# Input data in log-radius time and the Stage 1 stopping theorem

Only two stopped martingales enter. No martingale or expectation involving
a solution of the hypergeometric equation is a hypothesis here.
-/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Exit Thesis.Radius
namespace Thesis.Angle

structure Process (Ω : Type*) where
  angle : ℝ → Ω → ℝ
  noise : ℝ → Ω → ℝ
  time : Ω → ℝ
  hit : Ω → Bool
  stop : ℕ → Ω → ℝ

variable {Ω : Type*}

def Process.T (p : Process Ω) (n : ℕ) (t : ℝ) (w : Ω) := atStop n (p.stop n w) t
def Process.Z (p : Process Ω) (n : ℕ) (t : ℝ) (w : Ω) := p.angle (p.T n t w) w
def Process.B (p : Process Ω) (n : ℕ) (t : ℝ) (w : Ω) := p.noise (p.T n t w) w
def Process.R (p : Process Ω) (w : Ω) := exp (-p.time w)

def Process.samples (p : Process Ω) : Samples Ω where
  discount n w := exp (-p.stop n w)
  state n w := coord (p.angle (p.stop n w) w)
  radius := p.R
  encloses := p.hit

variable [m : MeasurableSpace Ω] {P : Measure Ω} {g z : ℝ} {p : Process Ω}

structure Law (P : Measure Ω) (g z : ℝ) (p : Process Ω) : Prop where
  measurableTime : Measurable p.time
  measurableHit : Measurable p.hit
  paths : ∀ᵐ w ∂P, Trajectory g z (p.time w) (fun t => p.angle t w)
    (fun t => p.noise t w) (fun n => p.stop n w) (p.hit w)
  localize : ∀ n : ℕ, ∃ a b : ℝ, Icc a b ⊆ Ioo 0 π ∧
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 (p.stop n w), p.angle t w ∈ Icc a b
  driving : ∀ n, ∃ ℱ : Filtration ℝ m,
    (∀ t, Measurable[ℱ t] (p.Z n t)) ∧ (∀ t, Measurable[ℱ t] (p.T n t)) ∧
    Martingale (p.B n) ℱ P ∧ Martingale (fun t w => (p.B n t w)^2 - p.T n t w) ℱ P

theorem Law.window (h : Law P g z p) (hg : 0 < g) (n : ℕ) :
    ∃ (ℱ : Filtration ℝ m) (a b L : ℝ), Window P ℱ g a b L (p.Z n) (p.T n) (p.B n) := by
  obtain ⟨a,b,hi,hb⟩ := h.localize n
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((drift_cont g).mono hi)
  obtain ⟨ℱ,hz,ht,hm,hs⟩ := h.driving n
  refine ⟨ℱ,a,b,(n:ℝ) + (π + |C| * n)/(g/2),hi,by positivity,hz,ht,hm,hs,?_⟩
  filter_upwards [h.paths,hb] with w hw hc
  apply hw.localized hg (abs_nonneg C) _ n hc
  intro y hy
  rw [← Real.norm_eq_abs]
  exact (hC y hy).trans (le_abs_self C)

theorem Law.limits (h : Law P g z p) : ∀ᵐ w ∂P,
    (∀ n, p.samples.discount n w ∈ Icc (0:ℝ) 1 ∧ p.samples.state n w ∈ Icc (0:ℝ) 1) ∧
    Tendsto (fun n => p.samples.discount n w) atTop (𝓝 (p.R w)) ∧
    Tendsto (fun n => p.samples.state n w) atTop (𝓝 (if p.hit w then 1 else 0)) := by
  filter_upwards [h.paths] with w hw
  have ht := hw.exhaust
  refine ⟨fun n => ⟨⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (hw.stop n).1.1)⟩, coord_mem _⟩,(ht.mono_right nhdsWithin_le_nhds).neg.rexp,?_⟩
  have ha := (hw.cont _ (right_mem_Icc.mpr hw.finite.le)).tendsto.comp ht
  have hv := (coord_deriv _).continuousAt.tendsto.comp ha
  have hh : coord (p.angle (p.time w) w) = if p.hit w then 1 else 0 := by
    have e : p.angle (p.time w) w = _ := hw.terminal
    rw [e]
    split <;> norm_num [coord]
  rw [hh] at hv
  exact hv

variable [IsProbabilityMeasure P]

theorem Law.interior (h : Law P g z p) (hg : 0 < g) :
    InteriorStops P g (coord z) p.samples := by
  refine ⟨h.limits, ?_⟩
  intro k f hf n
  obtain ⟨ℱ,a,b,L,hw⟩ := h.window hg n
  have htest := angular_test hg hf
  have h0 : ∀ᵐ w ∂P, p.Z n 0 w = z := by
    filter_upwards [h.paths] with w hp
    rw [Process.Z,Process.T,stop_zero (hp.stop n).1.1]
    exact hp.initial
  have he : (fun w => disc k (p.T n 1 w) * (f ∘ coord) (p.Z n 1 w)) =ᵐ[P]
      (fun w => p.samples.discount n w ^ k * f (p.samples.state n w)) := by
    filter_upwards [h.paths] with w hp
    simp only [Process.Z,Process.T,stop_one (hp.stop n).1.2,disc_pow,Process.samples,
      Function.comp_apply]
  refine ⟨(hw.integrable htest ⟨zero_le_one,le_rfl⟩).congr he,?_⟩
  exact (integral_congr_ae he).symm.trans (hw.expectation hg htest h0)

end Thesis.Angle

end
end

-- Source: Stage2/Rounding.lean
/-! # Countable approximations to bounded real stopping times -/
@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
namespace Thesis.Sampling

def upper (j : ℕ) (x : ℝ) := (⌈x * (j+1)⌉₊ : ℝ) / (j+1)

theorem round_bounds (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ upper j x ∧ upper j x ≤ x + 1/((j:ℝ)+1) := by
  have hp : (0:ℝ) < j+1 := by positivity
  unfold upper
  constructor
  · exact (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  · rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hx hp.le)).le

theorem round_limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun j => upper j x) atTop (𝓝 x) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => (round_bounds j hx).1) (fun j => (round_bounds j hx).2)

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {U : Ω → ℝ} {N : ℝ}

def time (U : Ω → ℝ) (w : Ω) : WithTop ℝ := ↑(U w)
def rounded (U : Ω → ℝ) (j : ℕ) := time (fun w => upper j (U w))

omit m in
theorem round_countable (U : Ω → ℝ) (j : ℕ) : (range (rounded U j)).Countable := by
  apply (countable_range (fun n : ℕ => (↑((n:ℝ)/(j+1)) : WithTop ℝ))).mono
  rintro _ ⟨w,rfl⟩
  exact ⟨⌈U w*(j+1)⌉₊, rfl⟩

omit m in
theorem round_le (hu : ∀ w, U w ∈ Icc 0 N) (j : ℕ) (w : Ω) :
    rounded U j w ≤ (↑(N+1) : WithTop ℝ) := by
  refine WithTop.coe_le_coe.mpr ((round_bounds _ (hu w).1).2.trans
    (add_le_add (hu w).2 ?_))
  exact div_le_one_of_le₀ (by simp) (by positivity)

theorem round_stop (hu : IsStoppingTime ℱ (time U)) (j : ℕ) :
    IsStoppingTime ℱ (rounded U j) := by
  intro t
  by_cases ht : 0 ≤ t
  · let q := (⌊t * (j+1)⌋₊ : ℝ) / (j+1)
    have hp : (0:ℝ) < j+1 := by positivity
    have hq : q ≤ t := (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ht hp.le))
    have he : {w | rounded U j w ≤ (↑t : WithTop ℝ)} =
        {w | time U w ≤ (↑q : WithTop ℝ)} := by
      ext w
      simp only [mem_ofPred_eq,rounded,time,WithTop.coe_le_coe,upper,q,div_le_iff₀ hp,
        le_div_iff₀ hp,← Nat.le_floor_iff (mul_nonneg ht hp.le),Nat.ceil_le]
    rw [he]
    exact ℱ.mono hq _ (hu q)
  · have he : {w | rounded U j w ≤ (↑t : WithTop ℝ)} = ∅ := by
      ext w
      simp only [mem_ofPred_eq,rounded,time,WithTop.coe_le_coe,mem_empty_iff_false,iff_false]
      exact not_le.mpr ((lt_of_not_ge ht).trans_le (by unfold upper; positivity))
    rw [he]; exact @MeasurableSet.empty Ω (ℱ t)

end Thesis.Sampling

end
end

-- Source: Stage2/Optional.lean
/-!
# Optional sampling at arbitrary bounded nonnegative real stopping times

Approximate from above, use the countable-range theorem and pass to the
limit in L¹ by uniform integrability of conditional expectations.
-/
@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal
namespace Thesis.Sampling

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m}
  {U : Ω → ℝ} {N : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {M : ℝ → Ω → ℝ}

theorem optional (hM : Martingale M ℱ P) (hc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (hu : IsStoppingTime ℱ (time U)) (hb : ∀ w, U w ∈ Icc 0 N) :
    Integrable (fun w => M (U w) w) P ∧
    ∀ A, MeasurableSet[hu.measurableSpace] A →
      (∫ w in A, M (U w) w ∂P) = ∫ w in A, M (N+1) w ∂P := by
  let G := fun j => (round_stop hu j).measurableSpace
  have hG (j) : G j ≤ m := (round_stop hu j).measurableSpace_le
  let X := fun j => P[M (N+1) | G j]
  have hX (j) : X j =ᵐ[P] fun w => M (upper j (U w)) w := by
    have hh := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (round_stop hu j) (round_le hb j) (round_countable U j)
    unfold stoppedValue rounded time at hh
    simp at hh
    exact hh.symm
  have ht : ∀ᵐ w ∂P, Tendsto (fun j => X j w) atTop (𝓝 (M (U w) w)) := by
    filter_upwards [hc,ae_all_iff.mpr hX] with w hw he
    exact ((hw.tendsto _).comp (round_limit (hb w).1)).congr'
      (Eventually.of_forall fun j => (he j).symm)
  have hui : UniformIntegrable X 1 P := (hM.integrable _).uniformIntegrable_condExp hG
  have hm (j) : AEStronglyMeasurable (X j) P := integrable_condExp.aestronglyMeasurable
  have hi := hui.integrable_of_tendstoInMeasure (tendstoInMeasure_of_tendsto_ae hm ht)
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hm
    (memLp_one_iff_integrable.mpr hi) hui.unifIntegrable ht
  refine ⟨hi,fun A hA => ?_⟩
  have hset := tendsto_setIntegral_of_L1' _ (Eventually.of_forall
    (fun j => show Integrable (X j) P from integrable_condExp)) hL A
  apply tendsto_nhds_unique hset
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun j => ?_
  have hle : hu.measurableSpace ≤ G j := hu.measurableSpace_mono (round_stop hu j)
    (fun w => WithTop.coe_le_coe.mpr (round_bounds _ (hb w).1).1)
  exact (setIntegral_condExp (hG j) (hM.integrable _) (hle _ hA)).symm

/-- The stopped filtration, sampled at an increasing family of times. -/
def stoppedFiltration {V : ℝ → Ω → ℝ} (hv : ∀ t, IsStoppingTime ℱ (time (V t)))
    (hm : ∀ w, Monotone (fun t => V t w)) : Filtration ℝ m where
  seq t := (hv t).measurableSpace
  mono' _ _ hij := (hv _).measurableSpace_mono (hv _) (fun w =>
    WithTop.coe_le_coe.mpr (hm w hij))
  le' t := (hv t).measurableSpace_le

theorem eval_measurable {V : ℝ → Ω → ℝ} (hv : ∀ t, IsStoppingTime ℱ (time (V t)))
    (hm : ∀ w, Monotone (fun t => V t w))
    (hM : StronglyAdapted ℱ M) (hc : ∀ w, Continuous (fun t => M t w)) (t : ℝ) :
    Measurable[stoppedFiltration hv hm t] (fun w => M (V t w) w) := by
  have h := measurable_stoppedValue (hM.isStronglyProgressive_of_continuous hc) (hv t)
  unfold stoppedValue time at h
  simp at h
  exact h

theorem sampled {V : ℝ → Ω → ℝ} (hv : ∀ t, IsStoppingTime ℱ (time (V t)))
    (hm : ∀ w, Monotone (fun t => V t w)) (hb : ∀ t w, V t w ∈ Icc 0 N)
    (hM : Martingale M ℱ P) (hc : ∀ w, Continuous (fun t => M t w)) :
    Martingale (fun t w => M (V t w) w) (stoppedFiltration hv hm) P := by
  have hmeas := eval_measurable hv hm hM.stronglyAdapted hc
  have hs (i) := optional hM (Eventually.of_forall hc) (hv i) (hb i)
  refine ⟨fun i => (hmeas i).stronglyMeasurable, ?_⟩
  intro i j hij
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((stoppedFiltration hv hm).le i)
    (hs j).1 (fun _ _ _ => (hs i).1.integrableOn) _
    (hmeas i).stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  exact ((hs i).2 A hA).trans ((hs j).2 A ((stoppedFiltration hv hm).mono hij A hA)).symm

end Thesis.Sampling

end
end

-- Source: Stage2/Hitting.lean
/-!
# Building the interior stopping times from continuous adapted angles

Use the first entrance into the two boundary layers, capped at n. The
stopping-time property follows from measurability of the running minimum.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory Thesis.Sampling
open scoped ENNReal
namespace Thesis.Angle

def layer (n : ℕ) := 1 / ((n:ℝ)+1)
def candidates (f : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  insert (n:ℝ) (Icc 0 (n:ℝ) ∩ {s | strip (f s) ≤ layer n})
def first (f : ℝ → ℝ) (n : ℕ) := sInf (candidates f n)

variable {f : ℝ → ℝ} {n : ℕ} {r : ℝ}

theorem strip_cont : Continuous strip := by unfold strip; fun_prop

theorem first_le (ha : r ∈ candidates f n) : first f n ≤ r := by
  refine csInf_le ⟨0,?_⟩ ha
  rintro x (rfl|hx)
  · exact Nat.cast_nonneg _
  · exact hx.1.1

theorem first_mem (hf : Continuous f) (n : ℕ) : first f n ∈ candidates f n := by
  have hc : IsCompact (candidates f n) :=
    (isCompact_Icc.inter_right (isClosed_le (strip_cont.comp hf) continuous_const)).insert _
  exact hc.sInf_mem (insert_nonempty _ _)

theorem first_bounds (hf : Continuous f) (n : ℕ) : first f n ∈ Icc 0 (n:ℝ) := by
  rcases first_mem hf n with he|he
  · rw [he]; exact ⟨Nat.cast_nonneg _,le_rfl⟩
  · exact he.1

theorem first_iff (hf : Continuous f) (hr : r < n) :
    first f n ≤ r ↔ ∃ s ∈ Icc 0 r, strip (f s) ≤ layer n := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases first_mem hf n with he|he
    · exact (hr.not_ge (he ▸ h)).elim
    exact ⟨_,⟨he.1.1,h⟩,he.2⟩
  · rintro ⟨s,hs,hh⟩
    exact (first_le (Or.inr ⟨⟨hs.1,hs.2.trans hr.le⟩,hh⟩)).trans hs.2

theorem first_interior (hf : Continuous f) (n : ℕ) (hr : r ∈ Icc 0 (first f n)) :
    min (strip (f 0)) (layer n) ≤ strip (f r) := by
  let c := min (strip (f 0)) (layer n)
  by_contra! he
  have he' : strip (f r) < c := he
  obtain ⟨s,hs,hc⟩ := intermediate_value_Icc' hr.1 (strip_cont.comp hf).continuousOn
    (show c ∈ Icc (strip (f r)) (strip (f 0)) from ⟨he'.le,min_le_left _ _⟩)
  have hlt : s < r := lt_of_le_of_ne hs.2 (by
    rintro rfl; exact he'.ne hc)
  exact (hlt.trans_le hr.2).not_ge (first_le (Or.inr
    ⟨⟨hs.1,hs.2.trans (hr.2.trans (first_bounds hf n).2)⟩, hc.le.trans (min_le_right _ _)⟩))

theorem before_exit (hf : Continuous f) (n : ℕ) (hr : 0 < r)
    (hz : f 0 ∈ Ioo 0 π) (he : f r = 0 ∨ f r = π) : first f n < r := by
  by_contra! h
  have hpos : 0 < min (strip (f 0)) (layer n) := by
    unfold strip layer
    exact lt_min (lt_min hz.1 (sub_pos.mpr hz.2)) (by positivity)
  have hh := hpos.trans_le (first_interior hf n ⟨hr.le,h⟩)
  unfold strip at hh
  rcases he with he|he <;> rw [he,lt_min_iff] at hh <;> linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {A : ℝ → Ω → ℝ}

def gate (A : ℝ → Ω → ℝ) (n : ℕ) (w : Ω) := first (fun t => A t w) n

theorem stopping_gate (ha : StronglyAdapted ℱ A) (hc : ∀ w, Continuous (fun t => A t w))
    (n : ℕ) : IsStoppingTime ℱ (time (gate A n)) := by
  intro r
  simp only [time,WithTop.coe_le_coe]
  by_cases hn : (n:ℝ) ≤ r
  · have he : {w | gate A n w ≤ r} = univ :=
      eq_univ_of_forall fun w => (first_bounds (hc w) n).2.trans hn
    rw [he]; exact @MeasurableSet.univ Ω (ℱ r)
  by_cases hr : r < 0
  · have he : {w | gate A n w ≤ r} = ∅ :=
      eq_empty_of_forall_notMem fun w => (hr.trans_le (first_bounds (hc w) n).1).not_ge
    rw [he]; exact @MeasurableSet.empty Ω (ℱ r)
  let F (i : Icc (0:ℝ) r) (w : Ω) := ENNReal.ofReal (strip (A i w))
  have hm (i : Icc (0:ℝ) r) : Measurable[ℱ r] (F i) :=
    (strip_cont.measurable.comp ((ha i).measurable.mono (ℱ.mono i.2.2) le_rfl)).ennreal_ofReal
  have hh : Measurable[ℱ r] (⨅ i, F i) :=
    measurable_iInf_of_upperSemicontinuous hm (fun w =>
      (ENNReal.continuous_ofReal.comp (strip_cont.comp ((hc w).comp continuous_subtypeVal))).upperSemicontinuous)
  have he : {w | gate A n w ≤ r} = {w | (⨅ i, F i) w ≤ ENNReal.ofReal (layer n)} := by
    ext w
    simp only [mem_ofPred_eq,gate,first_iff (hc w) (lt_of_not_ge hn),iInf_apply]
    constructor
    · rintro ⟨s,hs,hs'⟩
      exact (iInf_le _ (⟨s,hs⟩ : Icc (0:ℝ) r)).trans (ENNReal.ofReal_le_ofReal hs')
    · intro h
      obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr (le_of_not_gt hr)) (strip_cont.comp (hc w)).continuousOn
      have hle : ENNReal.ofReal (strip (A s w)) ≤ ⨅ i, F i w :=
        le_iInf fun i => ENNReal.ofReal_le_ofReal (hmin i.2)
      exact ⟨s,hs,(ENNReal.ofReal_le_ofReal_iff (by unfold layer; positivity : 0 ≤ layer n)).mp
        (hle.trans h)⟩
  rw [he]
  exact measurableSet_le hh measurable_const

end Thesis.Angle

end
end

-- Source: Stage2/Brownian.lean
/-!
# The driving martingales of a real Brownian motion

Use the natural filtration of the path up to t. The extension to negative
indices is constant. All evaluations used in the exit calculation are at
nonnegative clock times.
-/
@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Thesis.Sampling

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

def past (W : ℝ≥0 → Ω → ℝ) (hw : ∀ t, Measurable (W t)) : Filtration ℝ m :=
  let F := Filtration.natural W (fun t => (hw t).stronglyMeasurable)
  ⟨fun t => F t.toNNReal,fun _ _ h => F.mono (Real.toNNReal_mono h),fun _ => F.le _⟩

def raw (W : ℝ≥0 → Ω → ℝ) (t : ℝ) := W t.toNNReal

theorem adapted_raw (hw : ∀ t, Measurable (W t)) : StronglyAdapted (past W hw) (raw W) := by
  intro t
  apply Measurable.stronglyMeasurable
  change Measurable[Filtration.natural W (fun t => (hw t).stronglyMeasurable) t.toNNReal]
    (W t.toNNReal)
  rw [Filtration.natural_eq_comap]
  exact (measurable_pi_apply (X := fun _ => ℝ) (⟨t.toNNReal,le_rfl⟩ : Iic t.toNNReal)).comp
    (Measurable.of_comap_le le_rfl)

variable [IsProbabilityMeasure P]

theorem independent_mean {Y : Ω → ℝ} {ℱ : MeasurableSpace Ω}
    (hle : ℱ ≤ m) (hy : Measurable[m] Y)
    (hi : Indep (MeasurableSpace.comap Y inferInstance) ℱ P)
    {f : ℝ → ℝ} (hf : Measurable f) :
    P[f ∘ Y | ℱ] =ᵐ[P] fun _ => ∫ w, f (Y w) ∂P := by
  have hY : Measurable[MeasurableSpace.comap Y inferInstance] Y :=
    Measurable.of_comap_le le_rfl
  exact condExp_indep_eq (measurable_iff_comap_le.mp hy) hle
    (hf.comp hY).stronglyMeasurable hi

theorem increments (hW : IsBrownianReal W P) (hw : ∀ t, Measurable (W t))
    {s t : ℝ} (hst : s ≤ t) :
    let Y := raw W t - raw W s
    MemLp Y 2 P ∧ (P[Y | past W hw s] =ᵐ[P] fun _ => 0) ∧
    (P[Y^2 | past W hw s] =ᵐ[P] fun _ => (t.toNNReal:ℝ) - s.toNNReal) := by
  let Y := raw W t - raw W s
  let u := t.toNNReal - s.toNNReal
  have hts := Real.toNNReal_mono hst
  have hsu : s.toNNReal + u = t.toNNReal := add_tsub_cancel_of_le hts
  have he : (fun w => W (s.toNNReal + u) w - W s.toNNReal w) = Y := by
    rw [hsu]; rfl
  have hB := hW.toIsPreBrownianReal
  have hi : Indep (MeasurableSpace.comap Y inferInstance) (past W hw s) P := by
    change Indep _ (Filtration.natural W (fun t => (hw t).stronglyMeasurable) s.toNNReal) P
    rw [Filtration.natural_eq_comap,← he]
    exact (hB.indepFun_shift s.toNNReal).comp (measurable_pi_apply u) measurable_id
  have hl : HasLaw Y (gaussianReal 0 u) P := he ▸ (hB.shift s.toNNReal).hasLaw_eval u
  have hm : Measurable Y := (hw _).sub (hw _)
  have h2 : MemLp Y 2 P := hl.hasGaussianLaw.memLp (by simp)
  have h0 : (∫ w, Y w ∂P) = 0 := by rw [hl.integral_eq, integral_id_gaussianReal]
  have hv := hl.variance_eq
  rw [variance_eq_sub h2, variance_id_gaussianReal, h0, zero_pow (by decide : 2 ≠ 0),
    sub_zero,show (u:ℝ) = _ from NNReal.coe_sub hts] at hv
  refine ⟨h2,?_,?_⟩
  · exact (independent_mean ((past W hw).le s) hm hi measurable_id).trans
      (Eventually.of_forall fun _ => h0)
  · exact (independent_mean ((past W hw).le s) hm hi (measurable_id.pow_const 2)).trans
      (Eventually.of_forall fun _ => hv)

theorem noise_martingale (hW : IsBrownianReal W P) (hw : ∀ t, Measurable (W t)) :
    Martingale (raw W) (past W hw) P := by
  refine ⟨adapted_raw hw,?_⟩
  intro s t hst
  have he := (increments hW hw hst).2.1
  have h := condExp_sub (hW.integrable_eval t.toNNReal)
    (hW.integrable_eval s.toNNReal) (past W hw s)
  have hs : P[raw W s | past W hw s] = raw W s :=
    condExp_of_stronglyMeasurable ((past W hw).le _) (adapted_raw hw s) (hW.integrable_eval _)
  filter_upwards [h.symm.trans he] with w hh
  change P[raw W t | past W hw s] w - P[raw W s | past W hw s] w = 0 at hh
  rw [hs] at hh
  exact sub_eq_zero.mp hh

theorem square_martingale (hW : IsBrownianReal W P) (hw : ∀ t, Measurable (W t)) :
    Martingale (fun t w => (raw W t w)^2 - (t.toNNReal:ℝ)) (past W hw) P := by
  refine ⟨fun t => (((adapted_raw hw t).measurable.pow_const 2).sub measurable_const).stronglyMeasurable,?_⟩
  intro s t hst
  let X := raw W s
  let Y := raw W t - raw W s
  let A := fun w => X w^2 - (s.toNNReal:ℝ)
  let D := fun _ : Ω => (t.toNNReal:ℝ) - s.toNNReal
  let ℱ := past W hw
  obtain ⟨hy,h0,h2⟩ := increments hW hw hst
  have hx : MemLp X 2 P :=
    (hW.hasLaw_eval s.toNNReal).hasGaussianLaw.memLp (by simp)
  have ha : Integrable A P := hx.integrable_sq.sub (integrable_const _)
  have hma : StronglyMeasurable[ℱ s] A :=
    (((adapted_raw hw s).measurable.pow_const 2).sub measurable_const).stronglyMeasurable
  have hxy : Integrable (X * Y) P := hx.integrable_mul hy
  have hyy : Integrable (Y^2) P := hy.integrable_sq
  have hxy0 : P[X * Y | ℱ s] =ᵐ[P] fun _ => 0 := by
    apply (condExp_mul_of_stronglyMeasurable_left (adapted_raw hw s) hxy
      (hy.integrable (by norm_num))).trans
    filter_upwards [h0] with w he
    exact (congrArg (X w * ·) he).trans (mul_zero _)
  have hlast : P[Y^2 - D | ℱ s] =ᵐ[P] fun _ => 0 := by
    apply (condExp_sub hyy (integrable_const _) _).trans
    rw [condExp_const (ℱ.le _)]
    filter_upwards [h2] with w he
    exact sub_eq_zero.mpr he
  have he : (fun w => raw W t w ^ 2 - (t.toNNReal:ℝ)) =
      A + X*Y + X*Y + (Y^2-D) := by
    funext w
    simp only [A,D,X,Y,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply]
    ring
  rw [he]
  apply (condExp_add ((ha.add hxy).add hxy) (hyy.sub (integrable_const _)) _).trans
  have hmid := (condExp_add (ha.add hxy) hxy (ℱ s)).trans
    (((condExp_add ha hxy (ℱ s)).trans ((EventuallyEq.refl _ _).add hxy0)).add hxy0)
  have eq := hmid.add hlast
  rw [condExp_of_stronglyMeasurable (ℱ.le s) hma ha] at eq
  exact eq.trans (Eventually.of_forall fun w => by simp [A,X])

end Thesis.Sampling

end
end

-- Source: Stage2/LimitLaw.lean
/-!
# The candidate limiting law exists without any SLE assumptions

Strict positivity follows by bounding one negative moment of the finite
products. In particular, no assumption on the limiting radius is needed
to exclude mass at zero.
-/
@[expose] public section
noncomputable section
open Filter Topology Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Thesis.Radius

variable {g : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem negative_test (hg : 0 < g) (hg' : g < 2) :
    0 < rate g 0 + power g (3*g/4) ∧ power g (3*g/4) < 0 := by
  have he : power g (3*g/4) = -1/2 + 3*g^2/32 := by
    unfold power delta Q
    field_simp
    ring
  rw [he,rate_zero hg]
  constructor <;> nlinarith

theorem Clocks.positive (c : Clocks g μ X) (hg : 0 < g) (hg' : g < 2) :
    ∀ᵐ w ∂μ, 0 < model X w := by
  have := c.indep.isProbabilityMeasure
  let a := 3*g/4
  let q := power g a
  have hq : 0 < rate g 0 + q ∧ q < 0 := negative_test hg hg'
  let F (n : ℕ) (w : Ω) := ENNReal.ofReal (trunc X n w ^ q)
  let U (w : Ω) := ⨆ n, F n w
  have hm (n) : Measurable (F n) := by
    have := c.trunc_meas n
    unfold F
    fun_prop
  have hmono : ∀ᵐ w ∂μ, Monotone fun n => F n w := by
    filter_upwards [c.nonneg] with w hw
    exact fun i j hij => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (trunc_pos X j w) (trunc_anti hw hij) hq.2.le)
  have ht := lintegral_tendsto_of_tendsto_of_monotone (μ := μ) (F := U)
    (fun n => (hm n).aemeasurable) hmono (hmono.mono fun w hw => tendsto_atTop_iSup hw)
  have hp : (∫⁻ w, U w ∂μ) = ENNReal.ofReal (ratio g a) := by
    apply tendsto_nhds_unique ht
    apply (ENNReal.tendsto_ofReal (product_limit hg hg' a)).congr'
    exact Eventually.of_forall fun n => (c.finite_transform hg hg' hq.1 n).symm
  have hu : ∀ᵐ w ∂μ, U w < ∞ :=
    ae_lt_top (Measurable.iSup hm) (hp.trans_ne ENNReal.ofReal_ne_top)
  filter_upwards [c.nonneg,hu] with w hw hfin
  by_contra! hn
  have hz := hn.antisymm (model_nonneg X w)
  have hlim := ((trunc_tendsto hw).rpow_const (Or.inr (neg_nonneg.mpr hq.2.le))).const_mul
    (U w).toReal
  rw [hz,Real.zero_rpow (neg_ne_zero.mpr hq.2.ne),mul_zero] at hlim
  apply (one_pos : (0:ℝ) < 1).not_ge
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun n => ?_
  have hle := ENNReal.toReal_mono hfin.ne (le_iSup (fun n => F n w) n)
  unfold F at hle
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (trunc_pos X n w).le q)] at hle
  apply le_trans _ (mul_le_mul_of_nonneg_right hle
    (Real.rpow_nonneg (trunc_pos X n w).le (-q)))
  rw [← Real.rpow_add (trunc_pos X n w),add_neg_cancel,Real.rpow_zero]

/-- The law characterized by the integer moments is a genuine probability
on (0,1]. The definition is independent of paths and their construction. -/
structure LimitLaw (g : ℝ) (ρ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ρ
  support : ∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1
  moments : IntegerInput g ρ

theorem Clocks.limit (c : Clocks g μ X) (hg : 0 < g) (hg' : g < 2) :
    LimitLaw g (μ.map (model X)) := by
  have := c.indep.isProbabilityMeasure
  refine ⟨⟨by rw [Measure.map_apply c.meas_model MeasurableSet.univ,
    preimage_univ, measure_univ]⟩,?_,?_⟩
  · apply (ae_map_iff c.meas_model.aemeasurable measurableSet_Ioc).mpr
    filter_upwards [c.positive hg hg',c.nonneg] with w hp hw
    exact ⟨hp,(model_le X w 0).trans (trunc_le_one hw 0)⟩
  · intro k _
    have hr := (rate_lower hg hg' 0).1
    exact c.moment_limit hg hg' (by positivity) (Or.inl (Nat.cast_nonneg _))

theorem limit_exists_unique (hg : 0 < g) (hg' : g < 2) : ∃! ρ, LimitLaw g ρ := by
  obtain ⟨Ω',m,ν,Y,_,c⟩ := clocks_exist hg hg'
  refine ⟨_,c.limit hg hg',fun ρ h => ?_⟩
  have := h.prob
  exact (c.identify hg hg' h.support h.moments).symm

theorem LimitLaw.formula {ρ : Measure ℝ} (h : LimitLaw g ρ) (hg : 0 < g) (hg' : g < 2)
    (a : ℝ) : (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta g a - 2)) ∂ρ) =
      if g / 2 < a ∧ a < Q g + 2/g then
        ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
          Real.Gamma (8/g^2-1))
      else ∞ := by
  have := h.prob
  have hh := radius_moments hg hg' h.support h.moments a
  split
  · exact hh.1 (by assumption)
  · exact hh.2 (by assumption)

end Thesis.Radius

end
end

-- Source: Stage2/Enclosure.lean
/-!
# Conditioning at finite endpoint separation

The laws here are pushforwards of genuine restricted, normalized measures.
The initial angle is arctan r for the marked point 1 + i r.
-/
@[expose] public section
noncomputable section
open Filter Topology Set Real MeasureTheory ProbabilityTheory Thesis.Exit Thesis.Radius
open scoped ENNReal
namespace Thesis.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g z : ℝ} {p : Process Ω}

def Process.event (p : Process Ω) := {w | p.hit w = true}
def Process.conditional (p : Process Ω) (P : Measure Ω) : Measure ℝ :=
  (ProbabilityTheory.cond P p.event).map p.R

def start (r : ℝ) := coord (arctan r)

theorem start_pos {r : ℝ} (hr : 0 < r) : start r ∈ Ioo (0:ℝ) 1 :=
  coord_interior ⟨arctan_pos.mpr hr, (arctan_lt_pi_div_two r).trans (half_lt_self pi_pos)⟩

theorem start_limit : Tendsto start (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have he : start 0 = 0 := by simp [start,coord]
  have hc : Continuous start := by unfold start coord; fun_prop
  have hh := (hc.continuousAt (x := 0)).tendsto
  rw [he] at hh
  refine tendsto_nhdsWithin_iff.mpr ⟨hh.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (start_pos hr).1

theorem Law.hit_meas (h : Law P g z p) : MeasurableSet p.event :=
  h.measurableHit (measurableSet_singleton true)

theorem Law.radius_meas (h : Law P g z p) : Measurable p.R :=
  h.measurableTime.neg.exp

theorem Law.support (h : Law P g z p) : ∀ᵐ y ∂p.conditional P, y ∈ Icc (0:ℝ) 1 := by
  apply (ae_map_iff h.radius_meas.aemeasurable measurableSet_Icc).mpr
  apply Filter.Eventually.filter_mono cond_absolutelyContinuous.ae_le
  exact h.paths.mono fun w hw => ⟨(exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.finite.le)⟩

variable [IsProbabilityMeasure P]

theorem Law.payoff (h : Law P g z p) (hg : 0 < g) (hg' : g < 2) (k : ℕ) :
    (∫ w in p.event, (p.R w)^k ∂P) = F (shape g/2) (param g k) (coord z) := by
  have hf : Solves (shape g/2) (8*(k:ℝ)/g^2) (F (shape g/2) (param g k)) :=
    solution (by linarith [shape_gt hg hg']) (by positivity)
  rw [← integral_indicator h.hit_meas, exit_payoff (h.interior hg) hf]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases he : p.hit w = true <;>
    simp [Set.indicator,Process.event,Samples.payoff,Process.samples,he]

theorem Law.mass (h : Law P g z p) (hg : 0 < g) (hg' : g < 2) :
    (P p.event).toReal = F (shape g/2) (param g 0) (coord z) := by
  simpa [Measure.real] using h.payoff hg hg' 0

theorem Law.nth (h : Law P g z p) (hg : 0 < g) (hg' : g < 2) (k : ℕ) :
    (∫ y, y^k ∂p.conditional P) =
      F (shape g/2) (param g k) (coord z) / F (shape g/2) (param g 0) (coord z) := by
  rw [Process.conditional, integral_map h.radius_meas.aemeasurable (by fun_prop),
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,h.mass hg hg',
    h.payoff hg hg' k,mul_comm, ← div_eq_mul_inv]

/-- For all sufficiently small r the conditioning event has positive mass. -/
theorem positive_enclosure {S : ℝ → Process Ω} (hg : 0 < g) (hg' : g < 2)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), Law P g (arctan r) (S r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < P (S r).event := by
  have hs : 0 < shape g/2 := by linarith [shape_gt hg hg']
  have hz : 0 < Z (shape g/2) (param g 0) := by
    simpa using endpoint_pos hg hg' (le_refl (0:ℝ)) 0
  have hh := (H_zero hs (param g 0)).comp (start_limit.mono_right nhdsWithin_le_nhds)
  filter_upwards [hl,hh.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r hr hh' hp
  refine (ENNReal.toReal_pos_iff.mp ?_).1
  rw [hr.mass hg hg', F]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (start_pos hp).1 _) hh') hz

theorem conditional_prob {S : ℝ → Process Ω} (hg : 0 < g) (hg' : g < 2)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), Law P g (arctan r) (S r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), IsProbabilityMeasure ((S r).conditional P) := by
  filter_upwards [hl,positive_enclosure hg hg' hl] with r hr hp
  have := cond_isProbabilityMeasure hp.ne'
  exact ⟨by rw [Process.conditional,Measure.map_apply hr.radius_meas MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

end Thesis.Angle

end
end

-- Source: Stage2/Weak.lean
/-!
# Weak convergence under enclosure from the stopped process alone

A shrinking endpoint separation drives the starting coordinate to zero.
The integer moments converge by the endpoint ratio. On a common compact
interval this controls every continuous test. This proves convergence
before identifying the resulting law with a geometric bubble.
-/
@[expose] public section
noncomputable section
open Filter Topology Set Real MeasureTheory ProbabilityTheory Thesis.Exit Thesis.Radius
open scoped ENNReal
namespace Thesis.Angle

def Weak (ν : ℝ → Measure ℝ) (ρ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f unit →
    Tendsto (fun r => ∫ y, f y ∂ν r) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, f y ∂ρ))

variable {g : ℝ} {ρ : Measure ℝ}

theorem limit_moment (hg : 0 < g) (hg' : g < 2) (hρ : LimitLaw g ρ) (k : ℕ) :
    (∫ y, y^k ∂ρ) = quotient g k 0 := by
  have := hρ.prob
  have hz : 0 < Z (shape g/2 + (↑(0:ℕ):ℝ)) (param g 0) :=
    endpoint_pos hg hg' le_rfl 0
  by_cases he : k = 0
  · subst k
    simp only [quotient,Nat.cast_zero, pow_zero]
    rw [Nat.cast_zero] at hz
    rw [div_self hz.ne']
    simp
  have hp : 0 < quotient g k 0 := div_pos hz (endpoint_pos hg hg' (Nat.cast_nonneg _) _)
  have hn : 0 ≤ᵐ[ρ] (fun y => y^k) := hρ.support.mono fun _ h => pow_nonneg h.1.le _
  have hi := power_integrable (hρ.support.mono fun _ h => ⟨h.1.le,h.2⟩) k
  have eq := tendsto_nhds_unique (hρ.moments k (Nat.pos_of_ne_zero he))
    (ENNReal.tendsto_ofReal (quotient_limit hg hg' (Nat.cast_nonneg k)))
  simp only [Thesis.Radius.moment, Real.rpow_natCast] at eq
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable,eq,
    ENNReal.toReal_ofReal hp.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℝ → Process Ω}

theorem conditional_moment (hg : 0 < g) (hg' : g < 2)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), Law P g (arctan r) (S r)) (hρ : LimitLaw g ρ) (k : ℕ) :
    Tendsto (fun r => ∫ y, y^k ∂(S r).conditional P) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, y^k ∂ρ)) := by
  rw [limit_moment hg hg' hρ, quotient, Nat.cast_zero, add_zero]
  apply ((exit_ratio (show 0 < shape g/2 by linarith [shape_gt hg hg'])
    (param g 0) (param g k)).comp start_limit).congr'
  exact hl.mono fun r hr => (hr.nth hg hg' k).symm

theorem conditional_poly (hg : 0 < g) (hg' : g < 2)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), Law P g (arctan r) (S r)) (hρ : LimitLaw g ρ)
    (p : Polynomial ℝ) : Tendsto (fun r => ∫ y, p.eval y ∂(S r).conditional P)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, p.eval y ∂ρ)) := by
  have := hρ.prob
  have h₁ : ∀ᵐ y ∂ρ, y ∈ unit := hρ.support.mono fun _ h => ⟨h.1.le,h.2⟩
  have hpoly (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ y ∂μ, y ∈ unit)
      (p : Polynomial ℝ) : Integrable (fun y => p.eval y) μ :=
    (poly_integrals hs hs (fun _ => rfl) p).1
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (hpoly ρ h₁ p) (hpoly ρ h₁ q)]
    apply (hp.add hq).congr'
    filter_upwards [hl,conditional_prob hg hg' hl] with r hr hpr
    exact (integral_add (hpoly _ hr.support p) (hpoly _ hr.support q)).symm
  | monomial n c =>
    simp only [Polynomial.eval_monomial, integral_const_mul]
    exact (conditional_moment hg hg' hl hρ n).const_mul c

theorem continuous_test {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ y ∂μ, y ∈ unit) {f : ℝ → ℝ} (hf : ContinuousOn f unit) : Integrable f μ := by
  have h : IntegrableOn f unit μ := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at h

theorem weak_enclosure (hg : 0 < g) (hg' : g < 2)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), Law P g (arctan r) (S r)) (hρ : LimitLaw g ρ) :
    Weak (fun r => (S r).conditional P) ρ := by
  have := hρ.prob
  intro f hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (ε/3) (by positivity)
  have approx (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ y ∂μ, y ∈ unit) :
      |(∫ y, p.eval y ∂μ) - ∫ y, f y ∂μ| ≤ ε/3 := by
    rw [← integral_sub (poly_integrals hs hs (fun _ => rfl) p).1 (continuous_test hs hf),
        ← Real.norm_eq_abs]
    have hb : ∀ᵐ y ∂μ, ‖p.eval y - f y‖ ≤ ε/3 := hs.mono fun y hy => by
      rw [Real.norm_eq_abs]; exact (hp y hy).le
    simpa using norm_integral_le_of_norm_le_const hb
  filter_upwards [hl, conditional_prob hg hg' hl, Metric.tendsto_nhds.mp
    (conditional_poly hg hg' hl hρ p) (ε/3) (by positivity)] with r hr hpr hd
  have h₁ := abs_le.mp (approx _ hr.support)
  have h₂ := abs_le.mp (approx _ (hρ.support.mono fun _ h => ⟨h.1.le,h.2⟩))
  rw [Real.dist_eq,abs_lt] at hd ⊢
  constructor <;> linarith

end Thesis.Angle

end
end

-- Source: Stage2/Driver.lean
/-!
# A Brownian angle experiment in log-radius time

The stochastic input is the additive-noise equation up to the terminal
time. The first entrance stops and all optional sampling identities are
constructed in the proof. Paths are extended continuously after stopping.
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Real Thesis.Sampling
open scoped NNReal
namespace Thesis.Angle

structure Experiment (Ω : Type*) where
  angle : ℝ → Ω → ℝ
  driver : ℝ≥0 → Ω → ℝ
  terminal : Ω → ℝ
  encloses : Ω → Bool

variable {Ω : Type*}

def Experiment.process (e : Experiment Ω) : Process Ω where
  angle := e.angle
  noise := raw e.driver
  time := e.terminal
  hit := e.encloses
  stop := gate e.angle

variable [m : MeasurableSpace Ω] {P : Measure Ω} {g z : ℝ} {e : Experiment Ω}

/-- The regular versions of the paths are continuous, with the angle
adapted to the natural filtration of the time-changed Brownian motion. -/
structure Driven (P : Measure Ω) (g z : ℝ) (e : Experiment Ω) : Prop where
  measurable : ∀ t, Measurable (e.driver t)
  brownian : IsBrownianReal e.driver P
  continuousB : ∀ w, Continuous (fun t => e.driver t w)
  continuousA : ∀ w, Continuous (fun t => e.angle t w)
  adapted : StronglyAdapted (past e.driver measurable) e.angle
  measurableTime : Measurable e.terminal
  measurableEvent : Measurable e.encloses
  equation : ∀ᵐ w ∂P,
    e.angle 0 w = z ∧ 0 < e.terminal w ∧
    (∀ t ∈ Ico 0 (e.terminal w), e.angle t w ∈ Ioo 0 π) ∧
    e.angle (e.terminal w) w = (if e.encloses w then π else 0) ∧
    ∀ t ∈ Ioo 0 (e.terminal w),
      HasDerivAt (fun s => e.angle s w - g/2 * e.driver s.toNNReal w)
        (drift g (e.angle t w)) t

theorem Driven.paths (h : Driven P g z e) : ∀ᵐ w ∂P,
    Trajectory g z (e.terminal w) (fun s => e.angle s w) (fun s => raw e.driver s w)
      (fun n => gate e.angle n w) (e.encloses w) := by
  filter_upwards [h.equation,h.brownian.eval_zero_ae_eq_zero] with w hw h0
  obtain ⟨hz,hτ,hi,he,hd⟩ := hw
  refine ⟨hz,by simpa [raw] using h0,hτ,(h.continuousA w).continuousOn,
    ((h.continuousB w).comp continuous_real_toNNReal).continuousOn,hi,he,hd,?_⟩
  intro n
  have hc := h.continuousA w
  have hend : e.angle (e.terminal w) w = 0 ∨ e.angle (e.terminal w) w = π := by
    rw [he]; split <;> simp
  refine ⟨first_bounds hc n, before_exit hc n hτ (hi 0 ⟨le_rfl,hτ⟩) hend, ?_⟩
  rcases first_mem hc n with h'|h'
  · exact Or.inl h'
  · exact Or.inr h'.2

theorem Driven.times (h : Driven P g z e) (n : ℕ) (t : ℝ) :
    IsStoppingTime (past e.driver h.measurable) (time (e.process.T n t)) := by
  have hs := (stopping_gate h.adapted h.continuousA n).min_const (max t 0 * (n:ℝ))
  intro s
  simpa only [time,Process.T,Experiment.process,atStop,min_comm,WithTop.coe_min] using hs s

theorem Driven.capped (h : Driven P g z e) (n : ℕ) (t : ℝ) (w : Ω) :
    e.process.T n t w ∈ Icc 0 (n:ℝ) := by
  have hb := first_bounds (h.continuousA w) n
  exact ⟨le_min (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) hb.1,
    (min_le_right _ _).trans hb.2⟩

variable [IsProbabilityMeasure P]

theorem Driven.law (h : Driven P g z e) (hz : z ∈ Ioo 0 π) : Law P g z e.process := by
  refine ⟨h.measurableTime,h.measurableEvent,h.paths,?_,?_⟩
  · intro n
    let c := min (strip z) (layer n)
    have hp : 0 < c := lt_min (lt_min hz.1 (sub_pos.mpr hz.2))
      (by unfold layer; positivity)
    refine ⟨c,π-c, fun y hy => ⟨hp.trans_le hy.1,hy.2.trans_lt (sub_lt_self π hp)⟩,?_⟩
    filter_upwards [h.equation] with w hw t ht
    have hi := first_interior (h.continuousA w) n ht
    rw [hw.1] at hi
    exact ⟨(le_min_iff.mp hi).1,le_sub_comm.mp (le_min_iff.mp hi).2⟩
  · intro n
    have hm (w : Ω) : Monotone fun t => e.process.T n t w :=
      fun _ _ hle => min_le_min
        (mul_le_mul_of_nonneg_right (max_le_max_right _ hle) (Nat.cast_nonneg _)) le_rfl
    have hc (w) : Continuous (fun t => raw e.driver t w) :=
      (h.continuousB w).comp continuous_real_toNNReal
    have ht : StronglyAdapted (past e.driver h.measurable) (fun t _ => t) :=
      fun _ => stronglyMeasurable_const
    refine ⟨stoppedFiltration (h.times n) hm,
      eval_measurable (h.times n) hm h.adapted h.continuousA,
      eval_measurable (h.times n) hm ht (fun _ => continuous_id),
      sampled (h.times n) hm (h.capped n) (noise_martingale h.brownian h.measurable) hc,?_⟩
    have hh := sampled (h.times n) hm (h.capped n) (square_martingale h.brownian h.measurable)
      (fun w => ((hc w).pow 2).sub (NNReal.continuous_coe.comp continuous_real_toNNReal))
    convert hh using 1
    funext t w
    rw [Real.coe_toNNReal _ (h.capped n t w).1]
    rfl

end Thesis.Angle

end
end

-- Source: Stage2/Radius.lean
/-! # The unique small-separation law of the Brownian angle experiment -/
@[expose] public section
noncomputable section
open Filter Topology Set Real MeasureTheory Thesis.Radius
open scoped ENNReal
namespace Thesis.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ} {E : ℝ → Experiment Ω}

def conditionalFamily (E : ℝ → Experiment Ω) (P : Measure Ω) (r : ℝ) :=
  (E r).process.conditional P

theorem angled_laws (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Driven P g (arctan r) (E r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Law P g (arctan r) (E r).process := by
  filter_upwards [self_mem_nhdsWithin,h] with r hr h'
  exact h'.law ⟨arctan_pos.mpr hr,(arctan_lt_pi_div_two r).trans (half_lt_self pi_pos)⟩

theorem approach (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Driven P g (arctan r) (E r)) {ρ : Measure ℝ}
    (hρ : LimitLaw g ρ) : Weak (conditionalFamily E P) ρ :=
  weak_enclosure (S := fun r => (E r).process) hg hg' (angled_laws h) hρ

theorem unique_on_unit {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ᵐ x ∂μ, x ∈ unit) (hn : ∀ᵐ x ∂ν, x ∈ unit)
    (he : ∀ f : ℝ → ℝ, ContinuousOn f unit → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ = ν := by
  apply unit_interval_unique hm hn
  intro k
  rw [← ofReal_integral_eq_lintegral_ofReal (power_integrable hm k)
        (hm.mono fun _ hx => pow_nonneg hx.1 k),
      ← ofReal_integral_eq_lintegral_ofReal (power_integrable hn k)
        (hn.mono fun _ hx => pow_nonneg hx.1 k),
      he (fun x => x^k) (continuousOn_id.pow k)]

theorem limit_unique (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Driven P g (arctan r) (E r)) :
    ∃! ρ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ unit) ∧ Weak (conditionalFamily E P) ρ := by
  obtain ⟨ρ,hρ,-⟩ := limit_exists_unique hg hg'
  have := hρ.prob
  have hs : ∀ᵐ y ∂ρ, y ∈ unit := hρ.support.mono fun _ hy => ⟨hy.1.le,hy.2⟩
  have hw := approach hg hg' h hρ
  refine ⟨ρ,⟨hρ.prob,hs,hw⟩,?_⟩
  rintro ν ⟨hn,hn',hν⟩
  exact unique_on_unit hn' hs fun f hf => tendsto_nhds_unique (hν f hf) (hw f hf)

/-- From the Brownian equation to a genuine limiting radius distribution.
No moments, stopped identities, or convergence in law are hypotheses. -/
theorem radius_from_brownian (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Driven P g (arctan r) (E r)) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < P (E r).process.event ∧
      IsProbabilityMeasure (conditionalFamily E P r)) ∧
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1) ∧
      Weak (conditionalFamily E P) ρ ∧ ∀ a : ℝ,
      (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta g a - 2)) ∂ρ) =
        if g / 2 < a ∧ a < Q g + 2/g then
          ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
            Real.Gamma (8/g^2-1))
        else ∞ := by
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), Law P g (arctan r) ((fun r => (E r).process) r) :=
    angled_laws h
  obtain ⟨ρ,hρ,-⟩ := limit_exists_unique hg hg'
  refine ⟨?_,ρ,hρ.prob,hρ.support,approach hg hg' h hρ,hρ.formula hg hg'⟩
  exact (positive_enclosure (S := fun r => (E r).process) hg hg' hl).and
    (conditional_prob (S := fun r => (E r).process) hg hg' hl)

end Thesis.Angle

end
end

-- Source: Stage2/Normalization.lean
/-!
# Enclosure normalization in §5.2.1

At zero discount the shifted product has real parameters s and 1+s.
Evaluate its endpoint, then use the exact small-separation factor for
the point 1 + i r. This determines the mass in the thesis convention.
-/
@[expose] public section
noncomputable section
open Filter Topology Set Real MeasureTheory Thesis.Exit Thesis.Radius
namespace Thesis.Angle

variable {s g : ℝ}

theorem zero_step (hs : 0 < s) (j : ℕ) :
    Z (s+j) (s*(1-s)) = ((1+(j:ℝ))*(2*s+j)/((s+j)*(1+s+j))) *
      Z (s+((j+1:ℕ):ℝ)) (s*(1-s)) := by
  rw [Nat.cast_succ,← add_assoc,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  have he := series_shift (show 0 < s+j by positivity) (s*(1-s))
  linear_combination he

theorem endpoint_gamma (hs : 0 < s) :
    Z s (s*(1-s)) = Gamma s * Gamma (1+s) / Gamma (2*s) := by
  have hN (n : ℕ) : Z s (s*(1-s)) =
      (∏ j ∈ Finset.range n, (1+(j:ℝ))*(2*s+j)/((s+j)*(1+s+j))) * Z (s+n) (s*(1-s)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ,mul_assoc,← zero_step hs n,← ih]
  have hlim := (balanced_product (s := s) (t := 1+s) (h := 2*s)
    (by ring) (by positivity)).mul ((Z_limit hs (s*(1-s))).comp (tendsto_add_atTop_nat 1))
  rw [mul_one] at hlim
  apply tendsto_nhds_unique _ hlim
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n => hN (n+1)

theorem factor_start {r : ℝ} (hr : 0 < r) :
    start r / r^2 = 1 / (2 * √(1+r^2) * (1+√(1+r^2))) := by
  unfold start coord
  rw [Real.cos_arctan]
  have he := Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)
  field_simp
  nlinarith only [he]

theorem start_scaled : Tendsto (fun r => start r / r^2) (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
  have hc : Continuous (fun r : ℝ => 1 / (2 * √(1+r^2) * (1+√(1+r^2)))) := by
    apply continuous_const.div (by fun_prop)
    intro r
    positivity
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [show (1:ℝ) / (2 * √(1+0^2) * (1+√(1+0^2))) = 1/4 by norm_num] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (factor_start hr).symm

def massConstant (h : ℝ) := Gamma ((h+1)/2) / (h * √π * Gamma (h/2))

theorem mass_gamma (hs : 0 < s) : (1/4:ℝ)^s / Z s (s*(1-s)) = massConstant (2*s) := by
  have hΓ := Gamma_pos_of_pos hs
  have hΓ' := Gamma_pos_of_pos (by positivity : 0 < 2*s)
  have he := Gamma_mul_Gamma_add_half s
  have hr : (2:ℝ)^(1-2*s) = 2*(1/4:ℝ)^s := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one,
      Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.div_rpow (by norm_num) (by norm_num),
      Real.one_rpow, show (2:ℝ)^(2:ℝ) = 4 by norm_num]
    ring
  rw [hr] at he
  rw [massConstant,show (2*s+1)/2 = s+1/2 by ring, show 2*s/2 = s by ring,
    endpoint_gamma hs,add_comm 1 s,Gamma_add_one hs.ne']
  field_simp
  rw [mul_comm s 2, show (2*s+1)/2 = s+1/2 by ring]
  linarith only [he]

theorem special : massConstant 2 = 1/4 := by
  have h := mass_gamma (s := 1) zero_lt_one
  rw [endpoint_gamma zero_lt_one,mul_one, show (1:ℝ)+1 = 2 by norm_num,
    Gamma_one,one_mul,div_self (Gamma_pos_of_pos (by norm_num : (0:ℝ)<2)).ne',
    div_one,Real.rpow_one] at h
  exact h.symm

theorem enclosure_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : 0 < g) (hg' : g < 2) {E : ℝ → Experiment Ω}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Driven P g (arctan r) (E r)) :
    Tendsto (fun r => r ^ (-(shape g)) * (P (E r).process.event).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 (massConstant (shape g))) := by
  let s := shape g / 2
  have hs : 0 < s := by unfold s; linarith [shape_gt hg hg']
  have he : 2*s = shape g := by unfold s; ring
  have h0 : param g 0 = s*(1-s) := by simp [param,s]
  have hlim := ((start_scaled.rpow_const (Or.inr hs.le)).mul
    ((H_zero hs (param g 0)).comp (start_limit.mono_right nhdsWithin_le_nhds))).div_const
    (Z s (param g 0))
  rw [mul_one, h0, mass_gamma hs, he] at hlim
  apply hlim.congr'
  filter_upwards [angled_laws h,self_mem_nhdsWithin] with r hr hp
  have hr0 : 0 < r := hp
  rw [hr.mass hg hg', F, h0, Real.rpow_neg hr0.le, Real.div_rpow (start_pos hp).1.le
    (sq_nonneg r), ← he, Real.rpow_mul hr0.le, Real.rpow_two,show 2*s/2 = s by ring,Function.comp_apply]
  change _ = _ * ((start r)^s * H s (s*(1-s)) (start r) / Z s (s*(1-s)))
  ring

/-- The endpoint-separation convention at κ = 8/3. -/
theorem enclosure_at_eight_thirds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hg : 0 < g) (hκ : g^2 = 8/3) {E : ℝ → Experiment Ω}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Driven P g (arctan r) (E r)) :
    Tendsto (fun r => r ^ (-(2:ℝ)) * (P (E r).process.event).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
  have hm := enclosure_mass hg (by nlinarith) h
  rwa [show shape g = 2 by unfold shape; rw [hκ]; norm_num,special] at hm

end Thesis.Angle

end
end
