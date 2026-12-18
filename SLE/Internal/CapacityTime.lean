module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SLE.Internal.AngleDiffusion

-- Source: Stage3/Field.lean
/-!
# A test function in half-plane capacity time

A point consists of the real part H of the unshifted Loewner map, its
imaginary part Y, the modulus J of its spatial derivative, and the
original Brownian driver W. Only the last coordinate is rough.
-/
@[expose] public section
noncomputable section
open Set Real Filter Topology Thesis.Angle
namespace Thesis.Chordal

abbrev Point := (ℝ × ℝ × ℝ) × ℝ
def H (p : Point) := p.1.1
def Y (p : Point) := p.1.2.1
def J (p : Point) := p.1.2.2
def W (p : Point) := p.2
def put (p : Point) (b : ℝ) : Point := (p.1,b)

def X (g : ℝ) (p : Point) := H p - g * W p
def theta (g : ℝ) (p : Point) := Loewner.angle (X g p) (Y p)
def U (r : ℝ) (p : Point) := -log (Y p / (r * J p))
def rate (g : ℝ) (p : Point) := Loewner.speed (X g p) (Y p)
def vx (g : ℝ) (p : Point) := 2 * X g p / ((X g p)^2 + (Y p)^2)
def vy (g : ℝ) (p : Point) := -2 * Y p / ((X g p)^2 + (Y p)^2)
def vj (g : ℝ) (p : Point) :=
  -2 * J p * ((X g p)^2 - (Y p)^2) / ((X g p)^2 + (Y p)^2)^2

def ax (g : ℝ) (p : Point) := -Y p / ((X g p)^2 + (Y p)^2)
def ay (g : ℝ) (p : Point) := X g p / ((X g p)^2 + (Y p)^2)
def axx (g : ℝ) (p : Point) := 2 * X g p * Y p / ((X g p)^2 + (Y p)^2)^2

def value (g r k : ℝ) (F : ℝ → ℝ) (p : Point) := disc k (U r p) * F (theta g p)
def linear (g r k : ℝ) (F : ℝ → ℝ) (p : Point) :=
  disc k (U r p) * (deriv F (theta g p) * (ax g p * (-g)))
def quad (g r k : ℝ) (F : ℝ → ℝ) (p : Point) :=
  disc k (U r p) *
    (deriv (deriv F) (theta g p) * (ax g p * (-g))^2 +
     deriv F (theta g p) * axx g p * g^2) / 2

/-- Differentiate in the three finite variation coordinates, holding
the Brownian argument of the test fixed at b. -/
def slow (g r k : ℝ) (F : ℝ → ℝ) (p : Point) (b : ℝ) :=
  disc k (U r p) * (deriv F (theta g (put p b)) *
    (ax g (put p b) * vx g p + ay g (put p b) * vy g p)
    - k * rate g p * F (theta g (put p b)))

variable {g k : ℝ} {F : ℝ → ℝ} {p : Point}

theorem inside (g : ℝ) (p : Point) : theta g p ∈ Ioo 0 π := by
  unfold theta Loewner.angle
  constructor <;> linarith [arctan_lt_pi_div_two (X g p/Y p),
    neg_pi_div_two_lt_arctan (X g p/Y p)]

theorem cancel (hf : Test g k F) (r : ℝ) (hy : 0 < Y p) :
    slow g r k F p (W p) + quad g r k F p = 0 := by
  obtain ⟨-,ha,hb⟩ := Loewner.coefficients g (X g p) hy
  rw [(Loewner.angle_xx _ hy).deriv,(Loewner.angle_x _ hy).deriv,
    (Loewner.angle_y _ hy).deriv] at ha
  rw [(Loewner.angle_x _ hy).deriv] at hb
  change vx g p * ax g p + vy g p * ay g p + g^2/2 * axx g p =
    rate g p * drift g (theta g p) at ha
  change (-g * ax g p)^2 = rate g p * (g/2)^2 at hb
  unfold slow quad
  rw [show put p (W p) = p from rfl, mul_comm (ax g p) (-g),hb]
  linear_combination disc k (U r p) * deriv F (theta g p) * ha +
    disc k (U r p) * rate g p * (hf.eqn _ (inside g p))

theorem noise_angle (g : ℝ) (b : ℝ) (hy : 0 < Y p) :
    HasDerivAt (fun w => theta g (put p w)) (ax g (put p b) * (-g)) b := by
  have hd : HasDerivAt (fun w => H p - g*w) (-g) b := by
    simpa using ((hasDerivAt_id' b).const_mul g).const_sub (H p)
  exact (Loewner.angle_x _ hy).comp b hd

theorem noise_first (hf : Test g k F) (r b : ℝ) (hy : 0 < Y p) :
    HasDerivAt (fun w => value g r k F (put p w)) (linear g r k F (put p b)) b :=
  ((hf.d1 _ (inside g (put p b))).comp b (noise_angle g b hy)).const_mul (disc k (U r p))

theorem noise_second (hf : Test g k F) (r b : ℝ) (hy : 0 < Y p) :
    HasDerivAt (fun w => linear g r k F (put p w)) (2 * quad g r k F (put p b)) b := by
  have hd : HasDerivAt (fun w => H p - g*w) (-g) b := by
    simpa using ((hasDerivAt_id' b).const_mul g).const_sub (H p)
  have hx : HasDerivAt (fun w => ax g (put p w)) (axx g (put p b) * (-g)) b := by
    apply ((Loewner.angle_xx _ hy).comp b hd).congr_of_eventuallyEq
    exact Eventually.of_forall fun w => (Loewner.angle_x _ hy).deriv.symm
  have h := (hf.d2 _ (inside g (put p b))).comp b (noise_angle g b hy)
  convert! (h.fun_mul (hx.mul_const (-g))).const_mul (disc k (U r p)) using 1
  simp only [Function.comp_apply,quad]
  change 2 * (_ * _ / 2) = disc k (U r (put p b)) * _
  ring

end Thesis.Chordal

end
end

-- Source: Stage3/ODE.lean
/-! # Differentiation along the finite variation coordinates -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

structure Orbit (g r : ℝ) (z : ℝ → Point) : Prop where
  cont : Continuous z
  start : z 0 = ((1,r,1),0)
  height : ∀ t, 0 ≤ t → 0 < Y (z t)
  jac : ∀ t, 0 ≤ t → 0 < J (z t)
  real : ∀ t, 0 < t → HasDerivAt (H ∘ z) (vx g (z t)) t
  imag : ∀ t, 0 < t → HasDerivAt (Y ∘ z) (vy g (z t)) t
  modulus : ∀ t, 0 < t → HasDerivAt (J ∘ z) (vj g (z t)) t

variable {g r k t : ℝ} {F : ℝ → ℝ} {z : ℝ → Point}

theorem Orbit.clock (h : Orbit g r z) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (U r ∘ z) (rate g (z t)) t :=
  Loewner.clock_rate (Y := Y ∘ z) (J := J ∘ z) (x := X g (z t)) hr
    (h.height t ht.le) (h.jac t ht.le) (h.imag t ht) (h.modulus t ht)

theorem Orbit.clock_zero (h : Orbit g r z) (hr : 0 < r) : U r (z 0) = 0 := by
  rw [h.start]
  simp [U,Y,J,hr.ne']

theorem Orbit.clock_cont (h : Orbit g r z) (hr : 0 < r) : ContinuousOn (U r ∘ z) (Ici 0) := by
  have hy : Continuous (Y ∘ z) := h.cont.fst.snd.fst
  have hj : Continuous (J ∘ z) := h.cont.fst.snd.snd
  exact ((hy.continuousOn.div (continuousOn_const.mul hj.continuousOn)
    (fun t ht => (mul_pos hr (h.jac t ht)).ne')).log (fun t ht =>
      (div_pos (h.height t ht) (mul_pos hr (h.jac t ht))).ne')).neg

theorem Orbit.clock_mono (h : Orbit g r z) (hr : 0 < r) :
    MonotoneOn (U r ∘ z) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (h.clock_cont hr) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (h.clock hr ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(h.clock hr ht).deriv]
    exact (Loewner.coefficients g (X g (z t)) (h.height t (le_of_lt ht))).1.le

theorem Orbit.frozen (h : Orbit g r z) (ht : 0 < t) (b : ℝ) :
    HasDerivAt (fun s => theta g (put (z s) b))
      (ax g (put (z t) b) * vx g (z t) + ay g (put (z t) b) * vy g (z t)) t := by
  have hy := h.height t ht.le
  have hx := (h.real t ht).sub_const (g*b)
  convert! ((hx.div (h.imag t ht) hy.ne').arctan.const_sub (π/2)) using 1
  simp only [ax,ay,X,put,W,Y,H, Function.comp_apply,Pi.div_apply] at hy ⊢
  field_simp
  ring

theorem Orbit.slow_deriv (h : Orbit g r z) (hr : 0 < r) (hf : Test g k F)
    (ht : 0 < t) (b : ℝ) :
    HasDerivAt (fun s => value g r k F (put (z s) b)) (slow g r k F (z t) b) t := by
  have hc := (disc_deriv k _).comp t (h.clock hr ht)
  have ha := (hf.d1 _ (inside _ _)).comp t (h.frozen ht b)
  convert! hc.fun_mul ha using 1
  simp only [Function.comp_apply,slow]
  ring

theorem Orbit.slow_step (h : Orbit g r z) (hr : 0 < r) (hf : Test g k F)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (b : ℝ) :
    ∃ v ∈ Icc s t, value g r k F (put (z t) b) - value g r k F (put (z s) b) =
      slow g r k F (z v) b * (t - s) := by
  rcases hst.eq_or_lt with he|he
  · subst t; exact ⟨s,⟨le_rfl,le_rfl⟩, by ring⟩
  have hc : ContinuousOn (fun u => value g r k F (put (z u) b)) (Icc s t) := by
    have hx : Continuous (fun u => H (z u) - g*b) := h.cont.fst.fst.sub continuous_const
    have hy : Continuous (Y ∘ z) := h.cont.fst.snd.fst
    have ha : ContinuousOn (fun u => theta g (put (z u) b)) (Icc s t) :=
      continuousOn_const.sub (continuous_arctan.comp_continuousOn
        (hx.continuousOn.div hy.continuousOn (fun u hu => (h.height u (hs.trans hu.1)).ne')))
    exact (show Continuous (disc k) by unfold disc; fun_prop).comp_continuousOn
      ((h.clock_cont hr).mono (show Icc s t ⊆ Ici (0:ℝ) from fun _ hu => hs.trans hu.1)) |>.mul (hf.cont.comp_continuousOn ha)
  obtain ⟨v,hv,hh⟩ := exists_hasDerivAt_eq_slope _ (fun u => slow g r k F (z u) b) he hc
    (fun u hu => h.slow_deriv hr hf (hs.trans_lt hu.1) b)
  exact ⟨v,Ioo_subset_Icc_self hv, ((eq_div_iff (sub_ne_zero.mpr he.ne')).mp hh).symm⟩

end Thesis.Chordal

end
end

-- Source: Stage3/Increment.lean
/-! # An exact step with the Brownian argument frozen -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

variable {g r k : ℝ} {F : ℝ → ℝ} {p : Point} {z : ℝ → Point}

theorem second_order {f d q : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hq : ∀ x, HasDerivAt d (2*q x) x) (x y : ℝ) :
    ∃ c ∈ uIcc x y, f y = f x + d x * (y-x) + q c * (y-x)^2 := by
  by_cases he : x = y
  · subst y; exact ⟨x,left_mem_uIcc,by ring⟩
  have hxy : min x y < max x y := by grind
  let a := fun z => f z + (y-z)*d z
  have ha (z : ℝ) : HasDerivAt a ((y-z)*(2*q z)) z := by
    convert (hd z).add (((hasDerivAt_id' z).const_sub y).mul (hq z)) using 1
    simp
  have hb (z : ℝ) : HasDerivAt (fun t => (y-t)^2) (-2*(y-z)) z := by
    convert ((hasDerivAt_id' z).const_sub y).pow 2 using 1
    simp
  obtain ⟨c,hc,hc'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope a _ hxy
    (fun z _ => (ha z).continuousAt.continuousWithinAt) (fun z _ => ha z)
    (fun t => (y-t)^2) _ (by fun_prop) (fun z _ => hb z)
  refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
  have hn : y-c ≠ 0 := sub_ne_zero.mpr (by grind)
  apply mul_left_cancel₀ hn
  dsimp [a] at hc'
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h] at hc'
    linear_combination hc'/2
  · rw [min_eq_right h, max_eq_left h] at hc'
    linear_combination -hc'/2

def bet (g r k : ℝ) (F : ℝ → ℝ) (p q : Point) (dt : ℝ) :=
  linear g r k F p * (W q - W p) + quad g r k F p * ((W q - W p)^2 - dt)

def rem (g r k : ℝ) (F : ℝ → ℝ) (p q : Point) (dt : ℝ) :=
  value g r k F q - value g r k F p - bet g r k F p q dt

theorem Orbit.increment (h : Orbit g r z) (hr : 0 < r) (hf : Test g k F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ v ∈ Icc s t, ∃ c ∈ uIcc (W (z s)) (W (z t)),
    rem g r k F (z s) (z t) (t-s) =
      (slow g r k F (z v) (W (z t)) - slow g r k F (z s) (W (z s))) * (t-s) +
      (quad g r k F (put (z s) c) - quad g r k F (z s)) * (W (z t) - W (z s))^2 := by
  obtain ⟨v,hv,he⟩ := h.slow_step hr hf hs hst (W (z t))
  obtain ⟨c,hc,he'⟩ := second_order
    (fun b => noise_first hf r b (h.height s hs))
    (fun b => noise_second hf r b (h.height s hs)) (W (z s)) (W (z t))
  rw [show put (z t) (W (z t)) = z t from rfl] at he
  rw [show put (z s) (W (z s)) = z s from rfl] at he'
  refine ⟨v,hv,c,hc,?_⟩
  unfold rem bet
  linear_combination he + he' + (t-s) * cancel hf r (h.height s hs)

theorem remainder_le {A B T D ε : ℝ} (ha : |A| ≤ ε) (hb : |B| ≤ ε) (ht : 0 ≤ T) :
    |A*T + B*D^2| ≤ ε * (T + D^2) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul,abs_of_nonneg ht,abs_of_nonneg (sq_nonneg D),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha ht)
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

end Thesis.Chordal

end
end

-- Source: Stage3/Compact.lean
/-! # Uniform estimates away from the real axis -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

def region (c : ℝ) : Set Point :=
  (Icc (-1/c) (1/c) ×ˢ Icc c (1/c) ×ˢ Icc c (1/c)) ×ˢ Icc (-1/c) (1/c)

def extended (c : ℝ) := region c ×ˢ Icc (-1/c) (1/c)

theorem compact_region (c : ℝ) : IsCompact (region c) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc

theorem compact_extended (c : ℝ) : IsCompact (extended c) :=
  (compact_region c).prod isCompact_Icc

variable {g r k c : ℝ} {F : ℝ → ℝ} {z : ℝ → Point}

theorem arg_cont (g : ℝ) {p : Point} (hy : 0 < Y p) : ContinuousAt (theta g) p := by
  unfold theta Loewner.angle X H W Y
  unfold Y at hy
  fun_prop (disch := positivity)

theorem test_cont (hf : Test g k F) (hg : 0 < g)
    (p : Point) :
    ContinuousAt (deriv F) (theta g p) ∧ ContinuousAt (deriv (deriv F)) (theta g p) :=
  ⟨(hf.d2 _ (inside g p)).continuousAt,
    (hf.second hg).continuousAt (isOpen_Ioo.mem_nhds (inside g p))⟩

theorem U_cont (hr : 0 < r) {p : Point} (hy : 0 < Y p) (hj : 0 < J p) :
    ContinuousAt (U r) p := by
  unfold U Y J
  unfold Y at hy
  unfold J at hj
  fun_prop (disch := positivity)

theorem pay_cont (hf : Test g k F) (hg : 0 < g) (hr : 0 < r) (hc : 0 < c) :
    ContinuousOn (value g r k F) (region c) ∧ ContinuousOn (linear g r k F) (region c) ∧
    ContinuousOn (quad g r k F) (region c) := by
  have aux (p : Point) (hp : p ∈ region c) :
      ContinuousAt (value g r k F) p ∧ ContinuousAt (linear g r k F) p ∧
      ContinuousAt (quad g r k F) p := by
    have hy : 0 < Y p := hc.trans_le hp.1.2.1.1
    have hu := U_cont hr hy (hc.trans_le hp.1.2.2.1)
    have ht := arg_cont g hy
    obtain ⟨h₁,h₂⟩ := test_cont hf hg p
    have h₀ := hf.cont
    have hx : ContinuousAt (ax g) p := by
      unfold ax X H W Y
      unfold Y at hy
      fun_prop (disch := positivity)
    have hxx : ContinuousAt (axx g) p := by
      unfold axx X H W Y
      unfold Y at hy
      fun_prop (disch := positivity)
    unfold value linear quad disc
    exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  exact ⟨fun p hp => (aux p hp).1.continuousWithinAt,
    fun p hp => (aux p hp).2.1.continuousWithinAt,
    fun p hp => (aux p hp).2.2.continuousWithinAt⟩

def driftTerm (g r k : ℝ) (F : ℝ → ℝ) (u : Point × ℝ) := slow g r k F u.1 u.2

theorem slow_cont (hf : Test g k F) (hr : 0 < r) (hc : 0 < c) :
    ContinuousOn (driftTerm g r k F) (extended c) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  have hy : 0 < Y u.1 := hc.trans_le hu.1.1.2.1.1
  have hu' := U_cont hr hy (hc.trans_le hu.1.1.2.2.1)
  have ht := arg_cont g (p := put u.1 u.2) hy
  have h₁ := (hf.d2 _ (inside g (put u.1 u.2))).continuousAt
  have h₀ := hf.cont
  have ha : ContinuousAt (ax g) (put u.1 u.2) := by
    unfold ax X H W Y
    unfold Y at hy
    simp only [put]
    fun_prop (disch := positivity)
  have hb : ContinuousAt (ay g) (put u.1 u.2) := by
    unfold ay X H W Y
    unfold Y at hy
    simp only [put]
    fun_prop (disch := positivity)
  have hv : ContinuousAt (vx g) u.1 := by
    unfold vx X H W Y
    unfold Y at hy
    fun_prop (disch := positivity)
  have hd : ContinuousAt (vy g) u.1 := by
    unfold vy X H W Y
    unfold Y at hy
    fun_prop (disch := positivity)
  have hs : ContinuousAt (rate g) u.1 := by
    unfold rate Loewner.speed X H W Y
    unfold Y at hy
    fun_prop (disch := positivity)
  have hm : Continuous (fun v : Point × ℝ => put v.1 v.2) := by unfold put; fun_prop
  unfold driftTerm slow disc
  fun_prop

end Thesis.Chordal

end
end

-- Source: Stage3/Control.lean
/-! # Small errors for stopped capacity paths -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

open Metric

structure Run (g r c : ℝ) (z : ℝ → Point) (T : ℝ → ℝ) : Prop where
  path : Orbit g r z
  cont : ContinuousOn T unit
  mono : MonotoneOn T unit
  initial : T 0 = 0
  bound : ∀ t ∈ Icc 0 (T 1), z t ∈ region c

variable {g r k c s t : ℝ} {F : ℝ → ℝ} {z : ℝ → Point} {T : ℝ → ℝ}

theorem Run.range (h : Run g r c z T) (hs : s ∈ unit) : T s ∈ Icc 0 (T 1) :=
  ⟨h.initial ▸ h.mono (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩) hs hs.1,
   h.mono hs ⟨zero_le_one,le_rfl⟩ hs.2⟩

def expense (z : ℝ → Point) (T : ℝ → ℝ) (s t : ℝ) :=
  cost T (W ∘ z ∘ T) s t
def error (g r k : ℝ) (F : ℝ → ℝ) (z : ℝ → Point) (T : ℝ → ℝ) (s t : ℝ) :=
  rem g r k F (z (T s)) (z (T t)) (T t - T s)

theorem Run.step (h : Run g r c z T) (hr : 0 < r) (hf : Test g k F)
    (hs : s ∈ unit) (ht : t ∈ unit) (hst : s ≤ t) {ε : ℝ}
    (ha : ∀ v ∈ Icc (T s) (T t), (z v,W (z (T t))) ∈ extended c →
      |slow g r k F (z v) (W (z (T t))) - slow g r k F (z (T s)) (W (z (T s)))| ≤ ε)
    (hb : ∀ b ∈ uIcc (W (z (T s))) (W (z (T t))), put (z (T s)) b ∈ region c →
      |quad g r k F (put (z (T s)) b) - quad g r k F (z (T s))| ≤ ε) :
    |error g r k F z T s t| ≤ ε * expense z T s t := by
  have hst' := h.mono hs ht hst
  obtain ⟨v,hv,b,hb',he⟩ := h.path.increment hr hf (h.range hs).1 hst'
  have hp := h.bound _ (h.range hs)
  have hq := h.bound _ (h.range ht)
  have hv' := h.bound v (Icc_subset_Icc (h.range hs).1 (h.range ht).2 hv)
  unfold error
  rw [he]
  exact remainder_le (ha v hv ⟨hv',hq.2⟩)
    (hb b hb' ⟨hp.1, uIcc_subset_Icc hp.2 hq.2 hb'⟩) (sub_nonneg.mpr hst')

theorem Run.fine (h : Run g r c z T) (hg : 0 < g) (hr : 0 < r) (hc : 0 < c)
    (hf : Test g k F) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ unit, ∀ t ∈ unit, s ≤ t → dist s t < δ →
    |error g r k F z T s t| ≤ ε * expense z T s t := by
  obtain ⟨i,hi,ha⟩ := uniformContinuousOn_iff.mp
    ((compact_extended c).uniformContinuousOn_of_continuous (slow_cont hf hr hc)) ε he
  obtain ⟨j,hj,hb⟩ := uniformContinuousOn_iff.mp
    ((compact_region c).uniformContinuousOn_of_continuous (pay_cont hf hg hr hc).2.2) ε he
  obtain ⟨l,hl,hd⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (h.path.cont.continuousOn (s := Icc 0 (T 1)))) (min i j) (lt_min hi hj)
  obtain ⟨δ,hδ,hT⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cont) l hl
  refine ⟨δ,hδ,?_⟩
  intro s hs t ht hst hδ'
  have hts := hT _ hs _ ht hδ'
  have hw : dist (W (z (T s))) (W (z (T t))) < min i j :=
    (le_max_right _ _).trans_lt (show max (dist (z (T s)).1 (z (T t)).1)
      (dist (W (z (T s))) (W (z (T t)))) < _ from by
        simpa only [Prod.dist_eq,W] using hd _ (h.range hs) _ (h.range ht) hts)
  have hp := h.bound _ (h.range hs)
  apply h.step hr hf hs ht hst
  · intro v hv hv'
    have hv₁ := dist_left_le_of_mem_uIcc (show v ∈ uIcc (T s) (T t) by
      rwa [uIcc_of_le (h.mono hs ht hst)])
    have hv₂ := hd _ (h.range hs) _ (Icc_subset_Icc (h.range hs).1 (h.range ht).2 hv)
      (hv₁.trans_lt hts)
    have ha' := ha (z v,W (z (T t))) hv' (z (T s),W (z (T s))) ⟨hp,hp.2⟩
      (by rw [dist_comm,Prod.dist_eq]; exact max_lt (lt_min_iff.mp hv₂).1 (lt_min_iff.mp hw).1)
    exact (Real.dist_eq _ _ ▸ ha'.le)
  · intro b hb' hbb
    have hd' := (dist_left_le_of_mem_uIcc hb').trans_lt (lt_min_iff.mp hw).2
    have hh : dist (put (z (T s)) b) (z (T s)) < j := by
      rw [dist_comm,Prod.dist_eq]
      exact max_lt (by simp [put,hj]) hd'
    have hb₁ := hb _ hbb _ hp hh
    rw [← Real.dist_eq]
    exact hb₁.le

end Thesis.Chordal

end
end

-- Source: Stage3/Partition.lean
/-! # Accumulated error on a deterministic mesh of the stopped path -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

open Finset

def residual (g r k : ℝ) (F : ℝ → ℝ) (z : ℝ → Point) (T : ℝ → ℝ) (n : ℕ) :=
  (value g r k F (z (T 1)) - value g r k F (z (T 0))) -
    ∑ i ∈ range (n+1), bet g r k F (z (T (node n i))) (z (T (node n (i+1))))
      (T (node n (i+1)) - T (node n i))

variable {g r k c C : ℝ} {F : ℝ → ℝ} {z : ℝ → Point} {T : ℝ → ℝ}

theorem residual_le (n : ℕ) (he : ∀ i < n+1, |error g r k F z T (node n i) (node n (i+1))| ≤
    C * expense z T (node n i) (node n (i+1))) :
    |residual g r k F z T n| ≤ C * mass T (W ∘ z ∘ T) n (n+1) := by
  have ht : (∑ i ∈ range (n+1), error g r k F z T (node n i) (node n (i+1))) =
      residual g r k F z T n := by
    unfold error rem residual
    rw [sum_sub_distrib, sum_range_sub (fun i => value g r k F (z (T (node n i)))),
      node_zero,node_last]
  rw [← ht,mass,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => he i (mem_range.mp hi))

theorem oscillation {α : Type*} [TopologicalSpace α] {K : Set α} (h : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ q ∈ K, |f p - f q| ≤ C := by
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn hf
  refine ⟨|C|+|C|,by positivity,fun p hp q hq => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add ((hC p hp).trans (le_abs_self _))
    ((hC q hq).trans (le_abs_self _)))

theorem partition_bound (hg : 0 < g) (hr : 0 < r) (hc : 0 < c) (hf : Test g k F) :
    ∃ C, 0 ≤ C ∧ ∀ z T, Run g r c z T →
      Controlled (residual g r k F z T) (fun n => mass T (W ∘ z ∘ T) n (n+1)) C := by
  obtain ⟨A,hA,ha⟩ := oscillation (compact_extended c) (slow_cont hf hr hc)
  obtain ⟨B,hB,hb⟩ := oscillation (compact_region c) (pay_cont hf hg hr hc).2.2
  refine ⟨max A B,le_max_of_le_left hA,fun z T h => ⟨?_,?_⟩⟩
  · intro n
    refine ⟨?_,residual_le _ ?_⟩
    · apply sum_nonneg
      intro i hi
      have hi' := mem_range.mp hi
      exact add_nonneg (sub_nonneg.mpr
        (h.mono (node_mem hi'.le) (node_mem hi') (node_mono n i.le_succ))) (sq_nonneg _)
    · intro i hi
      have hp := h.bound _ (h.range (node_mem hi.le))
      refine h.step hr hf (node_mem hi.le) (node_mem hi) (node_mono n i.le_succ) ?_ ?_
      · intro v _ hv
        exact (ha _ hv (_,W (z (T (node n i)))) ⟨hp,hp.2⟩).trans (le_max_left _ _)
      · intro b _ hbb
        exact (hb _ hbb _ hp).trans (le_max_right _ _)
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := h.fine hg hr hc hf hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn
    exact residual_le n fun i hi => hd _ (node_mem hi.le) _ (node_mem hi)
      (node_mono n i.le_succ) (by rwa [mesh_size])

end Thesis.Chordal

end
end

-- Source: Stage3/Ito.lean
/-! # The stopped Loewner expectation identity in capacity time -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ m} {g r k c L : ℝ} {F : ℝ → ℝ}
    {z : ℝ → Ω → Point} {T : ℝ → Ω → ℝ} {s t : ℝ}

def observe (z : ℝ → Ω → Point) (T : ℝ → Ω → ℝ) (t : ℝ) (w : Ω) := z (T t w) w
def noise (z : ℝ → Ω → Point) (T : ℝ → Ω → ℝ) (t : ℝ) (w : Ω) := W (observe z T t w)

/-- The constant angle π/2 with zero diffusion is a way to specialize
the Stage 2 quadratic-sum estimate to the stopped driver and its clock.
The actual Loewner angle is computed separately in the test function. -/
structure Piece (P : Measure Ω) (ℱ : Filtration ℝ m) (g r c L : ℝ)
    (z : ℝ → Ω → Point) (T : ℝ → Ω → ℝ) : Prop where
  compact : 0 < c
  adapted : ∀ t, Measurable[ℱ t] (observe z T t)
  paths : ∀ᵐ w ∂P, Run g r c (fun t => z t w) (fun t => T t w)
  driving : Window P ℱ 0 (π/2) (π/2) L (fun _ _ => π/2) T (noise z T)

theorem Piece.bound (h : Piece P ℱ g r c L z T) (hs : s ∈ unit)
    {f : Point → ℝ} (hc : ContinuousOn f (region c)) :
    ∃ C, ∀ᵐ w ∂P, |f (observe z T s w)| ≤ C := by
  obtain ⟨C,hC⟩ := (compact_region c).exists_bound_of_continuousOn hc
  exact ⟨C,h.paths.mono fun w hw => by
    rw [← Real.norm_eq_abs]; exact hC _ (hw.bound _ (hw.range hs))⟩

theorem weights_measurable (hf : Test g k F) (r : ℝ) :
    Measurable (value g r k F) ∧ Measurable (linear g r k F) ∧ Measurable (quad g r k F) := by
  have ha : Measurable (theta g) := by unfold theta Loewner.angle X H W Y; fun_prop
  have ht : Measurable (U r) := by unfold U Y J; fun_prop
  have hx : Measurable (ax g) := by unfold ax X W H Y; fun_prop
  have hxx : Measurable (axx g) := by unfold axx X W H Y; fun_prop
  have h₀ := hf.cont
  unfold value linear quad disc
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

variable [IsProbabilityMeasure P]

theorem Piece.fair (h : Piece P ℱ g r c L z T) (hg : 0 < g) (hr : 0 < r)
    (hf : Test g k F) (hs : s ∈ unit) (hst : s ≤ t) :
    Fair P (fun w => bet g r k F (observe z T s w) (observe z T t w) (T t w - T s w)) := by
  obtain ⟨-,hl,hq⟩ := pay_cont hf hg hr h.compact
  obtain ⟨-,hm,hm'⟩ := weights_measurable hf r
  obtain ⟨A,ha⟩ := h.bound hs hl
  obtain ⟨B,hb⟩ := h.bound hs hq
  exact (fair_increment h.driving.mart hst (hm.comp (h.adapted s)) ha).add
    (h.driving.center hs hst (hm'.comp (h.adapted s)) hb)

theorem Piece.integrable (h : Piece P ℱ g r c L z T) (hg : 0 < g) (hr : 0 < r)
    (hf : Test g k F) (hs : s ∈ unit) :
    Integrable (fun w => value g r k F (observe z T s w)) P := by
  obtain ⟨C,hC⟩ := h.bound hs (pay_cont hf hg hr h.compact).1
  apply (integrable_const (μ := P) C).mono'
    (((weights_measurable hf r).1.comp ((h.adapted s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable)
  simpa only [Real.norm_eq_abs,Function.comp_apply] using hC

theorem Piece.expectation (h : Piece P ℱ g r c L z T) (hg : 0 < g) (hr : 0 < r)
    (hf : Test g k F) :
    (∫ w, value g r k F (observe z T 1 w) ∂P) = F (arctan r) := by
  let D := fun (n : ℕ) w => residual g r k F (fun t => z t w) (fun t => T t w) n
  let V := fun t w => value g r k F (observe z T t w)
  have h1 : Integrable (V 1) P := h.integrable hg hr hf ⟨zero_le_one,le_rfl⟩
  have h0 : Integrable (V 0) P := h.integrable hg hr hf ⟨le_rfl,zero_le_one⟩
  have he : (∫ w, V 0 w ∂P) = F (arctan r) := by
    have hh : V 0 =ᵐ[P] fun _ => F (arctan r) := by
      filter_upwards [h.paths] with w hw
      have hs : observe z T 0 w = ((1,r,1),0) := by
        rw [observe, show T 0 w = 0 from hw.initial]
        exact hw.path.start
      simp [V,hs,value,disc,U,theta,X,H,Y,J,W,hr.ne',Loewner.start_angle hr]
    rw [integral_congr_ae hh]
    simp
  have hd (n : ℕ) : Integrable (D n) P ∧
      (∫ w, D n w ∂P) = (∫ w, V 1 w ∂P) - F (arctan r) := by
    let G := fun (i : ℕ) w => bet g r k F (observe z T (node n i) w)
      (observe z T (node n (i+1)) w) (T (node n (i+1)) w - T (node n i) w)
    have hh := Fair.sum (P := P) (V := G) (n := n+1) (fun i hi =>
      h.fair hg hr hf (node_mem (Finset.mem_range.mp hi).le) (node_mono n i.le_succ))
    refine ⟨(h1.sub h0).sub hh.int, ?_⟩
    change (∫ w, ((V 1 - V 0) w - ∑ i ∈ Finset.range (n+1), G i w) ∂P) = _
    rw [integral_sub (h1.sub h0) hh.int,hh.mean,sub_zero]
    simp only [Pi.sub_apply]
    rw [integral_sub h1 h0,he]
  obtain ⟨C,hC,hh⟩ := partition_bound hg hr h.compact hf
  apply sub_eq_zero.mp
  exact zero_of_controlled (fun n => (hd n).1) (fun n => (hd n).2)
    (fun n => (h.driving.mean_bound n).1) h.driving.variance hC
    (h.paths.mono fun _ hw => hh _ _ hw)

end Thesis.Chordal

end
end

-- Source: Stage3/Localization.lean
/-! # Compact exhaustion in the half-plane -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

def margin (p : Point) := min (min (Y p) (J p)) (1/(1+‖p‖))
def threshold (r : ℝ) (n : ℕ) := min (margin ((1,r,1),0)) (layer n)

theorem margin_cont : Continuous margin := by
  unfold margin Y J
  fun_prop (disch := intro x; positivity)

theorem strip_margin (p : Point) : strip (margin p) = margin p := by
  have h : margin p ≤ 1 := (min_le_right _ _).trans
    (div_le_self zero_le_one (le_add_of_nonneg_right (norm_nonneg _)))
  exact min_eq_left (by linarith [Real.two_le_pi])

theorem threshold_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < threshold r n := by
  unfold threshold margin layer Y J
  simp only
  positivity

theorem margin_region {c : ℝ} (hc : 0 < c) {p : Point} (hp : c ≤ margin p) :
    p ∈ region c := by
  obtain ⟨⟨hy,hj⟩,hn⟩ := show (c ≤ Y p ∧ c ≤ J p) ∧ c ≤ 1/(1+‖p‖) by
    simpa only [margin,le_min_iff] using hp
  have h : ‖p‖ ≤ 1/c := by
    rw [le_div_iff₀ hc]
    linarith [(le_div_iff₀ (by positivity : 0 < 1+‖p‖)).mp hn]
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at h
  unfold region
  rw [neg_div]
  exact ⟨⟨abs_le.mp h.1.1,⟨hy,(abs_le.mp h.1.2.1).2⟩,
    ⟨hj,(abs_le.mp h.1.2.2).2⟩⟩,abs_le.mp h.2⟩

variable {g r : ℝ} {z : ℝ → Point}

def localTime (z : ℝ → Point) (n : ℕ) := first (margin ∘ z) n

theorem Orbit.local_bound (h : Orbit g r z) (hr : 0 < r) (n : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 (localTime z n)) : z s ∈ region (threshold r n) := by
  apply margin_region (threshold_pos hr n)
  have hm := first_interior (margin_cont.comp h.cont) n hs
  simpa only [Function.comp_apply, strip_margin, h.start,threshold] using hm

theorem Orbit.exhaust (h : Orbit g r z) : Tendsto (localTime z) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  by_cases hb : b ≤ 0
  · exact Eventually.of_forall fun n =>
      hb.trans (first_bounds (margin_cont.comp h.cont) n).1
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_of_not_ge hb)) (margin_cont.comp h.cont).continuousOn
  have hu' : 0 < margin (z u) :=
    lt_min (lt_min (h.height u hu.1) (h.jac u hu.1)) (by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop b),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hu')] with n hn hs
  by_contra! he
  obtain ⟨v,hv,hv'⟩ := (first_iff (margin_cont.comp h.cont) hn).mp he.le
  rw [Function.comp_apply,strip_margin] at hv'
  exact hs.not_ge ((hmin hv).trans hv')

theorem Orbit.run (h : Orbit g r z) (hr : 0 < r) (n : ℕ) :
    Run g r (threshold r n) z (atStop n (localTime z n)) := by
  have hb := first_bounds (margin_cont.comp h.cont) n
  refine ⟨h,by unfold atStop; fun_prop,fun _ _ _ _ hst =>
    min_le_min (mul_le_mul_of_nonneg_right (max_le_max_right _ hst)
      (Nat.cast_nonneg _)) le_rfl, stop_zero hb.1,?_⟩
  rw [stop_one (show localTime z n ≤ n from hb.2)]
  exact fun _ ht => h.local_bound hr n ht

end Thesis.Chordal

end
end

-- Source: Stage3/Chain.lean
/-! # The Brownian Loewner evolution at a marked point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling ProbabilityTheory
namespace Thesis.Chordal

open scoped NNReal

structure Chain (Ω : Type*) where
  driver : ℝ≥0 → Ω → ℝ
  coords : ℝ → Ω → ℝ × ℝ × ℝ

variable {Ω : Type*}

def Chain.point (e : Chain Ω) (t : ℝ) (w : Ω) : Point := (e.coords t w,raw e.driver t w)
def Chain.stop (e : Chain Ω) (n : ℕ) (w : Ω) := localTime (fun t => e.point t w) n
def Chain.T (e : Chain Ω) (n : ℕ) (t : ℝ) (w : Ω) := atStop n (e.stop n w) t

variable [m : MeasurableSpace Ω] {e : Chain Ω} {P : Measure Ω} {g r : ℝ}

/-- Brownian motion and the ordinary forward Loewner differential equations.
The trajectory is assumed to be defined at the marked point for all finite
times. Values at negative indices are only used for filtration bookkeeping. -/
structure System (P : Measure Ω) (g r : ℝ) (e : Chain Ω) : Prop where
  measurable : ∀ t, Measurable (e.driver t)
  brownian : IsBrownianReal e.driver P
  cont : ∀ w, Continuous (fun t => e.point t w)
  adapted : StronglyAdapted (past e.driver measurable) e.point
  equation : ∀ᵐ w ∂P, Orbit g r (fun t => e.point t w)

theorem System.stop_bound (h : System P g r e) (n : ℕ) (w : Ω) :
    e.stop n w ∈ Icc 0 (n:ℝ) :=
  first_bounds (margin_cont.comp (h.cont w)) n

theorem System.times (h : System P g r e) (n : ℕ) (t : ℝ) :
    IsStoppingTime (past e.driver h.measurable) (time (e.T n t)) := by
  have ha : StronglyAdapted (past e.driver h.measurable) (fun t w => margin (e.point t w)) :=
    fun t => (margin_cont.measurable.comp (h.adapted t).measurable).stronglyMeasurable
  have hs := (stopping_gate ha (fun w => margin_cont.comp (h.cont w)) n).min_const
    (max t 0 * (n:ℝ))
  intro s
  simpa only [time,Chain.T,Chain.stop,localTime,gate,Function.comp_def,
    atStop,min_comm,WithTop.coe_min] using hs s

theorem System.capped (h : System P g r e) (n : ℕ) (t : ℝ) (w : Ω) :
    e.T n t w ∈ Icc 0 (n:ℝ) := by
  have hb := h.stop_bound n w
  exact ⟨le_min (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) hb.1,
    (min_le_right _ _).trans hb.2⟩

omit m in
theorem Chain.mono (e : Chain Ω) (n : ℕ) (w : Ω) : Monotone (fun t => e.T n t w) :=
  fun _ _ hle => min_le_min
    (mul_le_mul_of_nonneg_right (max_le_max_right _ hle) (Nat.cast_nonneg _)) le_rfl

def Chain.truncation (e : Chain Ω) (n : ℕ) (V : Ω → ℝ) (t : ℝ) (w : Ω) :=
  min (e.T n t w) (V w)

omit m in
theorem Chain.trunc_mono (e : Chain Ω) (n : ℕ) (V : Ω → ℝ) (w : Ω) :
    Monotone (fun t => e.truncation n V t w) :=
  fun _ _ hle => min_le_min (e.mono n w hle) le_rfl

variable {V : Ω → ℝ}

theorem System.trunc_times (h : System P g r e) (n : ℕ)
    (hv : IsStoppingTime (past e.driver h.measurable) (time V)) (t : ℝ) :
    IsStoppingTime (past e.driver h.measurable) (time (e.truncation n V t)) := by
  intro s
  simpa only [time,Chain.truncation,WithTop.coe_min] using ((h.times n t).min hv) s

theorem System.trunc_cap (h : System P g r e) (n : ℕ) (hv : ∀ w, 0 ≤ V w) (t : ℝ) (w : Ω) :
    e.truncation n V t w ∈ Icc 0 (n:ℝ) :=
  ⟨le_min (h.capped n t w).1 (hv w),(min_le_left _ _).trans (h.capped n t w).2⟩

theorem System.runs (h : System P g r e) (hr : 0 < r) (n : ℕ) (hp : ∀ w, 0 ≤ V w) :
    ∀ᵐ w ∂P, Run g r (threshold r n) (fun t => e.point t w) (fun t => e.truncation n V t w) := by
  filter_upwards [h.equation] with w hw
  have h0 : e.T n 0 w = 0 := stop_zero (h.stop_bound n w).1
  exact ⟨hw,by unfold Chain.truncation Chain.T atStop; fun_prop,
    (e.trunc_mono n V w).monotoneOn _, (congrArg (fun x => min x (V w)) h0).trans
      (min_eq_left (hp w)), fun _ ht => (hw.run hr n).bound _
        ⟨ht.1,ht.2.trans (min_le_left _ _)⟩⟩

variable [IsProbabilityMeasure P]

theorem System.piece (h : System P g r e) (hr : 0 < r) (n : ℕ)
    (hv : IsStoppingTime (past e.driver h.measurable) (time V)) (hp : ∀ w, 0 ≤ V w) :
    Piece P (stoppedFiltration (h.trunc_times n hv) (e.trunc_mono n V)) g r (threshold r n)
      (n + 1 / threshold r n) e.point (e.truncation n V) := by
  have hc := threshold_pos hr n
  have hb (w : Ω) : Continuous (fun t => raw e.driver t w) := (h.cont w).snd
  have ht : StronglyAdapted (past e.driver h.measurable) (fun t _ => t) :=
    fun _ => stronglyMeasurable_const
  have hm (t : ℝ) : Measurable[stoppedFiltration (h.trunc_times n hv) (e.trunc_mono n V) t]
      (observe e.point (e.truncation n V) t) := by
    have hs := measurable_stoppedValue (h.adapted.isStronglyProgressive_of_continuous h.cont)
      (h.trunc_times n hv t)
    unfold stoppedValue time at hs
    simp at hs
    exact hs
  refine ⟨hc,hm,
    h.runs hr n hp,?_,by positivity,fun _ => measurable_const,
    eval_measurable (h.trunc_times n hv) (e.trunc_mono n V) ht (fun _ => continuous_id),
    sampled (h.trunc_times n hv) (e.trunc_mono n V) (h.trunc_cap n hp)
      (noise_martingale h.brownian h.measurable) hb,?_,?_⟩
  · intro x hx
    rw [Icc_self,mem_singleton_iff] at hx
    rw [hx]
    exact ⟨by positivity,half_lt_self pi_pos⟩
  · have hh := sampled (h.trunc_times n hv) (e.trunc_mono n V) (h.trunc_cap n hp)
      (square_martingale h.brownian h.measurable)
      (fun w => ((hb w).pow 2).sub (NNReal.continuous_coe.comp continuous_real_toNNReal))
    convert hh using 1
    funext t w
    unfold noise W observe Chain.point
    simp only [Real.coe_toNNReal _ (h.trunc_cap n hp t w).1]
  · filter_upwards [h.runs hr n hp] with w hh
    have ht' : Continuous (fun t => e.truncation n V t w) := by unfold Chain.truncation Chain.T atStop; fun_prop
    refine ⟨fun _ _ => ⟨le_rfl,le_rfl⟩,?_,?_,continuousOn_const,ht'.continuousOn,
      ((hb w).comp ht').continuousOn,(e.trunc_mono n V w).monotoneOn _,hh.initial,?_⟩
    · intro t _
      exact ⟨(h.trunc_cap n hp t w).1,(h.trunc_cap n hp t w).2.trans (le_add_of_nonneg_right (by positivity))⟩
    · intro t ht'
      have hl : W (observe e.point (e.truncation n V) t w) ∈ Icc (-1/threshold r n) (1/threshold r n) :=
        (hh.bound _ (hh.range ht')).2
      rw [neg_div] at hl
      exact (abs_le.mpr hl).trans (le_add_of_nonneg_left (Nat.cast_nonneg n))
    · intro s _ t _ hst
      exact ⟨s,⟨le_rfl,hst⟩,by simp [drift,cos_pi_div_two]⟩

theorem System.stopped (h : System P g r e) (hg : 0 < g) (hr : 0 < r) {F : ℝ → ℝ} {k : ℝ}
    (hf : Test g k F) (n : ℕ)
    (hv : IsStoppingTime (past e.driver h.measurable) (time V)) (hp : ∀ w, 0 ≤ V w) :
    Integrable (fun w => value g r k F (e.point (min (e.stop n w) (V w)) w)) P ∧
    (∫ w, value g r k F (e.point (min (e.stop n w) (V w)) w) ∂P) = F (arctan r) := by
  have he : observe e.point (e.truncation n V) 1 = fun w => e.point (min (e.stop n w) (V w)) w := by
    funext w
    rw [observe,Chain.truncation,Chain.T,stop_one (h.stop_bound n w).2]
  have hi := (h.piece hr n hv hp).integrable hg hr hf (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩)
  have hh := (h.piece hr n hv hp).expectation hg hr hf
  rw [he] at hi hh
  exact ⟨hi,hh⟩

end Thesis.Chordal

end
end

-- Source: Stage3/Scale.lean
/-! # The scale function and its strict monotonicity -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

def exponent (g : ℝ) := 8/g^2 - 2
def density (g x : ℝ) := (sin x) ^ exponent g
def scale (g x : ℝ) := ∫ t in (0:ℝ)..x, density g t

variable {g : ℝ}

theorem exp_pos' (hg : 0 < g) (hg' : g < 2) : 0 < exponent g := by
  rw [exponent,sub_pos,lt_div_iff₀ (by positivity)]
  nlinarith

theorem density_cont (hg : 0 < g) (hg' : g < 2) : Continuous (density g) :=
  continuous_sin.rpow_const fun _ => Or.inr (exp_pos' hg hg').le

theorem scale_deriv (hg : 0 < g) (hg' : g < 2) (x : ℝ) :
    HasDerivAt (scale g) (density g x) x := by
  have hc := density_cont hg hg'
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem scale_test (hg : 0 < g) (hg' : g < 2) : Test g 0 (scale g) := by
  have hd : deriv (scale g) = density g := funext fun z => (scale_deriv hg hg' z).deriv
  have hh (z : ℝ) (hz : z ∈ Ioo 0 π) :
      HasDerivAt (deriv (scale g)) (cos z * exponent g * sin z ^ (exponent g - 1)) z := by
    rw [hd]
    exact (hasDerivAt_sin z).rpow_const (Or.inl (sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne')
  refine ⟨continuous_iff_continuousAt.mpr fun z => (scale_deriv hg hg' z).continuousAt,
    fun z _ => (scale_deriv hg hg' z).differentiableAt.hasDerivAt,
    fun z hz => (hh z hz).differentiableAt.hasDerivAt,?_⟩
  intro z hz
  have hp := sin_pos_of_pos_of_lt_pi hz.1 hz.2
  rw [(hh z hz).deriv,hd,density,Real.rpow_sub_one hp.ne',drift,exponent]
  field_simp
  ring

theorem scale_strict (hg : 0 < g) (hg' : g < 2) : StrictMonoOn (scale g) (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (scale_test hg hg').cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(scale_deriv hg hg' x).deriv,density]
  exact Real.rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) _

theorem recover_angle (hg : 0 < g) (hg' : g < 2) {f : ℝ → ℝ}
    (hf : ∀ t, f t ∈ Ioo 0 π) {a : ℝ}
    (ha : Tendsto (fun t => scale g (f t)) atTop (𝓝 a)) :
    ∃ b ∈ Icc (0:ℝ) π, Tendsto f atTop (𝓝 b) := by
  have hm := scale_strict hg hg'
  have hi (t) := Ioo_subset_Icc_self (hf t)
  have h0 : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl,pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨pi_pos.le,le_rfl⟩
  obtain ⟨b,hb,rfl⟩ := intermediate_value_Icc pi_pos.le (scale_test hg hg').cont.continuousOn
    (show a ∈ Icc (scale g 0) (scale g π) from
      ⟨ge_of_tendsto ha (Eventually.of_forall fun t => hm.monotoneOn h0 (hi t) (hi t).1),
       le_of_tendsto ha (Eventually.of_forall fun t => hm.monotoneOn (hi t) hπ (hi t).2)⟩)
  refine ⟨b,hb,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    by_cases h : x < 0
    · exact Eventually.of_forall fun t => h.trans (hf t).1
    have hx' : x ∈ Icc 0 π := ⟨le_of_not_gt h,hx.le.trans hb.2⟩
    exact (ha.eventually (lt_mem_nhds (hm hx' hb hx))).mono fun t ht =>
      (hm.lt_iff_lt hx' (hi t)).mp ht
  · intro x hx
    by_cases h : π < x
    · exact Eventually.of_forall fun t => (hf t).2.trans h
    have hx' : x ∈ Icc 0 π := ⟨hb.1.trans hx.le,le_of_not_gt h⟩
    exact (ha.eventually (gt_mem_nhds (hm hb hx' hx))).mono fun t ht =>
      (hm.lt_iff_lt (hi t) hx').mp ht

end Thesis.Chordal

end
end

-- Source: Stage3/Sampling.lean
/-! # Sampling the scale function at finite stopping times -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

open scoped ENNReal

variable {Ω : Type*}
def score (g : ℝ) (e : Chain Ω) (t : ℝ) (w : Ω) := scale g (theta g (e.point t w))

variable [m : MeasurableSpace Ω] {P : Measure Ω} {g r : ℝ} {e : Chain Ω} {V : Ω → ℝ}

omit m in
theorem score_bound (hg : 0 < g) (hg' : g < 2) (e : Chain Ω) :
    ∃ C : ℝ, ∀ t w, ‖score g e t w‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π)).exists_bound_of_continuousOn
    (scale_test hg hg').cont.continuousOn
  exact ⟨C,fun _ _ => hC _ (Ioo_subset_Icc_self (inside _ _))⟩

theorem System.meas_score (h : System P g r e) (hg : 0 < g) (hg' : g < 2)
    (hv : IsStoppingTime (past e.driver h.measurable) (time V)) :
    Measurable[hv.measurableSpace] (fun w => score g e (V w) w) := by
  have hh := measurable_stoppedValue
    (h.adapted.isStronglyProgressive_of_continuous h.cont) hv
  unfold stoppedValue time at hh
  simp at hh
  have ht : Measurable (theta g) := by unfold theta Loewner.angle X H W Y; fun_prop
  exact (scale_test hg hg').cont.measurable.comp (ht.comp hh)

variable [IsProbabilityMeasure P]

theorem System.score_int (h : System P g r e) (hg : 0 < g) (hg' : g < 2)
    (hv : IsStoppingTime (past e.driver h.measurable) (time V)) :
    Integrable (fun w => score g e (V w) w) P := by
  obtain ⟨C,hC⟩ := score_bound hg hg' e
  exact (integrable_const (μ := P) C).mono'
    (((h.meas_score hg hg' hv).mono hv.measurableSpace_le le_rfl).aestronglyMeasurable)
    (Eventually.of_forall fun w => hC _ w)

theorem System.optional (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r)
    (hv : IsStoppingTime (past e.driver h.measurable) (time V)) (hp : ∀ w, 0 ≤ V w) :
    (∫ w, score g e (V w) w ∂P) = scale g (arctan r) := by
  obtain ⟨C,hC⟩ := score_bound hg hg' e
  let M (n : ℕ) := fun w => score g e (min (e.stop n w) (V w)) w
  have he (n : ℕ) : Integrable (M n) P ∧ (∫ w, M n w ∂P) = scale g (arctan r) := by
    simpa only [M,score,value,disc,neg_zero,zero_mul,Real.exp_zero,one_mul] using
      h.stopped hg hr (scale_test hg hg') n hv hp
  apply tendsto_nhds_unique (f := fun n => ∫ w, M n w ∂P) (l := atTop)
  · apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (he n).1.aestronglyMeasurable) (integrable_const _)
      (fun _ => Eventually.of_forall fun _ => hC _ _)
    filter_upwards [h.equation] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.exhaust.eventually (eventually_ge_atTop (V w))] with n hn
    exact congrArg (fun t => score g e t w) (min_eq_right hn).symm
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).2.symm)

theorem paste_stop {ℱ : Filtration ℝ m} {D : Ω → ℝ} (hv : IsStoppingTime ℱ (time V))
    (hd : IsStoppingTime ℱ (time D)) (hle : ∀ w, V w ≤ D w)
    {A : Set Ω} [DecidablePred (· ∈ A)] (ha : MeasurableSet[hv.measurableSpace] A) :
    IsStoppingTime ℱ (time (A.piecewise V D)) := by
  intro t
  have hh : {w | time (A.piecewise V D) w ≤ t} = A ∩ {w | time V w ≤ t} ∪
      Aᶜ ∩ {w | time D w ≤ t} := by
    ext w
    by_cases hw : w ∈ A <;> simp [time,Set.piecewise,hw]
  rw [hh]
  have ha' := hv.measurableSpace_mono hd (fun w => WithTop.coe_le_coe.mpr (hle w)) _ ha
  exact (ha.2 t).union (ha'.compl.2 t)

theorem System.score_set (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r)
    {D : Ω → ℝ} (hv : IsStoppingTime (past e.driver h.measurable) (time V))
    (hd : IsStoppingTime (past e.driver h.measurable) (time D)) (hp : ∀ w, 0 ≤ V w)
    (hle : ∀ w, V w ≤ D w) {A : Set Ω} (ha : MeasurableSet[hv.measurableSpace] A) :
    (∫ w in A, score g e (V w) w ∂P) = ∫ w in A, score g e (D w) w ∂P := by
  classical
  have hm := hv.measurableSpace_le _ ha
  have hh := h.optional hg hg' hr (paste_stop hv hd hle ha) (fun w => by
    by_cases hw : w ∈ A
    · simpa [hw] using hp w
    · simpa [hw] using (hp w).trans (hle w))
  have he : (fun w => score g e (A.piecewise V D w) w) =
      A.piecewise (fun w => score g e (V w) w) (fun w => score g e (D w) w) := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw]
  rw [he,integral_piecewise hm (h.score_int hg hg' hv).integrableOn
    (h.score_int hg hg' hd).integrableOn,
    ← h.optional hg hg' hr hd (fun w => (hp w).trans (hle w)),
    ← integral_add_compl hm (h.score_int hg hg' hd)] at hh
  exact add_right_cancel hh

end Thesis.Chordal

end
end

-- Source: Stage3/Doob.lean
/-! # Doob convergence along increasing random times -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

open scoped ENNReal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g r : ℝ} {e : Chain Ω}

theorem System.converge (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r)
    {V : ℕ → Ω → ℝ} (hv : ∀ n, IsStoppingTime (past e.driver h.measurable) (time (V n)))
    (hp : ∀ n w, 0 ≤ V n w) (hm : ∀ w, Monotone (fun n => V n w)) :
    ∀ᵐ w ∂P, ∃ a, Tendsto (fun n => score g e (V n w) w) atTop (𝓝 a) := by
  let G : Filtration ℕ m := {
    seq := fun n => (hv n).measurableSpace
    mono' := fun i j hij => (hv i).measurableSpace_mono (hv j)
      (fun w => WithTop.coe_le_coe.mpr (hm w hij))
    le' := fun n => (hv n).measurableSpace_le }
  let M := fun (n : ℕ) w => score g e (V n w) w
  have hi (n : ℕ) : Integrable (M n) P := h.score_int hg hg' (hv n)
  have hs : Submartingale M G P := by
    refine submartingale_of_setIntegral_le
      (fun n => (h.meas_score hg hg' (hv n)).stronglyMeasurable) hi ?_
    intro i j hij A ha
    exact (h.score_set hg hg' hr (hv i) (hv j) (hp i) (fun w => hm w hij) ha).le
  obtain ⟨C,hC⟩ := score_bound hg hg' e
  apply hs.exists_ae_tendsto_of_bdd
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
  simpa using eLpNorm_le_of_ae_bound (p := 1) (hi n).aestronglyMeasurable
    (C := C) (Eventually.of_forall fun w => hC (V n w) w)

/-- Interlace the integers and one adaptive observation in each unit interval. -/
def meshTime (V : ℕ → Ω → ℝ) (i : ℕ) (w : Ω) :=
  if i%2 = 0 then ((i/2 : ℕ) : ℝ) else V (i/2) w

omit m in
theorem meshTime_mono {V : ℕ → Ω → ℝ} (hb : ∀ (n : ℕ) w, V n w ∈ Icc (n:ℝ) (n+1)) (w : Ω) :
    Monotone (fun i => meshTime V i w) := by
  refine monotone_nat_of_le_succ fun i => ?_
  unfold meshTime
  by_cases h : i%2 = 0
  · rw [ite_eq_left h,ite_eq_right (by omega : (i+1)%2 ≠ 0),show (i+1)/2 = i/2 by omega]
    exact (hb _ w).1
  · rw [ite_eq_right h,ite_eq_left (by omega : (i+1)%2 = 0),show (i+1)/2 = i/2 + 1 by omega,
        Nat.cast_add, Nat.cast_one]
    exact (hb _ w).2

theorem System.compare (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r)
    {V : ℕ → Ω → ℝ} (hv : ∀ n, IsStoppingTime (past e.driver h.measurable) (time (V n)))
    (hb : ∀ (n : ℕ) w, V n w ∈ Icc (n:ℝ) (n+1)) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => dist (score g e (V n w) w) (score g e n w)) atTop (𝓝 0) := by
  have hs (i : ℕ) : IsStoppingTime (past e.driver h.measurable) (time (meshTime V i)) := by
    by_cases he : i%2 = 0
    · rw [show meshTime V i = fun _ => ((i/2 : ℕ) : ℝ) from funext fun w => ite_eq_left he]
      exact isStoppingTime_const _ _
    · rw [show meshTime V i = V (i/2) from funext fun w => ite_eq_right he]
      exact hv _
  have hp (i : ℕ) (w : Ω) : 0 ≤ meshTime V i w := by
    unfold meshTime
    split
    · positivity
    · exact (Nat.cast_nonneg _).trans (hb _ _).1
  filter_upwards [h.converge hg hg' hr hs hp (meshTime_mono hb)] with w hw
  obtain ⟨a,ha⟩ := hw
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp he
  have hd := (ha.comp ho).dist (ha.comp he)
  have h1 (n : ℕ) : (2*n+1) % 2 ≠ 0 := by omega
  have h2 (n : ℕ) : (2*n+1) / 2 = n := by omega
  simpa [Function.comp_def,meshTime,h1,h2] using hd

end Thesis.Chordal

end
end

-- Source: Stage3/Detector.lean
/-! # Stopping at the first large scale fluctuation in a unit interval -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

variable {Ω : Type*}

def gap (g ε : ℝ) (p q : Point) :=
  min (max 0 (min (Y p) (Y q)))
    (max 0 (ε - dist (scale g (theta g p)) (scale g (theta g q))))

/-- The cutoff at height zero keeps the detector continuous even on
exceptional paths where the angle itself can be discontinuous. -/
theorem gap_cont (g ε : ℝ) (hg : 0 < g) (hg' : g < 2) :
    Continuous (fun u : Point × Point => gap g ε u.1 u.2) := by
  let a := fun u : Point × Point => max 0 (min (Y u.1) (Y u.2))
  have ha : Continuous a := by unfold a Y; fun_prop
  have hs := (scale_test hg hg').cont
  refine continuous_iff_continuousAt.mpr fun u => ?_
  by_cases hp : 0 < min (Y u.1) (Y u.2)
  · obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
    have hc := arg_cont g h₁
    have hd := arg_cont g h₂
    change ContinuousAt (fun v : Point × Point => min (a v)
      (max 0 (ε-dist (scale g (theta g v.1)) (scale g (theta g v.2))))) u
    fun_prop
  · have he : a u = 0 := max_eq_left (le_of_not_gt hp)
    have hz : gap g ε u.1 u.2 = 0 :=
      (min_eq_left (he.trans_le (le_max_left _ _))).trans he
    change Tendsto (fun v : Point × Point => gap g ε v.1 v.2) (𝓝 u) (𝓝 (gap g ε u.1 u.2))
    rw [hz]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (he ▸ ha.continuousAt (x := u) : Tendsto a (𝓝 u) (𝓝 0))
      (fun _ => le_min (le_max_left _ _) (le_max_left _ _)) (fun _ => min_le_left _ _)

def signal (g ε : ℝ) (e : Chain Ω) (n : ℕ) (t : ℝ) (w : Ω) :=
  layer (n+1) + min (1/2) (max ((n:ℝ)-t)
    (gap g ε (e.point t w) (e.point (min t n) w)))

def checkTime (g ε : ℝ) (e : Chain Ω) (n : ℕ) := gate (signal g ε e n) (n+1)

theorem signal_strip (g ε : ℝ) (e : Chain Ω) (n : ℕ) (t : ℝ) (w : Ω) :
    strip (signal g ε e n t w) = signal g ε e n t w := by
  have hl : layer (n+1) ≤ 1/2 := by
    unfold layer
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : signal g ε e n t w ≤ 1 := (add_le_add hl (min_le_left _ _)).trans (by norm_num)
  exact min_eq_left (by linarith [Real.two_le_pi])

variable [m : MeasurableSpace Ω] {P : Measure Ω} {g r : ℝ} {e : Chain Ω}

theorem System.signal_cont (h : System P g r e) (hg : 0 < g) (hg' : g < 2)
    (ε : ℝ) (n : ℕ) (w : Ω) : Continuous (fun t => signal g ε e n t w) :=
  continuous_const.add (continuous_const.min ((continuous_const.sub continuous_id).max
    ((gap_cont g ε hg hg').comp ((h.cont w).prodMk
      ((h.cont w).comp (continuous_id.min continuous_const))))))

theorem System.check_stop (h : System P g r e) (hg : 0 < g) (hg' : g < 2)
    (ε : ℝ) (n : ℕ) :
    IsStoppingTime (past e.driver h.measurable) (time (checkTime g ε e n)) := by
  apply stopping_gate _ (h.signal_cont hg hg' ε n)
  intro t
  have hh := (h.adapted (min t n)).measurable.mono
    ((past e.driver h.measurable).mono (min_le_left _ _)) le_rfl
  exact (measurable_const.add (measurable_const.min (measurable_const.max
    ((gap_cont g ε hg hg').measurable.comp
      ((h.adapted t).measurable.prodMk hh))))).stronglyMeasurable

theorem System.check_bounds (h : System P g r e) (hg : 0 < g) (hg' : g < 2)
    (ε : ℝ) (n : ℕ) (w : Ω) :
    checkTime g ε e n w ∈ Icc (n:ℝ) (n+1) := by
  have hc := h.signal_cont hg hg' ε n w
  have hb := first_bounds hc (n+1)
  refine ⟨?_,by simpa only [checkTime,gate,Nat.cast_add,Nat.cast_one] using hb.2⟩
  rcases first_mem hc (n+1) with hh|hh
  · unfold checkTime gate
    rw [hh]
    simp
  · have hh' : strip (signal g ε e n (checkTime g ε e n w) w) ≤ layer (n+1) := hh.2
    rw [signal_strip,signal,add_le_iff_nonpos_right,min_le_iff] at hh'
    exact sub_nonpos.mp ((max_le_iff.mp (hh'.resolve_left (by norm_num))).1)

end Thesis.Chordal

end
end

-- Source: Stage3/ContinuousLimit.lean
/-! # Convergence in continuous time, including between integer observations -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {g r : ℝ} {e : Chain Ω}

theorem System.catch (h : System P g r e) (hg : 0 < g) (hg' : g < 2)
    {w : Ω} (hw : Orbit g r (fun t => e.point t w)) {ε : ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ Ico (n:ℝ) (n+1))
    (he : dist (score g e (checkTime g ε e n w) w) (score g e n w) < ε) :
    dist (score g e t w) (score g e n w) < ε := by
  by_contra! hn
  have hh : strip (signal g ε e n t w) ≤ layer (n+1) := by
    rw [signal_strip,signal,add_le_iff_nonpos_right,min_le_iff]
    refine Or.inr (max_le (sub_nonpos.mpr ht.1) (min_le_of_right_le ?_))
    rw [min_eq_right ht.1]
    exact max_le le_rfl (sub_nonpos.mpr hn)
  have hc := h.signal_cont hg hg' ε n w
  have ht' : t < ((n+1:ℕ):ℝ) := by push_cast; exact ht.2
  have hle : checkTime g ε e n w ≤ t :=
    (first_iff hc ht').mpr ⟨t,⟨(Nat.cast_nonneg _).trans ht.1,le_rfl⟩,hh⟩
  have hb := (h.check_bounds hg hg' ε n w).1
  have hs : strip (signal g ε e n (checkTime g ε e n w) w) ≤ layer (n+1) := by
    rcases first_mem hc (n+1) with hi|hi
    · exact ((hle.trans_lt ht').ne hi).elim
    exact hi.2
  rw [signal_strip,signal,add_le_iff_nonpos_right,min_le_iff] at hs
  have hgap := (max_le_iff.mp (hs.resolve_left (by norm_num))).2
  rw [min_eq_right hb] at hgap
  apply (not_lt_of_ge hgap)
  exact lt_min (lt_max_of_lt_right (lt_min (hw.height _ ((Nat.cast_nonneg n).trans hb))
    (hw.height _ (Nat.cast_nonneg n)))) (lt_max_of_lt_right (sub_pos.mpr he))

variable [IsProbabilityMeasure P]

theorem System.angle_converges (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∀ᵐ w ∂P, ∃ a ∈ Icc 0 π,
      Tendsto (fun t => theta g (e.point t w)) atTop (𝓝 a) := by
  have hi := h.converge hg hg' hr (V := fun (n : ℕ) _ => (n:ℝ))
    (fun _ => isStoppingTime_const _ _) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ _ he => Nat.cast_le.mpr he)
  have hv (j : ℕ) := h.compare hg hg' hr (h.check_stop hg hg' (layer j))
    (h.check_bounds hg hg' (layer j))
  filter_upwards [hi,ae_all_iff.mpr hv,h.equation] with w hw hh he
  obtain ⟨a,ha⟩ := hw
  apply recover_angle hg hg' (fun t => inside _ _) (a := a)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hε))).exists
  have hδ : 0 < layer j := by unfold layer; positivity
  have hn := (hh j).eventually (gt_mem_nhds hδ)
  have ht := Metric.tendsto_nhds.mp ha _ (half_pos hε)
  filter_upwards [eventually_ge_atTop (0:ℝ),tendsto_nat_floor_atTop.eventually hn,
    tendsto_nat_floor_atTop.eventually ht] with t ht' h₁ h₂
  have hd := h.catch hg hg' he (n := ⌊t⌋₊) (t := t)
    ⟨Nat.floor_le ht',Nat.lt_floor_add_one _⟩ h₁
  exact (dist_triangle _ (score g e ⌊t⌋₊ w) _).trans_lt
    ((add_lt_add (hd.trans hj) h₂).trans_eq (add_halves ε))

end Thesis.Chordal

end
end

-- Source: Stage3/Side.lean
/-! # Only the two endpoints can occur at infinity -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

variable {g r : ℝ} {z : ℝ → Point}

theorem Orbit.height_sq (h : Orbit g r z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => Y (z u)^2) (-4 * sin (theta g (z t))^2) t := by
  have hy := h.height t ht.le
  convert! (h.imag t ht).pow 2 using 1
  rw [theta,Loewner.angle,sin_pi_div_two_sub,cos_arctan,div_pow,
    Real.sq_sqrt (by positivity)]
  simp only [vy,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem Orbit.endpoint (h : Orbit g r z) {a : ℝ} (ha : a ∈ Icc 0 π)
    (ht : Tendsto (fun t => theta g (z t)) atTop (𝓝 a)) :
    a = 0 ∨ a = π := by
  by_contra! hb
  have hs := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ha.1 (Ne.symm hb.1))
    (lt_of_le_of_ne ha.2 hb.2)
  let d := (sin a/2)^2
  have hd : 0 < d := by unfold d; positivity
  have hh : ∀ᶠ u in atTop, 0 < u ∧ sin a/2 < sin (theta g (z u)) :=
    (eventually_gt_atTop (0:ℝ)).and
      ((continuous_sin.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds (half_lt_self hs)))
  obtain ⟨s,he⟩ := eventually_atTop.1 hh
  have hs' := (he s le_rfl).1
  let t := s + (Y (z s)^2 + 1)/d
  have hst : s < t := lt_add_of_pos_right _ (by positivity)
  have hc : Continuous (fun u => Y (z u)^2) := h.cont.fst.snd.fst.pow 2
  obtain ⟨v,hv,hh⟩ := exists_hasDerivAt_eq_slope _ _ hst hc.continuousOn
    (fun u hu => h.height_sq (hs'.trans hu.1))
  have hl : d ≤ sin (theta g (z v))^2 :=
    pow_le_pow_left₀ (half_pos hs).le (he v hv.1.le).2.le 2
  have heq := (eq_div_iff (sub_ne_zero.mpr hst.ne')).mp hh
  have hp : (Y (z s)^2 + 1) = d * (t-s) := by unfold t; field_simp; ring
  nlinarith only [heq,hp,sq_nonneg (Y (z t)),sq_nonneg (Y (z s)),
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hst.le)]

variable {Ω : Type*}

/-- The Loewner side is read from the sign of the translated image.
The geometric interpretation for a simple trace is a separate issue. -/
def left (g : ℝ) (e : Chain Ω) : Set Ω :=
  {w | ∀ᶠ n : ℕ in atTop, X g (e.point n w) < 0}

variable [m : MeasurableSpace Ω] {P : Measure Ω} {e : Chain Ω}

theorem System.left_meas (h : System P g r e) : MeasurableSet (left g e) := by
  have he : left g e = ⋃ n : ℕ, ⋂ i ≥ n, {w | X g (e.point i w) < 0} := by
    ext w; simp [left,eventually_atTop]
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => measurableSet_lt ?_ measurable_const
  have hh : Measurable (e.point i) :=
    (h.adapted _).measurable.mono ((past _ _).le _) le_rfl
  unfold X H W
  fun_prop

variable [IsProbabilityMeasure P]

theorem System.ends (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∀ᵐ w ∂P, (w ∈ left g e ∧ Tendsto (fun t => theta g (e.point t w)) atTop (𝓝 π) ∧
        ∀ᶠ t : ℝ in atTop, X g (e.point t w) < 0) ∨
      (w ∉ left g e ∧ Tendsto (fun t => theta g (e.point t w)) atTop (𝓝 0) ∧
        ∀ᶠ t : ℝ in atTop, 0 < X g (e.point t w)) := by
  filter_upwards [h.angle_converges hg hg' hr,h.equation] with w hw he
  obtain ⟨a,ha,ht⟩ := hw
  rcases he.endpoint ha ht with rfl|rfl
  · have hp : ∀ᶠ t : ℝ in atTop, 0 < X g (e.point t w) := by
      filter_upwards [ht.eventually (gt_mem_nhds (half_pos pi_pos)),
        eventually_ge_atTop (0:ℝ)] with t ht' ht''
      rw [theta,Loewner.angle] at ht'
      exact (div_pos_iff_of_pos_right (he.height t ht'')).mp
        (arctan_pos.mp (by linarith))
    refine Or.inr ⟨fun hl => ?_,ht,hp⟩
    obtain ⟨n,hn,hn'⟩ := (Eventually.and
      (tendsto_natCast_atTop_atTop.eventually hp) hl).exists
    exact hn.not_ge hn'.le
  · have hp : ∀ᶠ t : ℝ in atTop, X g (e.point t w) < 0 := by
      filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self pi_pos)),
        eventually_ge_atTop (0:ℝ)] with t ht' ht''
      rw [theta,Loewner.angle] at ht'
      by_contra! hh
      linarith [arctan_nonneg.mpr (div_nonneg hh (he.height t ht'').le)]
    exact Or.inl ⟨tendsto_natCast_atTop_atTop.eventually hp,ht,hp⟩

end Thesis.Chordal

end
end

-- Source: Stage3/Clock.lean
/-! # The terminal conformal-radius ratio and the exit samples -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

variable {Ω : Type*}

def ratio (r : ℝ) (p : Point) := exp (-U r p)
def terminal (r : ℝ) (e : Chain Ω) (w : Ω) := ⨅ n : ℕ, ratio r (e.point n w)

variable {g r : ℝ} {e : Chain Ω} {z : ℝ → Point}

theorem Orbit.ratio_eq (h : Orbit g r z) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ratio r (z t) = Y (z t) / (r * J (z t)) :=
  Loewner.radius_ratio (Y := Y ∘ z) (J := J ∘ z) hr (h.height t ht) (h.jac t ht)

theorem Orbit.ratio_mem (h : Orbit g r z) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ratio r (z t) ∈ Ioc (0:ℝ) 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr
    ((h.clock_zero hr).symm.le.trans (h.clock_mono hr (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht)))⟩

theorem Orbit.ratio_limit (h : Orbit g r z) (hr : 0 < r) :
    Tendsto (fun t => ratio r (z t)) atTop (𝓝 (⨅ n : ℕ, ratio r (z n))) := by
  have ha : Antitone (fun n : ℕ => ratio r (z n)) := fun i j hij =>
    exp_le_exp.mpr (neg_le_neg (h.clock_mono hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hij)))
  have hb : BddBelow (range (fun n : ℕ => ratio r (z n))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (exp_pos _).le
  have ht := tendsto_atTop_ciInf ha hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.comp tendsto_nat_floor_atTop)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h0
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact (ciInf_le hb n).trans (exp_le_exp.mpr (neg_le_neg
      (h.clock_mono hr h0 (Nat.cast_nonneg _) hn.le)))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h0
    exact exp_le_exp.mpr (neg_le_neg
      (h.clock_mono hr (Nat.cast_nonneg _) h0 (Nat.floor_le h0)))

variable [m : MeasurableSpace Ω] {P : Measure Ω}

theorem System.terminal_meas (h : System P g r e) : Measurable (terminal r e) := by
  apply Measurable.iInf
  intro n
  have hh : Measurable (e.point n) :=
    (h.adapted _).measurable.mono ((past _ _).le _) le_rfl
  unfold ratio U Y J
  fun_prop

theorem System.terminal_unit (h : System P g r e) (hr : 0 < r) :
    ∀ᵐ w ∂P, terminal r e w ∈ unit := by
  filter_upwards [h.equation] with w hw
  apply isClosed_Icc.mem_of_tendsto (hw.ratio_limit hr)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact Ioc_subset_Icc_self (hw.ratio_mem hr ht)

open Classical in
def samples (g r : ℝ) (e : Chain Ω) : Exit.Samples Ω where
  discount n w := ratio r (e.point (e.stop n w) w)
  state n w := coord (theta g (e.point (e.stop n w) w))
  radius := terminal r e
  encloses w := decide (w ∈ left g e)

variable [IsProbabilityMeasure P]

theorem System.interior (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    Exit.InteriorStops P g (start r) (samples g r e) := by
  classical
  constructor
  · filter_upwards [h.equation,h.ends hg hg' hr] with w hw hend
    refine ⟨fun n => ⟨Ioc_subset_Icc_self (hw.ratio_mem hr (h.stop_bound n w).1),coord_mem _⟩,
      (hw.ratio_limit hr).comp hw.exhaust,?_⟩
    rcases hend with ⟨he,ht,-⟩|⟨he,ht,-⟩
    · simpa [samples,he,Function.comp_def,Chain.stop,coord] using
        ((coord_deriv _).continuousAt.tendsto.comp (ht.comp hw.exhaust))
    · simpa [samples,he,Function.comp_def,Chain.stop,coord] using
        ((coord_deriv _).continuousAt.tendsto.comp (ht.comp hw.exhaust))
  · intro k f hf n
    have hs := h.stopped hg hr (angular_test hg hf) n (V := e.stop n)
      (stopping_gate (fun t => (margin_cont.measurable.comp
        (h.adapted t).measurable).stronglyMeasurable) (fun w => margin_cont.comp (h.cont w)) n)
      (fun w => (h.stop_bound n w).1)
    simpa only [min_self,samples,ratio,value,disc_pow,Function.comp_apply,start] using hs

end Thesis.Chordal

end
end

-- Source: Stage3/Discount.lean
/-! # Continuous dependence on the discount at zero -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

open Thesis.Exit Thesis.Radius

variable {g s x : ℝ}

theorem majorize (hs : 0 < s) {b M : ℝ} (hb : |b| ≤ M) (n : ℕ) :
    |coeff s b n| ≤ coeff s M n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff,coeff,abs_div,abs_mul,abs_of_pos
      (show 0 < ((n:ℝ)+1)*(n+1+s) by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine mul_le_mul ih ?_ (abs_nonneg _) ((abs_nonneg _).trans ih)
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(n+1))]
    exact add_le_add le_rfl hb

theorem coeff_cont (s : ℝ) (n : ℕ) : Continuous (fun b => coeff s b n) := by
  induction n with
  | zero => simp only [coeff]; exact continuous_const
  | succ n ih =>
    simp only [coeff]
    exact (ih.mul (continuous_const.add continuous_id)).div_const _

theorem series_cont (hs : 0 < s) (b : ℝ) (hx : x ∈ unit) :
    ContinuousAt (fun a => Exit.H s a x) b := by
  let M := |b|+1
  apply tendsto_tsum_of_dominated_convergence (coeff_summable hs M)
  · intro n
    exact ((coeff_cont s n).mul continuous_const).continuousAt.tendsto
  · filter_upwards [(continuous_abs.continuousAt (x := b)).eventually
      (gt_mem_nhds (show |b| < M by unfold M; linarith))] with a ha
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ hx.1 hx.2)).trans (majorize hs ha.le _)

theorem discount_cont (hg : 0 < g) (hg' : g < 2) (hx : x ∈ unit) :
    ContinuousAt (fun k : ℝ => Exit.F (shape g/2) (param g k) x) 0 := by
  have hs : 0 < shape g / 2 := by linarith [shape_gt hg hg']
  have hp : Continuous (param g) := by unfold param; fun_prop
  have hz : ContinuousAt (Z (shape g/2)) (param g 0) := by
    unfold Z
    simpa [Exit.H] using series_cont hs (param g 0) (x := 1) ⟨zero_le_one,le_rfl⟩
  have hn : 0 < Z (shape g/2) (param g 0) := by
    simpa using endpoint_pos hg hg' (le_refl (0:ℝ)) 0
  exact (continuousAt_const.mul ((series_cont hs (param g 0) hx).comp hp.continuousAt)).div
    (hz.comp hp.continuousAt) hn.ne'

def profile (g k : ℝ) := Exit.F (shape g/2) (param g k) ∘ coord

theorem profile_test (hg : 0 < g) (hg' : g < 2) {k : ℝ} (hk : 0 ≤ k) :
    Test g k (profile g k) :=
  angular_test hg (solution (by linarith [shape_gt hg hg']) (by positivity))

theorem mirrored {k : ℝ} {f : ℝ → ℝ} (hf : Test g k f) :
    Test g k (fun z => f (π-z)) := by
  let G (z : ℝ) := f (π-z)
  have hh (z : ℝ) (hz : z ∈ Ioo 0 π) : π-z ∈ Ioo 0 π :=
    ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩
  have hd (z : ℝ) (hz : z ∈ Ioo 0 π) : HasDerivAt G (-deriv f (π-z)) z := by
    simpa [G,Function.comp_def] using (hf.d1 _ (hh z hz)).comp z ((hasDerivAt_id' z).const_sub π)
  have he (z : ℝ) (hz : z ∈ Ioo 0 π) :
      HasDerivAt (deriv G) (deriv (deriv f) (π-z)) z := by
    have ha : HasDerivAt (fun t => -deriv f (π-t)) (deriv (deriv f) (π-z)) z := by
      convert! ((hf.d2 _ (hh z hz)).comp z ((hasDerivAt_id' z).const_sub π)).neg using 1
      simp
    apply ha.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hz] with u hu
    exact (hd u hu).deriv
  refine ⟨hf.cont.comp (continuous_const.sub continuous_id),
    fun z hz => (hd z hz).differentiableAt.hasDerivAt,
    fun z hz => (he z hz).differentiableAt.hasDerivAt,?_⟩
  intro z hz
  change drift g z * deriv G z + _ * deriv (deriv G) z = _
  rw [(hd z hz).deriv,(he z hz).deriv]
  have h := hf.eqn _ (hh z hz)
  rw [drift,cos_pi_sub,sin_pi_sub] at h
  rw [neg_div] at h
  unfold drift
  linarith

def both (g k z : ℝ) := profile g k z + profile g k (π-z)

theorem both_ends (hg : 0 < g) (hg' : g < 2) {k : ℝ} (hk : 0 ≤ k) :
    both g k 0 = 1 ∧ both g k π = 1 := by
  have he : Solves (shape g/2) (8*k/g^2) (Exit.F (shape g/2) (param g k)) :=
    solution (by linarith [shape_gt hg hg']) (by positivity)
  norm_num [both,profile,coord,he.2.1,he.2.2.1]

end Thesis.Chordal

end
end

-- Source: Stage3/Positive.lean
/-! # Finite terminal clock with no assumption on the limiting radius -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling
namespace Thesis.Chordal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g r k : ℝ} {e : Chain Ω}

theorem ratio_pow (r k : ℝ) (p : Point) : ratio r p ^ k = disc k (U r p) := by
  rw [ratio,← exp_mul,disc]
  congr 1
  ring

theorem System.transform (h : System P g r e) (hg : 0 < g) (hg' : g < 2)
    (hr : 0 < r) (hk : 0 ≤ k) :
    (∫ w, terminal r e w ^ k ∂P) = both g k (arctan r) := by
  have hf := profile_test hg hg' hk
  have hc : Continuous (both g k) := hf.cont.add (mirrored hf).cont
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π)).exists_bound_of_continuousOn
    hc.continuousOn
  let p := fun n w => e.point (e.stop n w) w
  let M := fun n w => ratio r (p n w) ^ k * both g k (theta g (p n w))
  have hs : ∀ n, Integrable (M n) P ∧ (∫ w, M n w ∂P) = both g k (arctan r) := by
    intro n
    have ht : IsStoppingTime (past e.driver h.measurable) (time (e.stop n)) :=
      stopping_gate (fun t => (margin_cont.measurable.comp
        (h.adapted t).measurable).stronglyMeasurable) (fun w => margin_cont.comp (h.cont w)) n
    have ha := h.stopped hg hr hf n ht (fun w => (h.stop_bound n w).1)
    have hb := h.stopped hg hr (mirrored hf) n ht (fun w => (h.stop_bound n w).1)
    simp only [min_self] at ha hb
    have he : M n = (fun w => value g r k (profile g k) (p n w)) +
        (fun w => value g r k (fun x => profile g k (π-x)) (p n w)) := by
      funext w
      simp only [M,both,ratio_pow,mul_add,Pi.add_apply,value]
    rw [he]
    exact ⟨ha.1.add hb.1,(integral_add ha.1 hb.1).trans (congrArg₂ (· + ·) ha.2 hb.2)⟩
  apply tendsto_nhds_unique (f := fun n => ∫ w, M n w ∂P) (l := atTop)
  · refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hs n).1.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [h.equation] with w hw
      have hb : ratio r (p n w) ∈ Ioc (0:ℝ) 1 := hw.ratio_mem hr (h.stop_bound n w).1
      unfold M
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hb.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (rpow_le_one hb.1.le hb.2 hk)).trans
        (hC _ (Ioo_subset_Icc_self (inside _ _)))
    · filter_upwards [h.equation,h.ends hg hg' hr] with w hw he
      have hr' : Tendsto (fun n => ratio r (p n w) ^ k) atTop (𝓝 (terminal r e w ^ k)) :=
        ((hw.ratio_limit hr).comp hw.exhaust).rpow_const (Or.inr hk)
      have hh : Tendsto (fun n => both g k (theta g (p n w))) atTop (𝓝 1) := by
        rcases he with ⟨-,ht,-⟩|⟨-,ht,-⟩
        · rw [← (both_ends hg hg' hk).2]
          exact hc.continuousAt.tendsto.comp (ht.comp hw.exhaust)
        · rw [← (both_ends hg hg' hk).1]
          exact hc.continuousAt.tendsto.comp (ht.comp hw.exhaust)
      simpa only [mul_one,M] using hr'.mul hh
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hs n).2.symm)

theorem System.positive (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∀ᵐ w ∂P, 0 < terminal r e w := by
  let A := {w | 0 < terminal r e w}
  have hm : MeasurableSet A := measurableSet_lt measurable_const h.terminal_meas
  have ht : Tendsto layer atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < layer n := by unfold layer; positivity
  have hl : Tendsto (fun n => ∫ w, terminal r e w ^ layer n ∂P) atTop
      (𝓝 (∫ w, A.indicator (1 : Ω → ℝ) w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (h.terminal_meas.pow_const _).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [h.terminal_unit hr] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hw.1 _)]
      exact Real.rpow_le_one hw.1 hw.2 (hp n).le
    · filter_upwards [h.terminal_unit hr] with w hw
      rcases hw.1.eq_or_lt with he|he
      · have ha : w ∉ A := he.not_lt
        rw [indicator_of_notMem ha]
        simp only [← he,Real.zero_rpow (hp _).ne']
        exact tendsto_const_nhds
      · rw [indicator_of_mem (show w ∈ A from he),Pi.one_apply]
        simpa only [Real.rpow_zero] using
          (tendsto_const_nhds (x := terminal r e w)).rpow ht (Or.inl he.ne')
  have hb : Tendsto (fun n => ∫ w, terminal r e w ^ layer n ∂P) atTop (𝓝 1) := by
    have ht' : ContinuousAt (fun k => both g k (arctan r)) 0 :=
      (discount_cont hg hg' (coord_mem (arctan r))).add
        (discount_cont hg hg' (coord_mem (π-arctan r)))
    have h0 := h.transform hg hg' hr (le_refl (0:ℝ))
    simp only [Real.rpow_zero,integral_const,probReal_univ,one_smul] at h0
    rw [h0]
    exact (ht'.tendsto.comp ht).congr' (Eventually.of_forall fun n =>
      (h.transform hg hg' hr (hp n).le).symm)
  have he := tendsto_nhds_unique hl hb
  rw [integral_indicator_one hm,Measure.real] at he
  have ha : P A = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P A),he,ENNReal.ofReal_one]
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hm).mpr ha)

theorem System.clock_limit (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∀ᵐ w ∂P, Tendsto (fun t => U r (e.point t w)) atTop (𝓝 (-log (terminal r e w))) := by
  filter_upwards [h.equation,h.positive hg hg' hr] with w hw hp
  simpa [ratio,terminal] using ((hw.ratio_limit hr).log hp.ne').neg

end Thesis.Chordal

end
end

-- Source: Stage3/Condition.lean
/-! # Conditioning on the Loewner side -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Sampling ProbabilityTheory Thesis.Exit Thesis.Radius
namespace Thesis.Chordal

open scoped ENNReal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g r : ℝ} {e : Chain Ω}

def law (P : Measure Ω) (g r : ℝ) (e : Chain Ω) :=
  (ProbabilityTheory.cond P (left g e)).map (terminal r e)

theorem System.scale_mass (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    (P (left g e)).toReal = scale g (arctan r) / scale g π ∧ 0 < P (left g e) := by
  have hz : scale g 0 = 0 := by simp [scale]
  have hp (t : ℝ) (ht : t ∈ Ioc (0:ℝ) π) : 0 < scale g t :=
    hz ▸ scale_strict hg hg' (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (Ioc_subset_Icc_self ht) ht.1
  have hp' := hp π ⟨pi_pos,le_rfl⟩
  have hq := hp (arctan r)
    ⟨arctan_pos.mpr hr,((arctan_lt_pi_div_two _).trans (half_lt_self pi_pos)).le⟩
  have he : (∫ w, (left g e).indicator (fun _ => scale g π) w ∂P) = scale g (arctan r) := by
    obtain ⟨C,hC⟩ := score_bound hg hg' e
    apply tendsto_nhds_unique (f := fun n : ℕ => ∫ w, score g e n w ∂P) (l := atTop)
    · apply tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (h.score_int hg hg' (V := fun _ => (n:ℝ))
          (isStoppingTime_const _ _)).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall fun w => hC _ _)
      filter_upwards [h.ends hg hg' hr] with w hw
      rcases hw with ⟨hw,ht,-⟩|⟨hw,ht,-⟩
      · rw [indicator_of_mem hw]
        exact (scale_test hg hg').cont.continuousAt.tendsto.comp
          (ht.comp tendsto_natCast_atTop_atTop)
      · rw [indicator_of_notMem hw,← hz]
        exact (scale_test hg hg').cont.continuousAt.tendsto.comp
          (ht.comp tendsto_natCast_atTop_atTop)
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (h.optional hg hg' hr (V := fun _ => (n:ℝ)) (isStoppingTime_const _ _)
          (fun _ => Nat.cast_nonneg _)).symm)
  rw [integral_indicator h.left_meas,setIntegral_const,smul_eq_mul,Measure.real] at he
  have hd := (eq_div_iff hp'.ne').mpr he
  exact ⟨hd,(ENNReal.toReal_pos_iff.mp (hd.symm ▸ div_pos hq hp')).1⟩

theorem System.prob (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    IsProbabilityMeasure (law P g r e) := by
  have := cond_isProbabilityMeasure (h.scale_mass hg hg' hr).2.ne'
  exact ⟨by rw [law,Measure.map_apply h.terminal_meas MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

omit [IsProbabilityMeasure P] in
theorem System.support (h : System P g r e) (hr : 0 < r) :
    ∀ᵐ y ∂law P g r e, y ∈ unit := by
  apply (ae_map_iff h.terminal_meas.aemeasurable measurableSet_Icc).mpr
  exact (h.terminal_unit hr).filter_mono cond_absolutelyContinuous.ae_le

theorem System.payoff (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) (k : ℕ) :
    (∫ w in left g e, terminal r e w ^ k ∂P) = Exit.F (shape g/2) (param g k) (start r) := by
  classical
  have hf : Solves (shape g/2) (8*(k:ℝ)/g^2) (Exit.F (shape g/2) (param g k)) :=
    solution (by linarith [shape_gt hg hg']) (by positivity)
  rw [← integral_indicator h.left_meas,exit_payoff (h.interior hg hg' hr) hf]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases he : w ∈ left g e <;> simp [indicator,samples,Samples.payoff,he]

theorem System.mass (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    (P (left g e)).toReal = Exit.F (shape g/2) (param g 0) (start r) := by
  simpa [Measure.real] using h.payoff hg hg' hr 0

theorem System.nth (h : System P g r e) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) (k : ℕ) :
    (∫ y, y^k ∂law P g r e) = Exit.F (shape g/2) (param g k) (start r) /
      Exit.F (shape g/2) (param g 0) (start r) := by
  rw [law,integral_map h.terminal_meas.aemeasurable (by fun_prop),ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,h.mass hg hg' hr,h.payoff hg hg' hr k,
    mul_comm,← div_eq_mul_inv]

end Thesis.Chordal

end
end

-- Source: Stage3/Radius.lean
/-! # The law of the terminal ratio as the endpoints coalesce -/
@[expose] public section
noncomputable section
open Set Real Filter Topology MeasureTheory Thesis.Angle Thesis.Exit Thesis.Radius
open scoped ENNReal
namespace Thesis.Chordal

variable {g : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : ℝ → Chain Ω}

def family (P : Measure Ω) (g : ℝ) (E : ℝ → Chain Ω) (r : ℝ) := law P g r (E r)

theorem nth_limit (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), System P g r (E r))
    {ρ : Measure ℝ} (hρ : LimitLaw g ρ) (k : ℕ) :
    Tendsto (fun r => ∫ y, y^k ∂family P g E r) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, y^k ∂ρ)) := by
  rw [limit_moment hg hg' hρ, quotient, Nat.cast_zero, add_zero]
  apply ((exit_ratio (show 0 < shape g/2 by linarith [shape_gt hg hg'])
    (param g 0) (param g k)).comp start_limit).congr'
  filter_upwards [h,self_mem_nhdsWithin] with r he hr
  exact (he.nth hg hg' hr k).symm

theorem weak_of_moments {ν : ℝ → Measure ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hs : ∀ᵐ y ∂ρ, y ∈ unit)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), IsProbabilityMeasure (ν r) ∧ ∀ᵐ y ∂ν r, y ∈ unit)
    (hm : ∀ k : ℕ, Tendsto (fun r => ∫ y, y^k ∂ν r) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, y^k ∂ρ))) :
    Weak ν ρ := by
  have poly (p : Polynomial ℝ) :
      Tendsto (fun r => ∫ y, p.eval y ∂ν r) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, p.eval y ∂ρ)) := by
    have hpoly (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ y ∂μ, y ∈ unit)
        (p : Polynomial ℝ) : Integrable (fun y => p.eval y) μ :=
      (poly_integrals hs hs (fun _ => rfl) p).1
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (hpoly ρ hs p) (hpoly ρ hs q)]
      apply (hp.add hq).congr'
      filter_upwards [hl] with r ⟨hpr,hr⟩
      exact (integral_add (hpoly _ hr p) (hpoly _ hr q)).symm
    | monomial n c =>
      simp only [Polynomial.eval_monomial, integral_const_mul]
      exact (hm n).const_mul c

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
  filter_upwards [hl, Metric.tendsto_nhds.mp
    (poly p) (ε/3) (by positivity)] with r ⟨hpr,hr⟩ hd
  have h₁ := abs_le.mp (approx _ hr)
  have h₂ := abs_le.mp (approx _ hs)
  rw [Real.dist_eq,abs_lt] at hd ⊢
  constructor <;> linarith

theorem side_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : 0 < g) (hg' : g < 2) {E : ℝ → Chain Ω}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), System P g r (E r)) :
    Tendsto (fun r => r ^ (-(shape g)) * (P (left g (E r))).toReal)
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
  filter_upwards [h,self_mem_nhdsWithin] with r hr hp
  have hr0 : 0 < r := hp
  rw [hr.mass hg hg' hr0, Exit.F, h0, Real.rpow_neg hr0.le, Real.div_rpow (start_pos hp).1.le
    (sq_nonneg r), ← he, Real.rpow_mul hr0.le, Real.rpow_two,show 2*s/2 = s by ring,Function.comp_apply]
  change _ = _ * ((start r)^s * Exit.H s (s*(1-s)) (start r) / Z s (s*(1-s)))
  ring

/-- The endpoint-separation convention at κ = 8/3. -/
theorem side_at_eight_thirds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hg : 0 < g) (hκ : g^2 = 8/3) {E : ℝ → Chain Ω}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), System P g r (E r)) :
    Tendsto (fun r => r ^ (-(2:ℝ)) * (P (left g (E r))).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
  have hm := side_mass hg (by nlinarith) h
  rwa [show shape g = 2 by unfold shape; rw [hκ]; norm_num,special] at hm

theorem convergence (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), System P g r (E r)) {ρ : Measure ℝ} (hρ : LimitLaw g ρ) :
    Weak (family P g E) ρ := by
  have := hρ.prob
  refine weak_of_moments (hρ.support.mono fun _ hy => ⟨hy.1.le,hy.2⟩) ?_
    (nth_limit hg hg' h hρ)
  filter_upwards [h,self_mem_nhdsWithin] with r he hr
  exact ⟨he.prob hg hg' hr,he.support hr⟩

/-- Scalar form of Proposition 1.1.5 in forward Loewner coordinates. -/
theorem radius_from_loewner (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), System P g r (E r)) :
    ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1) ∧
      Weak (family P g E) ρ ∧ ∀ a : ℝ,
      (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta g a - 2)) ∂ρ) =
        if g / 2 < a ∧ a < Q g + 2/g then
          ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
            Real.Gamma (8/g^2-1))
        else ∞ := by
  obtain ⟨ρ,hρ,-⟩ := limit_exists_unique hg hg'
  have := hρ.prob
  have hw := convergence hg hg' h hρ
  refine ⟨ρ,⟨hρ.prob,hρ.support,hw,hρ.formula hg hg'⟩,?_⟩
  rintro ν ⟨hν,hs,ht,-⟩
  exact unique_on_unit (hs.mono fun _ h' => Ioc_subset_Icc_self h')
    (hρ.support.mono fun _ h' => Ioc_subset_Icc_self h')
    (fun f hf => tendsto_nhds_unique (ht f hf) (hw f hf))

end Thesis.Chordal

end
end
