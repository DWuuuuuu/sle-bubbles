module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass

-- Source: Stage1/GammaProduct.lean
/-!
# The Gamma product in Proposition 1.1.5

Use γ as the parameter, so κ = γ². Euler's approximants at the four
arguments share the same powers and factorials. Cancelling *before*
taking a limit avoids a separate Weierstrass product theorem.
-/
@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Thesis.Radius

def Q (g : ℝ) := 2 / g + g / 2
def delta (g a : ℝ) := a * (Q g - a / 2) / 2
def power (g a : ℝ) := 2 * delta g a - 2
def shape (g : ℝ) := 8 / g ^ 2 - 1
def leftArg (g a : ℝ) := 2 * a / g - 1
def rightArg (g a : ℝ) := 8 / g ^ 2 + 1 - 2 * a / g
def rate (g : ℝ) (j : ℕ) := g ^ 2 / 8 * (1 + j) * (shape g + j)
def ratio (g a : ℝ) := Gamma (leftArg g a) * Gamma (rightArg g a) / Gamma (shape g)
def inside (g a : ℝ) := g / 2 < a ∧ a < Q g + 2 / g

variable {g a : ℝ}

theorem shape_gt (hg : 0 < g) (hg' : g < 2) : 1 < shape g := by
  unfold shape
  have : 2 < 8 / g ^ 2 := (lt_div_iff₀ (by positivity : 0 < g ^ 2)).mpr (by nlinarith)
  linarith

theorem rate_zero (hg : 0 < g) : rate g 0 = 1 - g ^ 2 / 8 := by
  simp only [rate, shape, Nat.cast_zero, add_zero]
  field_simp

theorem rate_lower (hg : 0 < g) (hg' : g < 2) (j : ℕ) :
    0 < rate g 0 ∧ rate g 0 ≤ rate g j := by
  have hs : 0 < shape g := lt_trans zero_lt_one (shape_gt hg hg')
  simp only [rate, Nat.cast_zero, add_zero, mul_one]
  constructor
  · positivity
  · nlinarith [show 0 ≤ g ^ 2 * (j : ℝ) * (1 + shape g + j) by positivity]

theorem first_factor (hg : 0 < g) (a : ℝ) :
    rate g 0 + power g a = (a - g / 2) * (Q g + 2 / g - a) / 2 := by
  rw [rate_zero hg]
  unfold power delta Q
  field_simp
  ring

/-- Exact open interval, including failure at both endpoints. -/
theorem admissible_iff (hg : 0 < g) (a : ℝ) :
    0 < rate g 0 + power g a ↔ inside g a := by
  rw [first_factor hg, div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 2), mul_pos_iff]
  have h : g / 2 < Q g + 2 / g := by
    unfold Q
    linarith [show 0 < 2 / g by positivity]
  simp only [inside, sub_pos, sub_neg]
  exact or_iff_left (fun ⟨h₁,h₂⟩ => by linarith)

theorem arguments_pos (hg : 0 < g) (ha : inside g a) :
    0 < leftArg g a ∧ 0 < rightArg g a := by
  unfold inside Q at ha
  unfold leftArg rightArg
  constructor
  · rw [sub_pos, lt_div_iff₀ hg]
    linarith
  · rw [sub_pos, div_lt_iff₀ hg]
    have he : (8 / g ^ 2 + 1) * g = 2 * (2/g + g/2 + 2/g) := by
      field_simp
      ring
    rw [he]
    linarith

/-- Euler's approximants for a balanced quotient of four Gamma functions. -/
theorem balanced_product {s t h : ℝ} (hsum : s + t = 1 + h) (hh : 0 < h) :
    Tendsto (fun N : ℕ => ∏ j ∈ range (N+1),
      ((1 + (j:ℝ)) * (h + j)) / ((s + j) * (t + j))) atTop
      (𝓝 (Gamma s * Gamma t / Gamma h)) := by
  have hlim := ((GammaSeq_tendsto_Gamma s).mul (GammaSeq_tendsto_Gamma t)).div
    ((GammaSeq_tendsto_Gamma 1).mul (GammaSeq_tendsto_Gamma h))
    (by rw [Gamma_one, one_mul]; exact (Gamma_pos_of_pos hh).ne')
  rw [Gamma_one, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnz : (n : ℝ) ^ (1 + h) * ((n.factorial : ℝ) * n.factorial) ≠ 0 := by positivity
  have reorder (a b c d : ℝ) : a*b*(c*d) = a*c*(b*d) := by ring
  simp only [GammaSeq, Pi.div_apply]
  rw [div_mul_div_comm, div_mul_div_comm, reorder ((n : ℝ)^s),
    reorder ((n : ℝ)^(1:ℝ)), ← Real.rpow_add hn', ← Real.rpow_add hn', hsum,
    div_div_div_comm, div_self hnz, one_div, inv_div,
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- The nth ratio is one exponential transform, with no division by a
possibly vanishing Gamma function. -/
theorem factor_real (hg : 0 < g) (a : ℝ) (j : ℕ) :
    rate g j / (rate g j + power g a) =
      ((1 + (j:ℝ)) * (shape g + j)) /
        ((leftArg g a + j) * (rightArg g a + j)) := by
  have he : rate g j + power g a =
      (g^2 / 8) * ((leftArg g a + j) * (rightArg g a + j)) := by
    unfold rate power delta Q shape leftArg rightArg
    field_simp
    ring
  rw [he, rate, mul_assoc, mul_div_mul_left _ _ (by positivity : g^2 / 8 ≠ 0)]

theorem product_limit (hg : 0 < g) (hg' : g < 2) (a : ℝ) :
    Tendsto (fun N : ℕ => ∏ j ∈ range (N+1), rate g j / (rate g j + power g a))
      atTop (𝓝 (ratio g a)) := by
  simp_rw [factor_real hg]
  exact balanced_product (by unfold leftArg rightArg shape; ring) (by linarith [shape_gt hg hg'])

theorem ratio_reflect (hg : 0 < g) (a : ℝ) : ratio g (2 * Q g - a) = ratio g a := by
  have h1 : leftArg g (2 * Q g - a) = rightArg g a := by
    unfold leftArg rightArg Q
    field_simp
    ring
  have h2 : rightArg g (2 * Q g - a) = leftArg g a := by
    unfold leftArg rightArg Q
    field_simp
    ring
  rw [ratio, ratio, h1, h2, mul_comm]

theorem normalized (hg : 0 < g) (hg' : g < 2) :
    ratio g g = 1 ∧ ratio g (4/g) = 1 := by
  have h : (2:ℝ) * g / g = 2 := by field_simp
  have h1 : leftArg g g = 1 := by unfold leftArg; rw [h]; norm_num
  have h2 : rightArg g g = shape g := by unfold rightArg shape; rw [h]; ring
  have he : 4/g = 2 * Q g - g := by unfold Q; ring
  have hs := Real.Gamma_pos_of_pos (lt_trans zero_lt_one (shape_gt hg hg'))
  rw [he, ratio_reflect hg, and_self, ratio, h1, h2, Gamma_one, one_mul, div_self hs.ne']

end Thesis.Radius

end
end

-- Source: Stage1/Exponentials.lean
/-!
# The exponential representation, §5.2.1

All moments are nonnegative Lebesgue integrals with values in [0,∞].
At the pole the integral is infinite, even though division by zero in ℝ
is defined. No finite-moment formula is used at or beyond the pole.
-/
@[expose] public section
noncomputable section
open Real Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Thesis.Radius

def weight (q x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q * x))

theorem measurable_weight (q : ℝ) : Measurable (weight q) := by
  unfold weight
  fun_prop

theorem exponential_nonneg (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF r), 0 ≤ x
  apply (ae_withDensity_iff (measurable_exponentialPDFReal r).ennreal_ofReal).mpr
  exact Eventually.of_forall fun x hx => le_of_not_gt fun h => hx (exponentialPDF_of_neg h)

theorem exponential_transform {r q : ℝ} (hr : 0 < r) (hq : 0 < r + q) :
    ∫⁻ x, weight q x ∂expMeasure r = ENNReal.ofReal (r / (r + q)) := by
  change ∫⁻ x, weight q x ∂volume.withDensity (exponentialPDF r) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (show Measurable (exponentialPDF r) from
    (measurable_exponentialPDFReal r).ennreal_ofReal) (measurable_weight q)]
  have h : exponentialPDF r * weight q = fun x =>
      ENNReal.ofReal (r / (r + q)) * exponentialPDF (r + q) x := by
    funext x
    rw [Pi.mul_apply]
    rcases lt_or_ge x 0 with hx | hx
    · rw [exponentialPDF_of_neg hx, exponentialPDF_of_neg hx, zero_mul, mul_zero]
    rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, weight,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add, show -(r*x) + -q*x = -((r+q)*x) by ring,
      ← mul_assoc, div_mul_cancel₀ _ hq.ne']
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exponentialPDF_eq_one hq, mul_one]

theorem exponential_pole {r q : ℝ} (hr : 0 < r) (hq : r + q ≤ 0) :
    ∫⁻ x, weight q x ∂expMeasure r = ∞ := by
  change ∫⁻ x, weight q x ∂volume.withDensity (exponentialPDF r) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (show Measurable (exponentialPDF r) from
    (measurable_exponentialPDFReal r).ennreal_ofReal) (measurable_weight q)]
  apply top_unique
  calc
    ∞ = ∫⁻ _ in Set.Ici (0:ℝ), ENNReal.ofReal r := by
      rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
    _ ≤ ∫⁻ x in Set.Ici (0:ℝ), (exponentialPDF r * weight q) x := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [Pi.mul_apply, exponentialPDF_of_nonneg hx, weight,
        ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply le_mul_of_one_le_right hr.le
      rw [Real.one_le_exp_iff]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (show 0 ≤ x from hx)]
    _ ≤ _ := setLIntegral_le_lintegral _ _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : ℝ}

/-- Independent exponentials of the rates in the thesis, before any link to SLE. -/
structure Clocks (g : ℝ) (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop where
  meas : ∀ j, Measurable (X j)
  law : ∀ j, μ.map (X j) = expMeasure (rate g j)
  indep : iIndepFun X μ

theorem clocks_exist (hg : 0 < g) (hg' : g < 2) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ X : ℕ → Ω → ℝ,
      IsProbabilityMeasure μ ∧ Clocks g μ X := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate g j)) := fun j =>
    isProbabilityMeasure_expMeasure ((rate_lower hg hg' j).1.trans_le (rate_lower hg hg' j).2)
  obtain ⟨Ω', m, ν, X, hm, hl, hi, hp⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ => ℝ) (fun j => expMeasure (rate g j))
  exact ⟨Ω', m, ν, X, hp, hm, fun j => (hl j).map_eq, hi⟩

variable {X : ℕ → Ω → ℝ}

theorem Clocks.nonneg (c : Clocks g μ X) : ∀ᵐ w ∂μ, ∀ j, 0 ≤ X j w := by
  apply ae_all_iff.mpr
  intro j
  apply (ae_map_iff (c.meas j).aemeasurable measurableSet_Ici).mp
  rw [c.law]
  exact exponential_nonneg _

def trunc (X : ℕ → Ω → ℝ) (N : ℕ) (w : Ω) : ℝ :=
  Real.exp (-∑ j ∈ range (N + 1), X j w)

omit [MeasurableSpace Ω] in
theorem trunc_pos (X : ℕ → Ω → ℝ) (N : ℕ) (w : Ω) : 0 < trunc X N w :=
  Real.exp_pos _

theorem Clocks.trunc_meas (c : Clocks g μ X) (N : ℕ) : Measurable (trunc X N) := by
  have := c.meas
  unfold trunc
  fun_prop

omit [MeasurableSpace Ω] in
theorem trunc_pow (X : ℕ → Ω → ℝ) (N : ℕ) (w : Ω) (q : ℝ) :
    ENNReal.ofReal ((trunc X N w) ^ q) = ∏ j ∈ range (N+1), weight q (X j w) := by
  rw [trunc, ← Real.exp_mul, neg_mul, mul_comm, ← neg_mul, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  rfl

theorem Clocks.finite_transform (c : Clocks g μ X) (hg : 0 < g) (hg' : g < 2)
    {q : ℝ} (hq : 0 < rate g 0 + q) (N : ℕ) :
    (∫⁻ w, ENNReal.ofReal ((trunc X N w) ^ q) ∂μ) =
      ENNReal.ofReal (∏ j ∈ range (N+1), rate g j / (rate g j + q)) := by
  have hpos (j) := (rate_lower hg hg' j).1.trans_le (rate_lower hg hg' j).2
  have hqj (j) : 0 < rate g j + q := by linarith [(rate_lower hg hg' j).2]
  have hi : iIndepFun (fun j w => weight q (X j w)) μ :=
    c.indep.comp (γ := fun _ => ℝ≥0∞) (fun _ => weight q) (fun _ => measurable_weight q)
  simp_rw [trunc_pow]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
    (fun j => (measurable_weight q).comp (c.meas j)),
    ENNReal.ofReal_prod_of_nonneg (fun j _ => (div_pos (hpos j) (hqj j)).le)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← lintegral_map (measurable_weight q) (c.meas j), c.law,
    exponential_transform (hpos j) (hqj j)]

end Thesis.Radius

end
end

-- Source: Stage1/Uniqueness.lean
/-!
# Compact moment determinacy

An alternative to invoking uniqueness of Laplace transforms. The radius
ratio lies in [0,1], so just the nonnegative integer moments determine
its law. The statement uses the actual probability measures on ℝ.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Thesis.Radius

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem power_integrable (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Integrable (fun x => x ^ n) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 n)]
  exact pow_le_one₀ hx.1 hx.2

theorem poly_integrals (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1)
    (h : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) μ ∧ Integrable (fun x => p.eval x) ν ∧
      (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, by
      rw [integral_add hp.1 hq.1, integral_add hp.2.1 hq.2.1, hp.2.2, hq.2.2]⟩
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact ⟨(power_integrable hμ n).const_mul c, (power_integrable hν n).const_mul c, by
      rw [integral_const_mul, integral_const_mul, h]⟩

theorem unit_interval_unique (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1)
    (h : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (x^n) ∂μ) = ∫⁻ x, ENNReal.ofReal (x^n) ∂ν) :
    μ = ν := by
  have hnat (n : ℕ) : (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ => x^n)
          (hμ.mono fun x hx => pow_nonneg hx.1 _) (power_integrable hμ n).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ => x^n)
          (hν.mono fun x hx => pow_nonneg hx.1 _) (power_integrable hν n).aestronglyMeasurable,
        h]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hne
  let δ := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (δ / 3) (by linarith)
  obtain ⟨ip, jp, eq⟩ := poly_integrals hμ hν hnat p
  have approx (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0:ℝ) 1) (hi : Integrable (fun x => p.eval x) ρ) :
      |(∫ x, p.eval x ∂ρ) - ∫ x, f x ∂ρ| ≤ δ / 3 := by
    rw [← integral_sub hi (f.integrable (μ := ρ)), ← Real.norm_eq_abs]
    have hb : ∀ᵐ x ∂ρ, ‖p.eval x - f x‖ ≤ δ / 3 :=
      hρ.mono fun x hx => by rw [Real.norm_eq_abs]; exact (hp x hx).le
    simpa using norm_integral_le_of_norm_le_const hb
  have a := abs_le.mp (approx μ hμ ip)
  have b := abs_le.mp (approx ν hν jp)
  have : δ ≤ δ/3 + δ/3 := by
    unfold δ at *
    rw [abs_le]
    constructor <;> linarith
  linarith
end Thesis.Radius

end
end

-- Source: Stage1/RadiusLaw.lean
/-!
# The negative moments and both poles in §5.2.1

The input from the stochastic calculation is only the sequence of positive
integer moments. Construct a comparison variable from independent exponentials.
An infimum of decreasing products is defined even before its strict positivity
is known. Equality of laws transfers positivity from the physical radius.
-/
@[expose] public section
noncomputable section
open Real Filter Topology Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Thesis.Radius

def moment (ρ : Measure ℝ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x ^ q) ∂ρ

/-- Only positive integer discounts are required. The zeroth moment is one. -/
def IntegerInput (g : ℝ) (ρ : Measure ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun N : ℕ => ENNReal.ofReal
    (∏ j ∈ Finset.range (N+1), rate g j / (rate g j + k)))
      atTop (𝓝 (moment ρ k))

def model {Ω : Type*} (X : ℕ → Ω → ℝ) (w : Ω) : ℝ := ⨅ N, trunc X N w

variable {Ω : Type*} {X : ℕ → Ω → ℝ} {w : Ω}

theorem model_nonneg (X : ℕ → Ω → ℝ) (w : Ω) : 0 ≤ model X w :=
  le_ciInf fun N => (trunc_pos X N w).le

theorem model_le (X : ℕ → Ω → ℝ) (w : Ω) (N : ℕ) : model X w ≤ trunc X N w :=
  ciInf_le ⟨0, by rintro _ ⟨n,rfl⟩; exact (trunc_pos X n w).le⟩ N

theorem trunc_le_one (hx : ∀ j, 0 ≤ X j w) (N : ℕ) : trunc X N w ≤ 1 := by
  rw [trunc, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => hx i

theorem trunc_anti (hx : ∀ j, 0 ≤ X j w) : Antitone (fun n => trunc X n w) := by
  refine antitone_nat_of_succ_le fun n => ?_
  simp only [trunc, Real.exp_le_exp, neg_le_neg_iff]
  rw [Finset.sum_range_succ _ (n+1)]
  exact le_add_of_nonneg_right (hx _)

theorem trunc_tendsto (hx : ∀ j, 0 ≤ X j w) :
    Tendsto (fun n => trunc X n w) atTop (𝓝 (model X w)) :=
  tendsto_atTop_ciInf (trunc_anti hx) ⟨0, by rintro _ ⟨n,rfl⟩; exact (trunc_pos X n w).le⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {g : ℝ}

theorem Clocks.meas_model (c : Clocks g μ X) : Measurable (model X) :=
  Measurable.iInf c.trunc_meas

theorem Clocks.support (c : Clocks g μ X) :
    ∀ᵐ x ∂μ.map (model X), x ∈ Icc (0:ℝ) 1 := by
  apply (ae_map_iff c.meas_model.aemeasurable measurableSet_Icc).mpr
  exact c.nonneg.mono fun w hw =>
    ⟨model_nonneg X w, (model_le X w 0).trans (trunc_le_one hw 0)⟩

theorem Clocks.moment_eq (c : Clocks g μ X) (q : ℝ) :
    moment (μ.map (model X)) q = ∫⁻ w, ENNReal.ofReal ((model X w)^q) ∂μ :=
  lintegral_map (by fun_prop) c.meas_model

/-- Bounded convergence for nonnegative powers, monotone convergence for
negative powers. Strict positivity is used only in the latter case. -/
theorem Clocks.moment_limit (c : Clocks g μ X) (hg : 0 < g) (hg' : g < 2)
    {q : ℝ} (hq : 0 < rate g 0 + q) (hpos : 0 ≤ q ∨ ∀ᵐ w ∂μ, 0 < model X w) :
    Tendsto (fun N : ℕ => ENNReal.ofReal
      (∏ j ∈ Finset.range (N+1), rate g j / (rate g j + q))) atTop
      (𝓝 (moment (μ.map (model X)) q)) := by
  have := c.indep.isProbabilityMeasure
  let F (N : ℕ) (w : Ω) := ENNReal.ofReal (trunc X N w ^ q)
  have hm (n) : Measurable (F n) := by
    have := c.trunc_meas n
    unfold F
    fun_prop
  have hlim : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop
      (𝓝 (ENNReal.ofReal (model X w ^ q))) := by
    have hn : ∀ᵐ w ∂μ, model X w ≠ 0 ∨ 0 ≤ q := by
      rcases hpos with h | h
      · exact Eventually.of_forall fun _ => Or.inr h
      · exact h.mono fun _ hw => Or.inl hw.ne'
    filter_upwards [c.nonneg, hn] with w hw h
    exact ENNReal.tendsto_ofReal ((trunc_tendsto hw).rpow_const h)
  rw [c.moment_eq]
  simp_rw [← c.finite_transform hg hg' hq]
  rcases le_total 0 q with h | h
  · apply tendsto_lintegral_of_dominated_convergence (fun _ => 1) hm _ _ hlim
    · intro n
      filter_upwards [c.nonneg] with w hw
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (trunc_pos X n w).le
        (trunc_le_one hw n) h)).trans_eq ENNReal.ofReal_one
    · simp
  · apply lintegral_tendsto_of_tendsto_of_monotone (fun n => (hm n).aemeasurable) _ hlim
    filter_upwards [c.nonneg] with w hw
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (trunc_pos X j w) (trunc_anti hw hij) h)

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

theorem Clocks.identify (c : Clocks g μ X) (hg : 0 < g) (hg' : g < 2)
    (hs : ∀ᵐ x ∂ρ, x ∈ Ioc (0:ℝ) 1) (hi : IntegerInput g ρ) :
    μ.map (model X) = ρ := by
  have := c.indep.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (model X)) := ⟨by rw [Measure.map_apply c.meas_model MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply unit_interval_unique c.support (hs.mono fun _ hx => ⟨hx.1.le,hx.2⟩)
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  have hr := (rate_lower hg hg' 0).1
  have ht := c.moment_limit hg hg' (q := k) (by positivity) (Or.inl (by positivity))
  simpa only [moment, Real.rpow_natCast] using
    tendsto_nhds_unique ht (hi k (Nat.pos_of_ne_zero hk))

theorem Clocks.diverge (c : Clocks g μ X) (hg : 0 < g) (hg' : g < 2)
    (hpos : ∀ᵐ w ∂μ, 0 < model X w) {q : ℝ} (hq : rate g 0 + q ≤ 0) :
    moment (μ.map (model X)) q = ∞ := by
  have hr := (rate_lower hg hg' 0).1
  rw [c.moment_eq]
  apply top_unique
  calc
    ∞ = ∫⁻ w, weight q (X 0 w) ∂μ := by
      rw [← lintegral_map (measurable_weight q) (c.meas 0), c.law, exponential_pole hr hq]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hpos] with w hw
      have hb := Real.rpow_le_rpow_of_nonpos hw (model_le X w 0) (by linarith : q ≤ 0)
      have h := ENNReal.ofReal_le_ofReal hb
      simpa only [trunc_pow, zero_add, Finset.prod_range_one] using h

/-- Proposition 1.1.5, given just the positive integer radius moments of
the conditioned law. All negative moments, including both poles, are conclusions. -/
theorem radius_moments (hg : 0 < g) (hg' : g < 2)
    (hs : ∀ᵐ x ∂ρ, x ∈ Ioc (0:ℝ) 1) (hi : IntegerInput g ρ) (a : ℝ) :
    (inside g a → moment ρ (power g a) = ENNReal.ofReal (ratio g a)) ∧
    (¬ inside g a → moment ρ (power g a) = ∞) := by
  obtain ⟨Ω', m, ν, Y, hp, c⟩ := clocks_exist hg hg'
  have heq := c.identify hg hg' hs hi
  have hpos : ∀ᵐ w ∂ν, 0 < model Y w := by
    apply (ae_map_iff c.meas_model.aemeasurable measurableSet_Ioi).mp
    rw [heq]
    exact hs.mono fun _ hx => hx.1
  rw [← heq]
  constructor
  · intro ha
    exact tendsto_nhds_unique
      (c.moment_limit hg hg' ((admissible_iff hg a).mpr ha) (Or.inr hpos))
      (ENNReal.tendsto_ofReal (product_limit hg hg' a))
  · intro ha
    exact c.diverge hg hg' hpos (le_of_not_gt (mt (admissible_iff hg a).mp ha))

end Thesis.Radius

end
end

-- Source: Stage1/Series.lean
/-!
# The normalized series in the two-endpoint problem

Write s = 1-c, and b for the product of the two upper hypergeometric
parameters (their sum is 1). Then the series is real even for conjugate
roots. The index-shift argument here is an alternative to Gauss summation.
-/
@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Thesis.Exit

def coeff (s b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff s b n * ((n:ℝ)*(n+1)+b) / (((n:ℝ)+1)*(n+1+s))

def H (s b x : ℝ) := ∑' n : ℕ, coeff s b n * x^n
def Z (s b : ℝ) := ∑' n : ℕ, coeff s b n

variable {s : ℝ}

theorem coeff_drop (hs : 0 < s) (b : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, s/2 * |coeff s b n| + (↑(n+1:ℕ):ℝ) * |coeff s b (n+1)|
      ≤ (n:ℝ) * |coeff s b n| := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (-b) ((b+s/2*(1+s))/(s/2)))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hbound := (max_lt_iff.mp (hN.trans_le hn'))
  have hb := (div_lt_iff₀ (by positivity : 0 < s/2)).mp hbound.2
  have hp : 0 ≤ (n:ℝ)*(n+1)+b := by nlinarith [hbound.1]
  rw [coeff, abs_div, abs_mul, abs_of_nonneg hp, abs_of_pos (by positivity :
    0 < ((n:ℝ)+1)*(n+1+s)), Nat.cast_succ]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb.le (abs_nonneg (coeff s b n))]

theorem coeff_summable (hs : 0 < s) (b : ℝ) : Summable (coeff s b) := by
  obtain ⟨N,hN⟩ := coeff_drop hs b
  apply summable_abs_iff.mp
  rw [← summable_nat_add_iff N]
  apply summable_of_sum_range_le (fun _ => abs_nonneg _)
    (c := N * |coeff s b N| / (s/2))
  intro m
  rw [le_div_iff₀ (by positivity : 0 < s/2)]
  have h (k : ℕ) :
      (∑ j ∈ range k, |coeff s b (j+N)|) * (s/2) +
      ((k+N:ℕ):ℝ) * |coeff s b (k+N)| ≤ N * |coeff s b N| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, show k+1+N = k+N+1 by omega]
      linarith [hN (k+N) (by omega)]
  exact (le_add_of_nonneg_right (by positivity)).trans (h m)

theorem coeff_boundary (hs : 0 < s) (b : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff s b n) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := coeff_drop hs b
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : ∃ n ≥ N, (n:ℝ)*|coeff s b n| < ε := by
    by_contra! hn
    apply Real.not_summable_one_div_natCast
    rw [← summable_nat_add_iff (N+1)]
    have h := (summable_nat_add_iff (f := fun n => |coeff s b n|) (N+1)).mpr
      (coeff_summable hs b).abs
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.div_const ε)
    intro n
    have hp : 0 < ((n + (N+1) : ℕ):ℝ) := by positivity
    rw [div_le_div_iff₀ hp hε, one_mul, mul_comm]
    exact hn _ (by omega)
  obtain ⟨m,hm,hm'⟩ := hsmall
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  induction n, hn using Nat.le_induction with
  | base => exact hm'
  | succ n hn ih =>
    exact lt_of_le_of_lt ((le_add_of_nonneg_left (by positivity)).trans
      (hN n (hm.trans hn))) ih

theorem coeff_shift (hs : 0 < s) (b : ℝ) (n : ℕ) :
    coeff (s+1) b n = coeff s b n * (1+s) / (n+1+s) := by
  induction n with
  | zero => simp [coeff, (show 1+s ≠ 0 by positivity)]
  | succ n ih =>
    rw [coeff, ih, coeff, Nat.cast_succ]
    field_simp
    ring

theorem series_shift (hs : 0 < s) (b : ℝ) :
    (1+s)*s * Z s b = ((1+s)*s + b) * Z (s+1) b := by
  have step (n : ℕ) :
      ((1+s)*s+b) * coeff (s+1) b n - (1+s)*s * coeff s b n =
      (1+s)*(((n+1:ℕ):ℝ)*coeff s b (n+1) - (n:ℝ)*coeff s b n) := by
    rw [coeff_shift hs, coeff, Nat.cast_succ]
    field_simp
    ring
  have lim := (((coeff_summable (show 0 < s+1 by positivity) b).hasSum.mul_left ((1+s)*s+b)).sub
    ((coeff_summable hs b).hasSum.mul_left ((1+s)*s))).tendsto_sum_nat
  have aux : Tendsto (fun n : ℕ => (1+s)*((n:ℝ)*coeff s b n)) atTop (𝓝 0) := by
    simpa using (coeff_boundary hs b).const_mul (1+s)
  have hh : ((1+s)*s+b)*Z (s+1) b - (1+s)*s*Z s b = 0 := by
    apply tendsto_nhds_unique lim
    apply aux.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [step, ← Finset.mul_sum]
    rw [Finset.sum_range_sub (fun j => (j:ℝ)*coeff s b j)]
    simp
  exact (sub_eq_zero.mp hh).symm

theorem H_zero (hs : 0 < s) (b : ℝ) : Tendsto (H s b) (𝓝 0) (𝓝 1) := by
  have he : (∑' n : ℕ, coeff s b n * (0:ℝ)^n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [coeff]
    · intro n hn
      simp [zero_pow hn]
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence (coeff_summable hs b).abs
  · intro n
    exact ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow n).const_mul _
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with x hx n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
      (abs_lt.mpr hx).le)

theorem coeff_bound (hs : 0 < s) (b : ℝ) (m n : ℕ) :
    |coeff (s+m) b n| ≤ |coeff s b n| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, coeff_shift (by positivity : 0 < s+m),
      abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1+(s+m)),
      abs_of_pos (by positivity : 0 < (n:ℝ)+1+(s+m))]
    exact le_trans ((div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (abs_nonneg _))) ih

theorem coeff_limit (s b : ℝ) (n : ℕ) :
    Tendsto (fun m : ℕ => coeff (s+m) b n) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    simp only [Nat.succ_ne_zero, ite_false, coeff]
    apply (ih.mul_const _).div_atTop
    exact Tendsto.const_mul_atTop (by positivity)
      (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))

theorem Z_limit (hs : 0 < s) (b : ℝ) :
    Tendsto (fun m : ℕ => Z (s+m) b) atTop (𝓝 1) := by
  have he : (∑' n : ℕ, if n = 0 then (1:ℝ) else 0) = 1 := by simp
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence (coeff_summable hs b).abs (coeff_limit s b)
  exact Eventually.of_forall fun m n => by
    rw [Real.norm_eq_abs]
    exact coeff_bound hs b m n

theorem Z_pos (hs : 0 < s) {b : ℝ} (hb : 0 < (1+s)*s + b) : 0 < Z s b := by
  by_contra! h
  have Hle (m : ℕ) : Z (s+m) b ≤ 0 := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have hm : 0 < (1+(s+m))*(s+m) + b := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      refine nonpos_of_mul_nonpos_right ?_ hm
      rw [← series_shift (by positivity : 0 < s+m) b]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ih
  exact one_pos.not_ge (le_of_tendsto (Z_limit hs b) (Eventually.of_forall Hle))

end Thesis.Exit

end
end

-- Source: Stage1/ExitLaw.lean
/-!
# From the exit problem to the radius moment law

For s = 1-c, the upper parameters have sum 1 and product s(1-s)+8ξ/κ.
Only that product enters the recurrence. Shifting s at fixed product
telescopes the ratio of the endpoint values. This avoids using Gauss
summation as an external theorem.
-/
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Finset Thesis.Radius
open scoped ENNReal
namespace Thesis.Exit

def param (g k : ℝ) := shape g / 2 * (1 - shape g / 2) + 8*k/g^2
def F (s b x : ℝ) := x^s * H s b x / Z s b

variable {g s : ℝ}

theorem endpoints (hs : 0 < s) {b : ℝ} (hb : 0 < (1+s)*s+b) :
    F s b 0 = 0 ∧ F s b 1 = 1 := by
  have he : H s b 1 = Z s b := by simp [H, Z]
  simp [F, Real.zero_rpow hs.ne', he, (Z_pos hs hb).ne']

theorem exit_ratio (hs : 0 < s) (a b : ℝ) :
    Tendsto (fun x => F s b x / F s a x) (𝓝[>] (0:ℝ)) (𝓝 (Z s a / Z s b)) := by
  have h := ((H_zero hs b).div (H_zero hs a) one_ne_zero).div_const (Z s b / Z s a)
  rw [div_one, one_div, inv_div] at h
  apply (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [F, F, div_div_div_comm, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx s).ne']
  rfl

theorem shift_factor (hg : 0 < g) (k : ℝ) (m : ℕ) :
    g^2/8 * ((1+(shape g/2+m))*(shape g/2+m)+param g k) = rate g m + k := by
  unfold param rate
  field_simp
  ring

theorem endpoint_pos (hg : 0 < g) (hg' : g < 2) {k : ℝ} (hk : 0 ≤ k) (m : ℕ) :
    0 < Z (shape g/2 + m) (param g k) := by
  have hs : 0 < shape g := by linarith [shape_gt hg hg']
  apply Z_pos (by positivity)
  apply pos_of_mul_pos_right _ (show 0 ≤ g^2 / 8 by positivity)
  rw [shift_factor hg]
  exact add_pos_of_pos_of_nonneg ((rate_lower hg hg' m).1.trans_le (rate_lower hg hg' m).2) hk

def quotient (g k : ℝ) (m : ℕ) :=
  Z (shape g/2 + m) (param g 0) / Z (shape g/2 + m) (param g k)

theorem quotient_step (hg : 0 < g) (hg' : g < 2) (k : ℝ) (m : ℕ) :
    quotient g k m = rate g m / (rate g m+k) * quotient g k (m+1) := by
  have hs : 0 < shape g := by linarith [shape_gt hg hg']
  let y := shape g/2 + m
  have hy : 0 < y := by unfold y; positivity
  have hz (a : ℝ) :
      (g^2/8*((1+y)*y)) * Z y (param g a) = (rate g m+a) * Z (y+1) (param g a) := by
    rw [mul_assoc, series_shift hy, ← mul_assoc, ← shift_factor hg a]
  have h0 := hz 0
  rw [add_zero] at h0
  unfold quotient
  rw [Nat.cast_succ, ← add_assoc, ← mul_div_mul_left _ _
    (show g^2/8*((1+y)*y) ≠ 0 by positivity), h0, hz k, mul_div_mul_comm]

theorem quotient_prod (hg : 0 < g) (hg' : g < 2) (k : ℝ) (N : ℕ) :
    quotient g k 0 = (∏ j ∈ range N, rate g j / (rate g j + k)) * quotient g k N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_assoc, ← quotient_step hg hg' k n, ← ih]

theorem quotient_limit (hg : 0 < g) (hg' : g < 2) {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun N : ℕ => ∏ j ∈ range (N+1), rate g j / (rate g j + k)) atTop
      (𝓝 (quotient g k 0)) := by
  have hs : 0 < shape g/2 := by linarith [shape_gt hg hg']
  have hq : Tendsto (quotient g k) atTop (𝓝 1) := by
    have h := (Z_limit hs (param g 0)).div (Z_limit hs (param g k)) one_ne_zero
    rw [div_one] at h
    exact h
  have h := (tendsto_const_nhds (x := quotient g k 0)).div
    (hq.comp (tendsto_add_atTop_nat 1)) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  have hpos : 0 < quotient g k (n+1) :=
    div_pos (endpoint_pos hg hg' le_rfl _) (endpoint_pos hg hg' hk _)
  exact (div_eq_iff hpos.ne').mpr (quotient_prod hg hg' k (n+1))

/-- Only the identification of the radius law with a limit of conditional
exit solutions at positive integer discounts. No Gamma values are assumed. -/
def ExitInput (g : ℝ) (ρ : Measure ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun x => ENNReal.ofReal
    (F (shape g/2) (param g k) x / F (shape g/2) (param g 0) x))
    (𝓝[>] (0:ℝ)) (𝓝 (moment ρ k))

theorem from_exit {ρ : Measure ℝ} (hg : 0 < g) (hg' : g < 2) (hi : ExitInput g ρ) :
    IntegerInput g ρ := by
  intro k hk
  have hval := tendsto_nhds_unique (hi k hk) (ENNReal.tendsto_ofReal
    (exit_ratio (show 0 < shape g/2 by linarith [shape_gt hg hg']) (param g 0) (param g k)))
  rw [hval]
  simpa only [quotient, Nat.cast_zero, add_zero] using
    ENNReal.tendsto_ofReal (quotient_limit hg hg' (Nat.cast_nonneg k))

/-- Proposition 1.1.5, conditional on the stochastic input from §5.2.1. -/
theorem proposition_1_1_5 {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hg : 0 < g) (hg' : g < 2) (hs : ∀ᵐ x ∂ρ, x ∈ Set.Ioc (0:ℝ) 1)
    (hi : ExitInput g ρ) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (x ^ (2 * delta g a - 2)) ∂ρ) =
      if g / 2 < a ∧ a < Q g + 2/g then
        ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
          Real.Gamma (8/g^2-1))
      else ∞ := by
  have h := radius_moments hg hg' hs (from_exit hg hg' hi) a
  split
  · exact h.1 (by assumption)
  · exact h.2 (by assumption)

end Thesis.Exit

end
end

-- Source: Stage1/Equation.lean
/-!
# Interior derivatives for the real exit series, §5.2.1

On any smaller interval termwise differentiation is justified by a
summable majorant. For the second derivative the bound uses n uₙ → 0.
-/
@[expose] public section
noncomputable section
open Real Filter Topology Set
namespace Thesis.Exit

def D (u : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)*u (n+1)
def series (u : ℕ → ℝ) (x : ℝ) := ∑' n : ℕ, u n * x^n

variable {u : ℕ → ℝ} {x s : ℝ}

theorem series_deriv (hu : Tendsto u atTop (𝓝 0)) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (series u) (series (D u) x) x ∧ Summable (fun n => D u n * x^n) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hx.2
  have hr0 := hx.1.trans hr
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr0]
  obtain ⟨C,hC⟩ := hu.abs.bddAbove_range
  have hbound (n : ℕ) : |u n| ≤ C := hC (mem_range_self _)
  have hsum : Summable (fun n : ℕ => C * (((n:ℝ)+1)*r^n)) := by
    simpa [add_mul] using ((summable_pow_mul_geometric_of_norm_lt_one 1 hrn).add
      (summable_geometric_of_norm_lt_one hrn)).mul_left C
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-r) r) :
      ‖D u n * y^n‖ ≤ C * (((n:ℝ)+1)*r^n) := by
    rw [Real.norm_eq_abs, D, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0:ℝ) < n+1), mul_comm _ |u (n+1)|, mul_assoc]
    exact mul_le_mul (hbound _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (by positivity))
      (by positivity) ((abs_nonneg _).trans (hbound 0))
  have hxr : x ∈ Ioo (-r) r := ⟨(neg_neg_of_pos hr0).trans hx.1,hr⟩
  refine ⟨?_, Summable.of_norm_bounded hsum (fun n => hb n x hxr)⟩
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n y => u (n+1) * y^(n+1))
    (g' := fun n y => D u n * y^n) hsum isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by simpa [D, mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_pow (n+1) y).const_mul (u (n+1))) hb
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_neg_of_pos hr0,hr0⟩) (by simp) hxr
  apply (h.const_add (u 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hsy : Summable (fun n : ℕ => u n * y^n) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hy.1.le hy.2).mul_left C) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hy.1]
    exact mul_le_mul_of_nonneg_right (hbound _) (pow_nonneg hy.1.le _)
  simpa [series] using (hsy.sum_add_tsum_nat_add 1).symm

theorem H_deriv (hs : 0 < s) (b : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (H s b) (series (D (coeff s b)) x) x :=
  (series_deriv (coeff_summable hs b).tendsto_atTop_zero hx).1

theorem D_limit (hs : 0 < s) (b : ℝ) : Tendsto (D (coeff s b)) atTop (𝓝 0) := by
  unfold D
  simpa [Function.comp_def] using (coeff_boundary hs b).comp (tendsto_add_atTop_nat 1)

theorem mulX {f : ℕ → ℝ} {v : ℝ} (h0 : f 0 = 0)
    (h : HasSum (fun n => f (n+1)) v) : HasSum f v := by
  simpa [h0] using (hasSum_nat_add_iff (f := f) 1).mp h

theorem H_equation (hs : 0 < s) (b : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    x*(1-x)*series (D (D (coeff s b))) x +
    (1+s-2*x)*series (D (coeff s b)) x = b*H s b x := by
  let u := coeff s b
  have h0 : HasSum (fun n => u n * x^n) (H s b x) := by
    apply Summable.hasSum
    refine Summable.of_norm_bounded (coeff_summable hs b).abs ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have h1 : HasSum (fun n => D u n * x^n) (series (D u) x) :=
    (series_deriv (coeff_summable hs b).tendsto_atTop_zero hx).2.hasSum
  have h2 : HasSum (fun n => D (D u) n * x^n) (series (D (D u)) x) :=
    (series_deriv (D_limit hs b) hx).2.hasSum
  have h3 : HasSum (fun n : ℕ => (n:ℝ)*D u n * x^n) (x*series (D (D u)) x) := by
    apply mulX (by simp)
    apply (h2.mul_left x).congr_fun
    intro n
    simp only [Nat.cast_succ, D, pow_succ]
    ring
  have h4 : HasSum (fun n : ℕ => (n:ℝ)*(n+1)*u n * x^n)
      (x*(x*series (D (D u)) x + 2*series (D u) x)) := by
    apply mulX (by simp)
    apply ((h3.add (h1.mul_left 2)).mul_left x).congr_fun
    intro n
    simp only [Nat.cast_succ, D, pow_succ]
    ring
  have he : x*series (D (D u)) x + (1+s)*series (D u) x =
      x*(x*series (D (D u)) x + 2*series (D u) x) + b*H s b x := by
    refine (h3.add (h1.mul_left (1+s))).unique ?_
    apply (h4.add (h0.mul_left b)).congr_fun
    intro n
    simp only [D, u, coeff]
    field_simp
    ring
  dsimp [u] at he
  linarith only [he]

end Thesis.Exit

end
end

-- Source: Stage1/Diffusion.lean
/-!
# The two-endpoint problem and the remaining stochastic input

In the thesis s = 1-c and d = 8ξ/κ. The input below does not mention
the series, its limiting value, a product, or a Gamma function.
-/
@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory Thesis.Radius
open scoped ENNReal
namespace Thesis.Exit

def Solves (s d : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧
  ∃ f₁ f₂ : ℝ → ℝ, ∀ x ∈ Ioo (0:ℝ) 1,
    HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧
    x*(1-x)*f₂ x + (1-s)*(1-2*x)*f₁ x = d*f x

theorem H_continuous {s : ℝ} (hs : 0 < s) (b : ℝ) :
    ContinuousOn (H s b) (Icc 0 1) := by
  apply continuousOn_tsum _ (coeff_summable hs b).abs
  · intro n x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  · intro n
    exact continuousOn_const.mul (continuousOn_id.pow n)

/-- Substitution of x^s H(x)/H(1), with both derivatives justified on (0,1). -/
theorem solution {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    Solves s d (F s (s*(1-s) + d)) := by
  let b := s*(1-s)+d
  have hb : 0 < (1+s)*s+b := by unfold b; linarith
  have hz := (Z_pos hs hb).ne'
  let H₁ := series (D (coeff s b))
  let H₂ := series (D (D (coeff s b)))
  let f₁ (x : ℝ) := (s*x^(s-1)*H s b x + x^s*H₁ x)/Z s b
  let f₂ (x : ℝ) := (s*((s-1)*x^(s-1-1))*H s b x + s*x^(s-1)*H₁ x +
      (s*x^(s-1)*H₁ x + x^s*H₂ x))/Z s b
  refine ⟨?_, (endpoints hs hb).1, (endpoints hs hb).2, f₁, f₂, ?_⟩
  · exact ((continuousOn_id.rpow_const (fun _ _ => Or.inr hs.le)).mul
      (H_continuous hs b)).div_const _
  intro x hx
  have hxp := hx.1.ne'
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inl hxp)
  have hp' := Real.hasDerivAt_rpow_const (x := x) (p := s-1) (Or.inl hxp)
  have h := H_deriv hs b hx
  have h' := (series_deriv (D_limit hs b) hx).1
  refine ⟨(hp.fun_mul h).div_const _, (((hp'.const_mul s).fun_mul h).add
    (hp.fun_mul h')).div_const _, ?_⟩
  change x*(1-x)*f₂ x + (1-s)*(1-2*x)*f₁ x = d*F s b x
  calc
    _ = x^s * ((x*(1-x)*H₂ x + (1+s-2*x)*H₁ x) - s*(1-s)*H s b x) / Z s b := by
      dsimp only [f₁, f₂]
      rw [Real.rpow_sub_one hxp (s-1), Real.rpow_sub_one hxp s]
      field_simp
      ring
    _ = _ := by
      have eq : x*(1-x)*H₂ x + (1+s-2*x)*H₁ x = b*H s b x := H_equation hs b hx
      rw [eq, F, ← sub_mul, show b - s*(1-s) = d by unfold b; ring]
      ring

/-- The stochastic obligation. For each positive integer k, the limiting
conditional payoff is the k-th moment of the radius. The two functions are
specified just by their exit differential equations and boundary data. -/
def DiffusionInput (g : ℝ) (ρ : Measure ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ f f₀, Solves (shape g/2) (8*k/g^2) f →
    Solves (shape g/2) 0 f₀ → Tendsto (fun x => ENNReal.ofReal (f x / f₀ x))
    (𝓝[>] (0:ℝ)) (𝓝 (moment ρ k))

theorem diffusion_to_exit {g : ℝ} {ρ : Measure ℝ} (hg : 0 < g) (hg' : g < 2)
    (hi : DiffusionInput g ρ) : ExitInput g ρ := by
  intro k hk
  have hs : 0 < shape g / 2 := by linarith [shape_gt hg hg']
  apply hi k hk
  · exact solution hs (by positivity : 0 ≤ 8*(k:ℝ)/g^2)
  · simpa [param] using solution hs (le_refl (0:ℝ))

/-- Revised Proposition 1.1.5. All analysis after the stochastic exit
identification, including the negative moments and both endpoints. -/
theorem radius_from_diffusion {g : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hg : 0 < g) (hg' : g < 2) (hs : ∀ᵐ x ∂ρ, x ∈ Set.Ioc (0:ℝ) 1)
    (hi : DiffusionInput g ρ) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (x ^ (2 * delta g a - 2)) ∂ρ) =
      if g / 2 < a ∧ a < Q g + 2/g then
        ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
          Real.Gamma (8/g^2-1))
      else ∞ :=
  proposition_1_1_5 hg hg' hs (diffusion_to_exit hg hg' hi) a

end Thesis.Exit

end
end

-- Source: Stage1/Stopping.lean
/-!
# Passing from interior stopping to enclosure, §5.2.1

The starting coordinate is x = (1 - cos θ)/2. At the nth interior stop,
discount is exp(-τₙ) and state is the stopped x coordinate. The actual SLE
process, its martingale identity and convergence in law under enclosure
remain input data. No exit formula or radius moments are supplied.
-/
@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory Thesis.Radius
open scoped ENNReal
namespace Thesis.Exit

structure Samples (Ω : Type*) where
  discount : ℕ → Ω → ℝ
  state : ℕ → Ω → ℝ
  radius : Ω → ℝ
  encloses : Ω → Bool

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g x : ℝ} {S : Samples Ω} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

def Samples.payoff (s : Samples Ω) (φ : ℝ → ℝ) (w : Ω) : ℝ :=
  if s.encloses w then φ (s.radius w) else 0

/-- Local stopping, before either endpoint is reached. -/
structure InteriorStops (P : Measure Ω) (g x : ℝ) (s : Samples Ω) : Prop where
  limits : ∀ᵐ w ∂P,
    (∀ n, s.discount n w ∈ Icc (0:ℝ) 1 ∧ s.state n w ∈ Icc (0:ℝ) 1) ∧
    Tendsto (fun n => s.discount n w) atTop (𝓝 (s.radius w)) ∧
    Tendsto (fun n => s.state n w) atTop (𝓝 (if s.encloses w then (1:ℝ) else 0))
  stopped : ∀ (k : ℕ) (f : ℝ → ℝ), Solves (shape g/2) (8*k/g^2) f → ∀ n,
    Integrable (fun w => s.discount n w ^ k * f (s.state n w)) P ∧
    (∫ w, s.discount n w ^ k * f (s.state n w) ∂P) = f x

theorem exit_payoff (hi : InteriorStops P g x S) {k : ℕ} {f : ℝ → ℝ}
    (hf : Solves (shape g/2) (8*k/g^2) f) :
    f x = ∫ w, S.payoff (fun y => y^k) w ∂P := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.1
  let G (n : ℕ) (w : Ω) := S.discount n w ^ k * f (S.state n w)
  have he : Tendsto (fun n => ∫ w, G n w ∂P) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => (hi.stopped k f hf n).2.symm
  apply tendsto_nhds_unique he
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hi.stopped k f hf n).1.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hi.limits] with w hw
    obtain ⟨hd,hy⟩ := hw.1 n
    dsimp only [G]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd.1 k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd.1 hd.2)).trans (hC _ hy)
  · filter_upwards [hi.limits] with w hw
    have hy : (if S.encloses w then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1 := by split <;> simp
    have hm := (hf.1 _ hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hw.2.2, Eventually.of_forall fun n => (hw.1 n).2⟩)
    have hlim := (hw.2.1.pow k).mul hm
    have eq : S.radius w ^ k * f (if S.encloses w then 1 else 0) =
        S.payoff (fun y => y^k) w := by
      unfold Samples.payoff
      split <;> simp [hf.2.1, hf.2.2.1]
    rw [eq] at hlim
    exact hlim

/-- Weak convergence under enclosure, using continuous tests on [0,1]. -/
def EnclosureLimit (P : Measure Ω) (s : ℝ → Samples Ω) (ρ : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) → Tendsto (fun x =>
    (∫ w, (s x).payoff φ w ∂P) / (∫ w, (s x).payoff (fun _ => 1) w ∂P))
    (𝓝[>] (0:ℝ)) (𝓝 (∫ y, φ y ∂ρ))

theorem stopping_to_diffusion {s : ℝ → Samples Ω}
    (hs : ∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1)
    (hi : ∀ᶠ x in 𝓝[>] (0:ℝ), InteriorStops P g x (s x))
    (hl : EnclosureLimit P s ρ) : DiffusionInput g ρ := by
  intro k _ f f₀ hf hf₀
  have h0 : Solves (shape g/2) (8*((0:ℕ):ℝ)/g^2) f₀ := by simpa using hf₀
  have he : moment ρ k = ENNReal.ofReal (∫ y, y^k ∂ρ) := by
    simp only [moment, Real.rpow_natCast]
    exact (ofReal_integral_eq_lintegral_ofReal
      (power_integrable (hs.mono fun y hy => ⟨hy.1.le, hy.2⟩) k)
      (hs.mono fun y hy => pow_nonneg hy.1.le k)).symm
  rw [he]
  apply (ENNReal.tendsto_ofReal (hl (fun y => y^k) (continuousOn_id.pow k))).congr'
  filter_upwards [hi] with x hx
  rw [exit_payoff hx hf, exit_payoff hx h0]
  simp only [pow_zero]

/-- Stage 1 version of the revised Proposition 1.1.5. -/
theorem radius_from_stopping {s : ℝ → Samples Ω}
    (hg : 0 < g) (hg' : g < 2) (hs : ∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1)
    (hi : ∀ᶠ x in 𝓝[>] (0:ℝ), InteriorStops P g x (s x))
    (hl : EnclosureLimit P s ρ) (a : ℝ) :
    (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta g a - 2)) ∂ρ) =
      if g / 2 < a ∧ a < Q g + 2/g then
        ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
          Real.Gamma (8/g^2-1))
      else ∞ :=
  radius_from_diffusion hg hg' hs (stopping_to_diffusion hs hi hl) a

end Thesis.Exit

end
end
