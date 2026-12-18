module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Alternating bounds from a finite exponential sum
The error at negative time satisfies a first-order equation when one rate is added.
The rates are a finite set, so no repeated poles occur.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
namespace Brackets

def weight (s : Finset ℝ) (r : ℝ) : ℝ := ∏ k ∈ s.erase r, k / (k - r)
def residual (s : Finset ℝ) (x : ℝ) : ℝ := 1 - ∑ r ∈ s, weight s r * exp (r*x)

variable {s : Finset ℝ} {a x : ℝ}

theorem residual_zero (hs : s.Nonempty) : residual s 0 = 0 := by
  have hw (r : ℝ) : weight s r = (Lagrange.basis s id r).eval 0 := by
    rw [weight,Lagrange.basis,Polynomial.eval_prod]
    refine prod_congr rfl fun k _ => ?_
    simp only [Lagrange.basisDivisor,id_eq,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_sub,Polynomial.eval_X,zero_sub]
    rw [div_eq_mul_inv,← neg_sub r k,inv_neg,mul_neg,mul_neg,mul_comm]
  have h := Lagrange.sum_basis (v := id) (Set.injOn_id _) hs
  simp only [residual, mul_zero, exp_zero, mul_one,hw]
  rw [← Polynomial.eval_finsetSum,h,Polynomial.eval_one,sub_self]

private theorem deriv_residual (s : Finset ℝ) (x : ℝ) :
    HasDerivAt (residual s) (-(∑ r ∈ s, weight s r * (exp (r*x) * r))) x := by
  have h (r : ℝ) : HasDerivAt (fun y => weight s r * exp (r*y))
      (weight s r * (exp (r*x) * r)) x := by
    simpa using (((hasDerivAt_id' x).const_mul r).exp.const_mul (weight s r))
  exact (HasDerivAt.fun_sum (u := s) (fun r _ => h r)).const_sub 1

private theorem residual_step (ha : a ∉ s) (x : ℝ) :
    HasDerivAt (fun y => exp (-a*y) * residual (insert a s) y)
      ((-a)*exp (-a*x)*residual s x) x := by
  have e : HasDerivAt (fun y => exp (-a*y)) (exp (-a*x)*(-a)) x := by
    simpa using ((hasDerivAt_id' x).const_mul (-a)).exp
  have h : ∑ r ∈ insert a s, weight (insert a s) r * exp (r*x) * (a-r) =
      a * ∑ r ∈ s, weight s r * exp (r*x) := by
    rw [sum_insert ha,sub_self,mul_zero,zero_add,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hn : a ≠ r := fun hh => ha (hh.symm ▸ hr)
    rw [weight,erase_insert_of_ne hn,prod_insert (by simp [ha]),weight]
    field_simp
  simp only [mul_sub, sum_sub_distrib] at h
  rw [← sum_mul] at h
  convert e.mul (deriv_residual (insert a s) x) using 1
  unfold residual
  simp_rw [← mul_assoc (weight _ _) (exp _) _]
  linear_combination -exp (-a*x) * h

/-- The signed interpolation error at zero for the function r ↦ exp (r*x).
This form uses no assumption that the magnitudes of the terms decrease. -/
theorem residual_sign (hp : ∀ r ∈ s, 0 < r) (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^s.card * residual s x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [residual]
  | @insert a s ha ih =>
    have hpos := hp a (mem_insert_self a s)
    have hs (r) (hr : r ∈ s) := hp r (mem_insert_of_mem hr)
    let f (y : ℝ) := (-1:ℝ)^(s.card+1) * (exp (-a*y) * residual (insert a s) y)
    let g (y : ℝ) := (-1:ℝ)^(s.card+1) * ((-a)*exp (-a*y)*residual s y)
    have hder (y) : HasDerivAt f (g y) y :=
      (residual_step ha y).const_mul _
    have hmon : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici (0:ℝ))
      · exact (show Continuous f from continuous_iff_continuousAt.mpr
          fun y => (hder y).continuousAt).continuousOn
      · exact fun y _ => (hder y).hasDerivWithinAt
      · intro y hy
        have hi := ih hs (show 0 ≤ y from interior_subset hy)
        change 0 ≤ g y
        unfold g
        rw [pow_succ]
        convert mul_nonneg (mul_pos hpos (exp_pos (-a*y))).le hi using 1
        ring
    have hfx := hmon (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp only [f] at hfx
    rw [residual_zero (insert_nonempty a s),mul_zero,mul_zero] at hfx
    rw [card_insert_of_notMem ha]
    apply nonneg_of_mul_nonneg_left _ (exp_pos (-a*x))
    convert hfx using 1
    ring


open MeasureTheory

/-- The finite partial fraction formula, set to one at negative arguments. -/
def clipped (s : Finset ℝ) (u : ℝ) : ℝ :=
  if u < 0 then 1 else ∑ r ∈ s, weight s r * exp (r*(-u))

/-- The integral error has a prescribed sign for any finite mixing measure
whose exponential moments at the stated rates exist. The application uses
the distribution of the independent remainder as the mixing measure. -/
theorem mixture_sign (hp : ∀ r ∈ s, 0 < r) (t : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : ∀ r ∈ s, Integrable (fun y => exp (r*y)) μ) :
    0 ≤ (-1:ℝ)^s.card * ((∫ y, clipped s (t-y) ∂μ) -
      ∑ r ∈ s, (weight s r * exp (r*(-t))) * ∫ y, exp (r*y) ∂μ) := by
  let f (r y : ℝ) := (weight s r * exp (r*(-t))) * exp (r*y)
  have hi (r) (hr : r ∈ s) : Integrable (f r) μ := (hm r hr).const_mul _
  have hs := integrable_finsetSum s hi
  have he (y : ℝ) : (∑ r ∈ s, f r y) = ∑ r ∈ s, weight s r * exp (r*(-(t-y))) := by
    refine sum_congr rfl fun r _ => ?_
    dsimp only [f]
    rw [mul_assoc,← exp_add]
    ring_nf
  have hc : Integrable (fun y => clipped s (t-y)) μ := by
    have hz : MeasurableSet {y : ℝ | t-y < 0} :=
      measurableSet_lt (measurable_const.sub measurable_id) measurable_const
    refine ((integrable_const (μ := μ) (1:ℝ)).indicator hz |>.add
      (hs.indicator hz.compl)).congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : t-y < 0 <;> simp only [Set.indicator,Set.mem_compl_iff,
      Set.mem_ofPred_eq,hy,clipped,he,ite_true,ite_false,not_true_eq_false,not_false_eq_true,
      zero_add,add_zero,Pi.add_apply]
  have hsum : (∫ y, ∑ r ∈ s, f r y ∂μ) =
      ∑ r ∈ s, (weight s r * exp (r*(-t))) * ∫ y, exp (r*y) ∂μ := by
    rw [integral_finsetSum s hi]
    exact sum_congr rfl fun r _ => integral_const_mul _ _
  rw [← hsum,← integral_sub hc hs,← integral_const_mul]
  refine integral_nonneg fun y => ?_
  rw [he,clipped]
  split
  · rename_i h
    exact residual_sign hp (neg_nonneg.mpr h.le)
  · simp

end Brackets
