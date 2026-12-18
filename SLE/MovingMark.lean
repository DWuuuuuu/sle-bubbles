module
public import SLE.RadiusTransport

/-!
# The normalized conformal radius has one law at every fixed interior mark

First compare the actual geometric radii on a common representative
probability space. Then push to the two ordered loop laws. The exceptional
set of paths hitting the real pole is allowed to depend on the chosen mark.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real MeasureTheory ProbabilityTheory Thesis.Rooted Thesis.Enclosure
open Thesis.Geometry (upper)
open scoped ENNReal

namespace SLE

/-- The chart on absolute coordinates sends the root r to zero and q to i. -/
def pinPoint (r : ℝ) (q v : ℂ) : ℂ :=
  let z := q - (r:ℂ)
  twist (weight 0 z) (-z.re / ‖z‖^2) (v - (r:ℂ))

theorem pinPoint_root (r : ℝ) (q : ℂ) : pinPoint r q r = 0 := by
  simp [pinPoint,twist_zero]

theorem pinPoint_center (r : ℝ) {q : ℂ} (hq : 0 < q.im) : pinPoint r q q = Complex.I :=
  to_i (show 0 < (q - (r:ℂ)).im by simpa using hq)

/-- This is the derivative of the map *to* i. -/
theorem pinPoint_deriv_norm (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    ‖deriv (pinPoint r q) q‖ = 1 / q.im := by
  let z := q - (r:ℂ)
  have hz : 0 < z.im := by simpa [z] using hq
  let a := weight 0 z
  let b := -z.re / ‖z‖^2
  have hd := (twist_deriv a b hz).comp q ((hasDerivAt_id' q).sub_const (r:ℂ))
  have hh := twist_height (weight_pos 0 hz) b z
  rw [show twist (weight 0 z) b z = Complex.I from to_i hz,Complex.I_im] at hh
  change ‖deriv (twist a b ∘ fun v : ℂ => v - (r:ℂ)) q‖ = _
  rw [hd.deriv,mul_one,eq_div_iff hq.ne']
  simpa only [z,Complex.sub_im,Complex.ofReal_im,sub_zero] using hh

/-- At the old mark this ordered observable is exactly the thesis radius
divided by two, for every representative. -/
theorem normalizedRadius_forget (x : Root) :
    normalizedRadius Complex.I (forgetSpeed x) = planarRadius x / 2 := by
  rw [forgetSpeed,normalizedRadius_path,Complex.I_im,mul_one,radius_eq]
  rfl

theorem normalizedRadius_pin (r : ℝ) {q : ℂ} (hq : 0 < q.im) (x : Root)
    (hc : Clear (-(q - (r:ℂ)).re / ‖q - (r:ℂ)‖^2) x.val.val) :
    normalizedRadius q (translated r x) = normalizedRadius Complex.I (pinnedAt r q x) := by
  let z := q - (r:ℂ)
  have hz : 0 < z.im := by simpa [z] using hq
  have ht := twist_radius (weight_pos 0 hz) hc hz
  rw [to_i hz] at ht
  have hs := plus_radius r x.val.val hz
  rw [show z + (r:ℂ) = q from sub_add_cancel _ _] at hs
  rw [translated,Function.comp_apply,forgetSpeed,shift_eq]
  exact hs.symm.trans ht

/-- On a genuine enclosing loop, removing the lower half-plane does not
change the bounded component of the mark. -/
theorem enclosed_component (r : ℝ) {q : ℂ} {x : Root} (hx : SimpleRoot x)
    (he : translated r x ∈ E q) :
    markedComponent q (translated r x) =
      connectedComponentIn (range (plus r x.val.val))ᶜ q ∧
    Bornology.IsBounded (markedComponent q (translated r x)) := by
  let f := plus r x.val.val
  have hi : Thesis.Transience.Inside f q := (shifted_inside r hx q).mp he
  have hc : f 0 = f 1 := plus_closed r (closed_root x)
  have hu : connectedComponentIn (range f)ᶜ q ⊆ upper := by
    intro v hv
    apply domain_upper hc (shifted_upper r x)
    rw [domain_eq hc (shifted_simple r hx)]
    exact ⟨connectedComponentIn_subset _ _ hv,(connectedComponentIn_eq hv) ▸ hi.2⟩
  have hq : q ∈ (range f)ᶜ := hi.1
  have heq : connectedComponentIn (upper \ range f) q = connectedComponentIn (range f)ᶜ q :=
    Subset.antisymm (connectedComponentIn_mono _ (fun _ h => h.2))
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hq) (fun _ h => ⟨hu h,connectedComponentIn_subset _ _ h⟩))
  rw [translated,Function.comp_apply,forgetSpeed,shift_eq,markedComponent_eq,heq]
  exact ⟨rfl,hi.2⟩

theorem normalizedRadius_enclosed (r : ℝ) {q : ℂ} (hq : 0 < q.im) {x : Root}
    (hx : SimpleRoot x) (he : translated r x ∈ E q) :
    normalizedRadius q (translated r x) =
      extremalRadius (connectedComponentIn (range (plus r x.val.val))ᶜ q) q /
        extremalRadius upper q := by
  rw [normalizedRadius_ratio hq,(enclosed_component r hx he).1]

namespace Ordinary

variable {κ : ℝ} (B : Ordinary κ)

/-- Agreement with the conditioned law used for the thesis moment formula. -/
theorem conditioned_forget :
    (cond B.lift encloses).map forgetSpeed = cond (B.law 0) (E Complex.I) := by
  have e : encloses =ᵐ[B.lift] forgetSpeed ⁻¹' E Complex.I := by
    filter_upwards [B.bubble.simple] with x hx
    exact ((E_iff (closed_root x) Complex.I).trans (turn_iff (closed_root x) hx _)).symm
  rw [condition_congr _ e,map_condition _ forget_cont.measurable (E_open _).measurableSet,
    B.law_zero]
  rfl

/-- Almost sure interpretation of the observable as the ratio of the
radius of the bounded interior to the radius of the half-plane. -/
theorem geometric_lift_ae (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    ∀ᵐ x ∂B.marked r q,
      Bornology.IsBounded (connectedComponentIn (range (plus r x.val.val))ᶜ q) ∧
      normalizedRadius q (translated r x) =
        extremalRadius (connectedComponentIn (range (plus r x.val.val))ᶜ q) q /
          extremalRadius upper q := by
  have habs : B.marked r q ≪ B.lift := cond_absolutelyContinuous
  have he : ∀ᵐ x ∂B.marked r q, translated r x ∈ E q :=
    ae_cond_mem ((translated_meas r) (E_open q).measurableSet)
  filter_upwards [B.bubble.simple.filter_mono habs.ae_le,he] with x hx h
  obtain ⟨heq,hb⟩ := enclosed_component r hx h
  rw [heq] at hb
  exact ⟨hb,normalizedRadius_enclosed r hq hx h⟩

theorem normalizedRadius_pin_ae (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    normalizedRadius q ∘ translated r =ᵐ[B.marked r q]
      normalizedRadius Complex.I ∘ pinnedAt r q := by
  have hc := clear_ae B.driver_pos B.driver_lt B.source B.bubble
    (-(q - (r:ℂ)).re / ‖q - (r:ℂ)‖^2)
  have habs : B.marked r q ≪ B.lift := cond_absolutelyContinuous
  exact (hc.filter_mono habs.ae_le).mono fun x hx => normalizedRadius_pin r hq x hx

theorem radius_distribution_probability (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    IsProbabilityMeasure ((cond (B.law r) (E q)).map (normalizedRadius q)) :=
  (Measure.isProbabilityMeasure_map_iff (normalizedRadius_meas q).aemeasurable).mpr
    (B.enclosure_probability r hq)

/-- Equality of probability distributions on the real line, for every fixed
real root and every fixed point in the upper half-plane. -/
theorem normalizedRadius_law (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    (cond (B.law r) (E q)).map (normalizedRadius q) =
      (cond (B.law 0) (E Complex.I)).map (normalizedRadius Complex.I) := by
  rw [← B.marked_translate r q,← B.marked_pin r hq,
    Measure.map_map (normalizedRadius_meas q) (translated_meas r),
    Measure.map_map (normalizedRadius_meas Complex.I) (pinnedAt_meas r q)]
  exact Measure.map_congr (B.normalizedRadius_pin_ae r hq)

/-- Any two choices of realization, root and mark at the same κ agree. -/
theorem radius_at_two_marks (D : Ordinary κ) (r s : ℝ) {q w : ℂ}
    (hq : 0 < q.im) (hw : 0 < w.im) :
    (cond (B.law r) (E q)).map (normalizedRadius q) =
      (cond (D.law s) (E w)).map (normalizedRadius w) := by
  rw [B.normalizedRadius_law r hq,D.normalizedRadius_law s hw,B.law_unique D 0]

/-- The same equality with the right-hand side expressed directly on the
representatives in the original radius theorem. -/
theorem normalizedRadius_law_lift (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    (cond (B.law r) (E q)).map (normalizedRadius q) =
      (cond B.lift encloses).map (fun x => planarRadius x / 2) := by
  rw [B.normalizedRadius_law r hq,← B.conditioned_forget,
    Measure.map_map (normalizedRadius_meas Complex.I) forget_cont.measurable]
  exact congrArg (fun F => (cond B.lift encloses).map F) (funext normalizedRadius_forget)

theorem normalizedRadius_ae (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    ∀ᵐ x ∂cond (B.law r) (E q), normalizedRadius q x ∈ Ioc (0:ℝ) 1 := by
  rw [← B.marked_translate r q]
  apply (ae_map_iff (translated_meas r).aemeasurable
    ((normalizedRadius_meas q) measurableSet_Ioc)).mpr
  apply ae_cond_of_forall_mem ((translated_meas r) (E_open q).measurableSet)
  intro x hx
  apply normalizedRadius_bounds
  change translated r x ∈ E q at hx
  rw [translated,Function.comp_apply,forgetSpeed,shift_eq,E_iff (plus_closed r (closed_root x))] at hx
  rw [translated,Function.comp_apply,forgetSpeed,shift_eq,slitDomain,curveTrace_eq]
  exact ⟨hq,hx.1⟩

/-- The moment and its divergence interval at an arbitrary fixed mark. -/
theorem marked_moment (r : ℝ) {q : ℂ} (hq : 0 < q.im) (α : ℝ) :
    (∫⁻ x, ENNReal.ofReal (normalizedRadius q x ^ (2 * delta (√κ) α - 2))
      ∂(cond (B.law r) (E q))) =
    if √κ/2 < α ∧ α < Q (√κ) + 2/√κ then
      ENNReal.ofReal (Real.Gamma (2*α/√κ-1) * Real.Gamma (8/κ+1-2*α/√κ) /
        Real.Gamma (8/κ-1))
    else ∞ := by
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (2 * delta (√κ) α - 2))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [← lintegral_map hf (normalizedRadius_meas q),B.normalizedRadius_law_lift r hq,
    lintegral_map hf (radius_measurable.div_const 2)]
  exact B.moment α

end Ordinary

/-- Construct the ordinary law and obtain the distributional identity for
all roots and marks. The two bounds on κ are the only assumptions. -/
theorem moving_mark {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ B : Ordinary κ, ∀ (r : ℝ) (q : ℂ), 0 < q.im →
      IsProbabilityMeasure (cond (B.law r) (E q)) ∧
      IsProbabilityMeasure (cond (B.law 0) (E Complex.I)) ∧
      (cond (B.law r) (E q)).map (normalizedRadius q) =
        (cond (B.law 0) (E Complex.I)).map (normalizedRadius Complex.I) := by
  let B := ordinary hk hk'
  exact ⟨B,fun r _ hq => ⟨B.enclosure_probability r hq,
    B.enclosure_probability 0 (by simp),B.normalizedRadius_law r hq⟩⟩

end SLE
