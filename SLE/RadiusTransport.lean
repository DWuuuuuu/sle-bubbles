module
public import SLE.OrderedRadius
public import SLE.Mark

/-!
# Transport of the geometric radius

All identities here are deterministic. The pole exclusion is a pointwise
condition on the path, discharged separately at the probabilistic step.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Thesis.Geometry Thesis.Enclosure

namespace SLE

variable {x y : Curve} {z q : ℂ} {a b : ℝ} {f : Plane}

/-- A holomorphic map which scales height by its derivative norm gives
the comparison in the same units on both slit domains. -/
theorem normalizedRadius_le {T : ℂ → ℂ} {d : ℂ}
    (ht : DifferentiableOn ℂ T (slitDomain x)) (hm : MapsTo T (slitDomain x) (slitDomain y))
    (hd : HasDerivAt T d z) (hz : 0 < z.im) (hw : 0 < (T z).im)
    (hh : ‖d‖ * z.im = (T z).im) :
    normalizedRadius z x ≤ normalizedRadius (T z) y := by
  have hp : 0 < ‖d‖ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hz.le
    linarith
  have h := radius_map_le ht hm rfl hd hp (slit_bdd y (T z))
  rw [normalizedRadius_eq,normalizedRadius_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← hh]
  linarith only [mul_le_mul_of_nonneg_right h hz.le]

theorem twist_deriv (a b : ℝ) (hz : 0 < z.im) :
    HasDerivAt (twist a b) ((a:ℂ) / den b z ^ 2) z := by
  have hd : HasDerivAt (den b) (b:ℂ) z := by
    have h := ((hasDerivAt_id' z).const_mul (b:ℂ)).const_add (1:ℂ)
    rw [mul_one] at h
    exact h
  have hn : HasDerivAt (fun v : ℂ => (a:ℂ)*v) (a:ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (a:ℂ)
  convert! hn.div hd (den_ne b hz) using 1
  unfold den
  ring

/-- For real a > 0 and b, the derivative scales the imaginary part. -/
theorem twist_height (ha : 0 < a) (b : ℝ) (z : ℂ) :
    ‖(a:ℂ) / den b z ^ 2‖ * z.im = (twist a b z).im := by
  rw [norm_div,norm_pow,Complex.sq_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    twist,Complex.div_im]
  simp only [den,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.one_re,Complex.one_im]
  ring

theorem twist_upper (ha : 0 < a) (b : ℝ) (hz : 0 < z.im) :
    0 < (twist a b z).im := by
  rw [← twist_height ha]
  exact mul_pos (norm_pos_iff.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
    (pow_ne_zero _ (den_ne b hz)))) hz

theorem twist_inverse (ha : 0 < a) (hz : den b z ≠ 0) :
    twist (1/a) (-b/a) (twist a b z) = z := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [twist,reverse_den ha hz,twist,Complex.ofReal_div,Complex.ofReal_one]
  field_simp

theorem inverse_clear (ha : 0 < a) (hf : Clear b f) :
    Clear (-b/a) (transform a b f) := by
  intro t
  rw [transform_eval a hf,reverse_den ha (hf t)]
  exact inv_ne_zero (hf t)

theorem transform_inverse (ha : 0 < a) (hf : Clear b f) :
    transform (1/a) (-b/a) (transform a b f) = f := by
  apply ContinuousMap.ext
  intro t
  rw [transform_eval _ (inverse_clear ha hf),transform_eval _ hf,twist_inverse ha (hf t)]

theorem twist_slit (ha : 0 < a) (hf : Clear b f) :
    MapsTo (twist a b) (slitDomain (quotientPath f)) (slitDomain (observed a b f)) := by
  rw [observed,slitDomain,slitDomain,curveTrace_eq,curveTrace_eq]
  intro v hv
  refine ⟨twist_upper ha b hv.1,?_⟩
  rintro ⟨t,ht⟩
  rw [transform_eval _ hf] at ht
  have he := congrArg (twist (1/a) (-b/a)) ht
  rw [twist_inverse ha (hf t),twist_inverse ha (den_ne b hv.1)] at he
  exact hv.2 ⟨t,he⟩

theorem twist_component (ha : 0 < a) (hf : Clear b f) (z : ℂ) :
    MapsTo (twist a b) (markedComponent z (quotientPath f))
      (markedComponent (twist a b z) (observed a b f)) := by
  by_cases hz : z ∈ slitDomain (quotientPath f)
  · have hsub : markedComponent z (quotientPath f) ⊆ slitDomain (quotientPath f) :=
      connectedComponentIn_subset _ _
    have hc : ContinuousOn (twist a b) (markedComponent z (quotientPath f)) :=
      fun _ hv => (twist_cont a (den_ne b (hsub hv).1)).continuousWithinAt
    have hi := isPreconnected_connectedComponentIn.image (twist a b) hc
    exact fun v hv => hi.subset_connectedComponentIn ⟨z,mem_connectedComponentIn hz,rfl⟩
      ((twist_slit ha hf).mono_left hsub).image_subset ⟨v,hv,rfl⟩
  rw [markedComponent,connectedComponentIn_eq_empty hz]
  exact mapsTo_empty _ _

/-- Both directions of component transport, including the empty component
when the marked point lies on the trace. -/
theorem twist_component_image (ha : 0 < a) (hf : Clear b f) (hz : 0 < z.im) :
    twist a b '' markedComponent z (quotientPath f) =
      markedComponent (twist a b z) (observed a b f) := by
  refine Subset.antisymm (twist_component ha hf z).image_subset ?_
  intro v hv
  have he := twist_component (one_div_pos.mpr ha) (inverse_clear ha hf) (twist a b z) hv
  rw [twist_inverse ha (den_ne b hz),observed,transform_inverse ha hf] at he
  have hu : v ∈ slitDomain (observed a b f) := connectedComponentIn_subset _ _ hv
  refine ⟨_,he,?_⟩
  have hi := twist_inverse (one_div_pos.mpr ha) (den_ne (-b/a) hu.1)
  rw [show 1/(1/a) = a by simp, show -(-b/a)/(1/a) = b by field_simp] at hi
  exact hi

theorem twist_radius_le (ha : 0 < a) (hf : Clear b f) (hz : 0 < z.im) :
    normalizedRadius z (quotientPath f) ≤ normalizedRadius (twist a b z) (observed a b f) :=
  normalizedRadius_le (fun _ hv => (twist_deriv a b hv.1).differentiableAt.differentiableWithinAt)
    (twist_slit ha hf) (twist_deriv a b hz) hz (twist_upper ha b hz) (twist_height ha b z)

theorem twist_radius (ha : 0 < a) (hf : Clear b f) (hz : 0 < z.im) :
    normalizedRadius z (quotientPath f) = normalizedRadius (twist a b z) (observed a b f) := by
  apply le_antisymm (twist_radius_le ha hf hz)
  have h := twist_radius_le (one_div_pos.mpr ha) (inverse_clear ha hf) (twist_upper ha b hz)
  rw [twist_inverse ha (den_ne b hz),observed,transform_inverse ha hf] at h
  exact h

theorem plus_radius_le (r : ℝ) (f : Plane) (hz : 0 < z.im) :
    normalizedRadius z (quotientPath f) ≤ normalizedRadius (z+r) (quotientPath (plus r f)) := by
  have hm : MapsTo (fun v : ℂ => v+r) (slitDomain (quotientPath f))
      (slitDomain (quotientPath (plus r f))) := by
    rw [slitDomain,slitDomain,curveTrace_eq,curveTrace_eq]
    intro v hv
    refine ⟨show 0 < (v+r).im by simpa using (show 0 < v.im from hv.1),?_⟩
    rintro ⟨t,ht⟩
    rw [plus_eval] at ht
    exact hv.2 ⟨t,add_right_cancel ht⟩
  exact normalizedRadius_le (differentiableOn_id.add_const _) hm
    ((hasDerivAt_id' z).add_const (r:ℂ)) hz (by simpa using hz) (by simp)

theorem plus_radius (r : ℝ) (f : Plane) (hz : 0 < z.im) :
    normalizedRadius z (quotientPath f) = normalizedRadius (z+r) (quotientPath (plus r f)) := by
  apply le_antisymm (plus_radius_le r f hz)
  have h := plus_radius_le (-r) (plus r f) (show 0 < (z+r).im by simpa using hz)
  have he : plus (-r) (plus r f) = f := by
    apply ContinuousMap.ext
    intro t
    simp [plus_eval]
  simpa only [he,Complex.ofReal_neg,add_neg_cancel_right] using h

end SLE
