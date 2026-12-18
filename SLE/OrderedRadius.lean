module
public import SLE.DomainRadius
public import SLE.Curve
public import SLE.Internal.ConformalGeometry

/-!
# The normalized conformal radius on ordered curves

The incidence relation is extended by closure, so the complement has
open graph on the entire completion. On a genuine path the closed
relation recovers precisely its image, including the endpoints.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology MeasureTheory Thesis.Geometry

namespace SLE

/-- Closed incidence on the completion, defined without choosing a clock. -/
def traceGraph : Set (Curve × ℂ) :=
  closure {p | ∃ f : Plane, quotientPath f = p.1 ∧ p.2 ∈ range f}

def curveTrace (x : Curve) := {z | (x,z) ∈ traceGraph}

theorem curveTrace_eq (f : Plane) : curveTrace (quotientPath f) = range f := by
  ext z
  constructor
  · intro hz
    by_contra hn
    obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp
      ((isCompact_range f.continuous).isClosed.isOpen_compl.mem_nhds hn)
    obtain ⟨⟨x,w⟩,⟨k,hk,t,ht⟩,hd⟩ := Metric.mem_closure_iff.mp hz (δ/2) (half_pos hδ)
    change quotientPath k = x at hk
    change k t = w at ht
    rw [Prod.dist_eq,max_lt_iff] at hd
    have hx : dist (quotientPath f) (quotientPath k) < δ/2 := hk.symm ▸ hd.1
    rw [curve_distance] at hx
    obtain ⟨σ,hσ⟩ := exists_lt_of_ciInf_lt hx
    obtain ⟨v,rfl⟩ := σ.val.surjective t
    have hv : dist (f v) (k (σ.val v)) < δ/2 :=
      (ContinuousMap.dist_apply_le_dist v).trans_lt hσ
    rw [ht] at hv
    have hw : dist w z < δ/2 := by rw [dist_comm]; exact hd.2
    have h : dist (f v) z < δ := by linarith [dist_triangle (f v) w z]
    exact hh (mem_ball.mpr h) ⟨v,rfl⟩
  · intro hz
    exact subset_closure ⟨f,rfl,hz⟩

/-- Remove the trace before selecting the component containing the mark. -/
def slitDomain (x : Curve) := upper \ curveTrace x

def markedComponent (q : ℂ) (x : Curve) := connectedComponentIn (slitDomain x) q

theorem slitDomain_graph : IsOpen {p : Curve × ℂ | p.2 ∈ slitDomain p.1} :=
  (upper_open.preimage continuous_snd).inter (isClosed_closure.isOpen_compl)

theorem slitDomain_open (x : Curve) : IsOpen (slitDomain x) :=
  slitDomain_graph.preimage (continuous_const.prodMk continuous_id)

theorem markedComponent_eq (f : Plane) (q : ℂ) :
    markedComponent q (quotientPath f) = connectedComponentIn (upper \ range f) q := by
  rw [markedComponent,slitDomain,curveTrace_eq]

/-- The Schwarz bound obtained by centering the Cayley transform at q. -/
theorem diskSize_bound {D : Set ℂ} (hD : D ⊆ upper) (q : ℂ) :
    ∀ t ∈ diskSizes D q, t ≤ 2 * q.im := by
  rintro _ ⟨u,hu,hu0,hm,rfl⟩
  have hq : 0 < q.im := hu0 ▸ hD (hm center_mem)
  have hv : DifferentiableOn ℂ (cayley q ∘ u) disk :=
    (hu.sub (differentiableOn_const _)).div (hu.sub (differentiableOn_const _))
      (fun _ hz => lower_ne hq (hD (hm hz)))
  have he := Complex.norm_deriv_le_one_of_mapsTo_ball hv
    (by rw [Function.comp_apply,hu0,cayley_center]
        exact fun _ hz => ball_subset_closedBall (cayley_into hq (hD (hm hz)))) one_pos
  rw [deriv_comp 0 (by rw [hu0]; exact (cayley_at hq).differentiableAt)
    (hu.differentiableAt (isOpen_ball.mem_nhds center_mem)),hu0,(cayley_at hq).deriv,
    norm_mul,norm_div,norm_one,width hq,one_div,← div_eq_inv_mul] at he
  exact (div_le_one (by positivity : 0 < 2 * q.im)).mp he

theorem slit_bdd (x : Curve) (q : ℂ) : BddAbove (diskSizes (slitDomain x) q) :=
  ⟨_,diskSize_bound (D := slitDomain x) (fun _ hz => hz.1) q⟩

/-- Radius of the actual marked component, in units of the half-plane radius.
The value is zero if the mark is on the trace or outside the half-plane. -/
def normalizedRadius (q : ℂ) (x : Curve) : ℝ :=
  extremalRadius (markedComponent q x) q / (2 * q.im)

theorem normalizedRadius_eq (q : ℂ) (x : Curve) :
    normalizedRadius q x = extremalRadius (slitDomain x) q / (2 * q.im) := by
  rw [normalizedRadius,markedComponent,radius_component]

theorem normalizedRadius_path (q : ℂ) (f : Plane) :
    normalizedRadius q (quotientPath f) =
      extremalRadius (connectedComponentIn (upper \ range f) q) q / (2 * q.im) := by
  rw [normalizedRadius,markedComponent_eq]

theorem normalizedRadius_zero {q : ℂ} {x : Curve} (h : q ∉ slitDomain x) :
    normalizedRadius q x = 0 := by rw [normalizedRadius_eq,radius_outside h,zero_div]

theorem orderedRadius_lsc :
    LowerSemicontinuous (fun p : Curve × ℂ => extremalRadius (slitDomain p.1) p.2) :=
  extremalRadius_lsc slitDomain_graph slit_bdd

theorem normalizedRadius_joint :
    Measurable (fun p : Curve × ℂ => normalizedRadius p.2 p.1) := by
  simp only [normalizedRadius_eq]
  exact orderedRadius_lsc.measurable.div
    (measurable_const.mul (Complex.continuous_im.measurable.comp measurable_snd))

theorem normalizedRadius_meas (q : ℂ) : Measurable (normalizedRadius q) :=
  normalizedRadius_joint.comp (measurable_id.prodMk measurable_const)

/-- Strict positivity at every genuine interior mark, including for a
representative chosen before conditioning. -/
theorem normalizedRadius_bounds {q : ℂ} {x : Curve} (h : q ∈ slitDomain x) :
    normalizedRadius q x ∈ Ioc (0:ℝ) 1 := by
  have hq : 0 < q.im := h.1
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((slitDomain_open x).mem_nhds h)
  have hd : HasDerivAt (fun z : ℂ => (δ:ℂ)*z + q) (δ:ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (δ:ℂ)).add_const q
  have hm : δ ∈ diskSizes (slitDomain x) q := by
    refine ⟨fun z => (δ:ℂ)*z + q,by fun_prop,by simp,fun z hz => hball ?_,?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hδ]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hz)
    rw [hd.deriv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  rw [normalizedRadius_eq]
  exact ⟨div_pos (hδ.trans_le (le_csSup (slit_bdd x q) hm)) (by positivity),
    (div_le_one (by positivity : 0 < 2 * q.im)).mpr
      (csSup_le ⟨δ,hm⟩ (diskSize_bound (D := slitDomain x) (fun _ hz => hz.1) q))⟩

/-- The normalizing factor is itself the extremal radius of the uncut
upper half-plane at the same point. -/
theorem upper_radius {q : ℂ} (hq : 0 < q.im) :
    extremalRadius upper q = 2 * q.im := by
  have hw : 2 * q.im ∈ diskSizes upper q := by
    refine ⟨fun z => (q.im:ℂ) * original z + (q.re:ℂ),
      (original_hol.const_mul _).add_const _,?_,?_,?_⟩
    · change (q.im:ℂ) * original 0 + (q.re:ℂ) = q
      rw [at_zero,add_comm,Complex.re_add_im]
    · intro z hz
      change 0 < ((q.im:ℂ) * original z + (q.re:ℂ)).im
      simpa using mul_pos hq (original_pos hz)
    · have hd := (original_deriv.const_mul (q.im:ℂ)).add_const (q.re:ℂ)
      rw [hd.deriv,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hq,mul_comm]
      norm_num
  have hb := diskSize_bound (D := upper) (Subset.refl _) q
  exact le_antisymm (csSup_le ⟨_,hw⟩ hb) (le_csSup ⟨_,hb⟩ hw)

theorem normalizedRadius_ratio {q : ℂ} (hq : 0 < q.im) (x : Curve) :
    normalizedRadius q x = extremalRadius (markedComponent q x) q / extremalRadius upper q := by
  rw [upper_radius hq,normalizedRadius]

end SLE
