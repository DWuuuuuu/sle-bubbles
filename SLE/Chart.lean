module
public import SLE.Radius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Conformal radius from a holomorphic bijection
We construct the inverse on the image. Local openness gives continuity.
The zeros of the derivative are isolated, so the removable singularity
argument completes the proof even at a potential critical value.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric

namespace SLE

variable {U D : Set ℂ} {f g : ℂ → ℂ}

private theorem not_locally_constant (ho : IsOpen U) (hi : InjOn f U)
    {z : ℂ} (hz : z ∈ U) : ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
  intro hc
  have he : ∀ᶠ w in 𝓝 z, w = z := by
    filter_upwards [hc,ho.mem_nhds hz] with w hw hu
    exact hi hu hz hw
  obtain ⟨w,hw,hn⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).and
    eventually_mem_nhdsWithin).exists
  exact hn hw

/-- Every set-theoretic inverse of a holomorphic bijection on an open
subset of the complex plane is holomorphic on the image. -/
theorem holomorphic_inverse (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hb : BijOn f U D) (hi : InvOn g f U D) : DifferentiableOn ℂ g D := by
  have hmap {z : ℂ} (hz : z ∈ U) : 𝓝 (f z) ≤ map f (𝓝 z) :=
    ((hf.analyticAt (ho.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds).resolve_left
      (not_locally_constant ho hb.injOn hz)
  have hd : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hy
    exact hmap hz (mem_map.mpr (mem_of_superset (ho.mem_nhds hz) hb.mapsTo))
  have hg : MapsTo g D U := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hy
    rwa [hi.1 hz]
  have hc : ∀ y ∈ D, ContinuousAt g y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hy
    rw [continuousAt_def,hi.1 hz]
    intro V hV
    apply hmap hz
    rw [mem_map]
    filter_upwards [hV,ho.mem_nhds hz] with w hw hu
    show g (f w) ∈ V
    rwa [hi.1 hu]
  intro y hy
  have hx := hg hy
  have hder : ∀ᶠ w in 𝓝[≠] g y, deriv f w ≠ 0 := by
    refine (hf.analyticAt (ho.mem_nhds hx)).deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hzero
    obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hzero)
    apply not_locally_constant ho hb.injOn hx
    filter_upwards [ball_mem_nhds (g y) hr] with w hw
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (hf.mono fun _ h => (hb' h).1) (fun _ h => (hb' h).2) hw (mem_ball_self hr)
  have ht : Tendsto g (𝓝[≠] y) (𝓝[≠] g y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hc y hy).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hd.mem_nhds hy)]
      with w hw hwD
    intro he
    exact hw (show w = y by rw [← hi.2 hwD,← hi.2 hy,show g w = g y from he])
  suffices hdg : ∀ᶠ w in 𝓝[≠] y, DifferentiableAt ℂ g w from
    (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdg
      (hc y hy)).differentiableAt.differentiableWithinAt
  filter_upwards [ht.eventually hder,mem_nhdsWithin_of_mem_nhds (hd.mem_nhds hy)] with w hn hw
  have he : ∀ᶠ v in 𝓝 w, f (g v) = v := by
    filter_upwards [hd.mem_nhds hw] with v hv
    exact hi.2 hv
  exact (HasDerivAt.of_local_left_inverse (hc w hw)
    (hf.differentiableAt (ho.mem_nhds (hg hw))).hasDerivAt hn he).differentiableAt

/-- No holomorphic inverse or openness of the target is assumed. -/
theorem radius_of_bijOn {z : ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : BijOn f (ball 0 1) D) (hz : f 0 = z) :
    extremalRadius D z = ‖deriv f 0‖ := by
  have hi := hb.invOn_invFunOn
  refine radius_of_chart hf hz hb.mapsTo (holomorphic_inverse isOpen_ball hf hb hi)
    ?_ hi.1 hi.2
  intro y hy
  obtain ⟨w,hw,rfl⟩ := hb.surjOn hy
  rwa [hi.1 hw]

/-- The disk-bijection predicate coincides with equality to the supremum
on domains admitting at least one pointed chart. Existence is explicit. -/
theorem radius_chart_iff {z : ℂ} {r : ℝ}
    (hc : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧ BijOn u (ball 0 1) D ∧ u 0 = z) :
    (∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧ BijOn u (ball 0 1) D ∧
      u 0 = z ∧ ‖deriv u 0‖ = r) ↔ extremalRadius D z = r := by
  constructor
  · rintro ⟨u,hf,hb,hz,rfl⟩
    exact radius_of_bijOn hf hb hz
  intro hr
  obtain ⟨u,hf,hb,hz⟩ := hc
  exact ⟨u,hf,hb,hz,(radius_of_bijOn hf hb hz).symm.trans hr⟩

end SLE
