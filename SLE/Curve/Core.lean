module
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Ordered planar curves
Extracted from Da Wu's ordinary bubble development. No stochastic inputs.
The infimum over endpoint-fixing clocks is only a pseudometric on paths.
Its metric completion keeps traversal order and identifies zero distance.
-/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory
open scoped NNReal
namespace Thesis.Rooted

abbrev Time := ↥unitInterval

abbrev Plane := C(Time,ℂ)

/-- Clocks preserving the order of traversal. -/
abbrev Clock := {σ : Time ≃ₜ Time // σ 0 = 0 ∧ σ 1 = 1}

def identityClock : Clock := ⟨Homeomorph.refl _,rfl,rfl⟩

instance clock_nonempty : Nonempty Clock := ⟨identityClock⟩

theorem clock_order (σ : Time ≃ₜ Time) : (σ 0 = 0 ∧ σ 1 = 1) ↔ StrictMono σ := by
  constructor
  · rintro ⟨h₀,h₁⟩
    have hv : (0:Time) ≤ 1 := zero_le_one
    have hh := ContinuousOn.strictMonoOn_of_injOn_Icc hv (by rwa [h₀,h₁] : σ 0 ≤ σ 1)
      σ.continuous.continuousOn σ.injective.injOn
    exact fun s t hst => hh s.property t.property hst
  intro h
  obtain ⟨x,hx⟩ := σ.surjective 0
  obtain ⟨y,hy⟩ := σ.surjective 1
  exact ⟨le_antisymm ((h.monotone (show (0:Time) ≤ x from x.property.1)).trans_eq hx)
    (σ 0).property.1,le_antisymm (σ 1).property.2
      (hy.symm.trans_le (h.monotone (show y ≤ (1:Time) from y.property.2)))⟩

def align (p q : Plane) (σ : Clock) := dist p (q.comp σ.val.toContinuousMap)
def frechet (p q : Plane) := ⨅ σ, align p q σ

theorem frechet_le (p q : Plane) (σ : Clock) : frechet p q ≤ align p q σ :=
  ciInf_le (show BddBelow (range (align p q)) from
    ⟨0,by rintro _ ⟨θ,rfl⟩; exact dist_nonneg⟩) σ

theorem frechet_nonneg (p q : Plane) : 0 ≤ frechet p q :=
  le_ciInf fun _ => dist_nonneg

theorem frechet_uniform (p q : Plane) : frechet p q ≤ dist p q := frechet_le p q identityClock

theorem frechet_symm_le (p q : Plane) : frechet p q ≤ frechet q p := by
  apply le_ciInf
  intro σ
  let θ : Clock := ⟨σ.val.symm,σ.val.symm_apply_eq.mpr σ.property.1.symm,
    σ.val.symm_apply_eq.mpr σ.property.2.symm⟩
  apply (frechet_le p q θ).trans
  apply (ContinuousMap.dist_le (show 0 ≤ align q p σ from dist_nonneg)).mpr
  intro t
  have hv := ContinuousMap.dist_apply_le_dist (f := q) (g := p.comp σ.val.toContinuousMap)
    (σ.val.symm t)
  change dist (q (σ.val.symm t)) (p (σ.val (σ.val.symm t))) ≤ align q p σ at hv
  rw [Homeomorph.apply_symm_apply,dist_comm] at hv
  exact hv

theorem frechet_triangle (p q r : Plane) : frechet p r ≤ frechet p q + frechet q r := by
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro σ
  rw [sub_le_iff_le_add,add_comm]
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro θ
  let τ : Clock := ⟨σ.val.trans θ.val,by simp [σ.property.1,θ.property.1],
    by simp [σ.property.2,θ.property.2]⟩
  rw [sub_le_iff_le_add,add_comm]
  apply (frechet_le p r τ).trans
  apply (ContinuousMap.dist_le (add_nonneg dist_nonneg dist_nonneg)).mpr
  intro t
  exact (dist_triangle (p t) (q (σ.val t)) (r (θ.val (σ.val t)))).trans
    (add_le_add (ContinuousMap.dist_apply_le_dist (f := p) (g := q.comp σ.val.toContinuousMap) t)
      (ContinuousMap.dist_apply_le_dist (f := q) (g := r.comp θ.val.toContinuousMap) (σ.val t)))

/-- A copy of the plane paths with the uniform distance minimized over clocks. -/
structure Route where
  path : Plane

instance route_metric : PseudoMetricSpace Route where
  dist p q := frechet p.path q.path
  dist_self p := le_antisymm ((frechet_uniform _ _).trans_eq (dist_self _)) (frechet_nonneg _ _)
  dist_comm _ _ := le_antisymm (frechet_symm_le _ _) (frechet_symm_le _ _)
  dist_triangle _ _ _ := frechet_triangle _ _ _

/-- Completion identifies representatives at distance zero. -/
abbrev Curve := UniformSpace.Completion Route

instance curve_measurable : MeasurableSpace Curve := borel Curve
instance curve_borel : BorelSpace Curve := ⟨rfl⟩

def quotientPath (p : Plane) : Curve := (Route.mk p : Route)

theorem curve_distance (p q : Plane) : dist (quotientPath p) (quotientPath q) =
    ⨅ σ : Clock, dist p (q.comp σ.val.toContinuousMap) :=
  UniformSpace.Completion.dist_eq _ _

theorem quotient_lipschitz : LipschitzWith 1 quotientPath := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [curve_distance,NNReal.coe_one,one_mul]
  exact frechet_uniform p q

theorem frechet_norm (p q : Plane) : ‖p‖ - ‖q‖ ≤ frechet p q := by
  apply le_ciInf
  intro σ
  rw [sub_le_iff_le_add]
  apply p.norm_le_of_nonempty.mpr
  intro t
  have hv := norm_le_norm_sub_add (p t) (q (σ.val t))
  rw [← dist_eq_norm] at hv
  exact hv.trans (add_le_add
    (ContinuousMap.dist_apply_le_dist (f := p) (g := q.comp σ.val.toContinuousMap) t)
    (q.norm_coe_le_norm (σ.val t)))

theorem extent_lipschitz : LipschitzWith 1 (fun p : Route => ‖p.path‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  exact ⟨neg_le.mpr (by rw [neg_sub,dist_comm]; exact frechet_norm _ _),frechet_norm _ _⟩

def extent : Curve → ℝ := UniformSpace.Completion.extension fun p : Route => ‖p.path‖

theorem extent_cont : Continuous extent := UniformSpace.Completion.continuous_extension

theorem extent_eq (p : Plane) : extent (quotientPath p) = ‖p‖ :=
  UniformSpace.Completion.extension_coe extent_lipschitz.uniformContinuous _

def regionAbove (s : ℝ) := {x : Curve | s < extent x}

theorem regionAbove_open (s : ℝ) : IsOpen (regionAbove s) := isOpen_lt continuous_const extent_cont

end Thesis.Rooted
