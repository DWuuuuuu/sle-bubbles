module
public import SLE.Curve.Core
public import Mathlib.Tactic.Linarith

/-!
# Finite planar paths up to changes of speed
The quotient distance remembers the endpoints and the order of traversal.
Diameter applies to open paths as well as rooted loops.
-/
@[expose] public section
noncomputable section
open Set Metric

namespace SLE

export Thesis.Rooted (Time Plane Clock identityClock clock_order frechet frechet_le
  frechet_nonneg frechet_uniform frechet_triangle Curve quotientPath curve_distance
  quotient_lipschitz extent extent_eq extent_cont regionAbove regionAbove_open)

open Thesis.Rooted

/-- An increasing homeomorphic change of speed does not change the curve. -/
theorem reparametrize (p : Plane) (σ : Clock) :
    quotientPath (p.comp σ.val.toContinuousMap) = quotientPath p := by
  apply dist_le_zero.mp
  rw [curve_distance]
  exact (frechet_le (p.comp σ.val.toContinuousMap) p σ).trans (dist_self _).le

/-- Radius about the origin is 1-Lipschitz, including on the completion. -/
theorem extent_lipschitz : LipschitzWith 1 extent :=
  Thesis.Rooted.extent_lipschitz.completion_extension

/-- The ordinary Euclidean diameter of the image of a parametrized path. -/
def pathDiameter (p : Plane) : ℝ := Metric.diam (range p)

theorem dist_le_pathDiameter (p : Plane) (s t : Time) :
    dist (p s) (p t) ≤ pathDiameter p :=
  dist_le_diam_of_mem (isCompact_range p.continuous).isBounded
    (mem_range_self s) (mem_range_self t)

private theorem diameter_change (p q : Plane) :
    pathDiameter p ≤ pathDiameter q + 2 * frechet p q := by
  have hd : 0 ≤ pathDiameter q := diam_nonneg
  refine diam_le_of_forall_dist_le (add_nonneg hd (mul_nonneg zero_le_two (frechet_nonneg _ _))) ?_
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  suffices (dist (p s) (p t) - pathDiameter q) / 2 ≤ frechet p q by linarith
  apply le_ciInf
  intro σ
  have near (u : Time) : dist (p u) (q (σ.val u)) ≤ align p q σ :=
    ContinuousMap.dist_apply_le_dist (f := p) (g := q.comp σ.val.toContinuousMap) u
  linarith only [near s, near t, dist_triangle (p s) (q (σ.val s)) (p t),
    dist_triangle (q (σ.val s)) (q (σ.val t)) (p t), dist_comm (p t) (q (σ.val t)),
    dist_le_pathDiameter q (σ.val s) (σ.val t)]

private theorem route_diameter_lipschitz :
    LipschitzWith 2 (fun p : Route => pathDiameter p.path) := by
  apply LipschitzWith.of_le_add_mul
  intro p q
  simpa using (show pathDiameter p.path ≤ pathDiameter q.path + 2 * dist p q from
    diameter_change p.path q.path)

/-- Euclidean diameter extended to the ordered-curve completion. -/
def diameter : Curve → ℝ := UniformSpace.Completion.extension fun p : Route => pathDiameter p.path

theorem diameter_lipschitz : LipschitzWith 2 diameter :=
  route_diameter_lipschitz.completion_extension

theorem diameter_eq (p : Plane) : diameter (quotientPath p) = pathDiameter p :=
  UniformSpace.Completion.extension_coe route_diameter_lipschitz.uniformContinuous _

theorem diameter_le_twice_extent (c : Curve) : diameter c ≤ 2 * extent c := by
  refine UniformSpace.Completion.induction_on c
    (isClosed_le diameter_lipschitz.continuous (continuous_const.mul extent_cont)) ?_
  intro p
  change diameter (quotientPath p.path) ≤ 2 * extent (quotientPath p.path)
  rw [diameter_eq, extent_eq]
  refine diam_le_of_forall_dist_le (mul_nonneg zero_le_two (norm_nonneg _)) ?_
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  rw [two_mul, dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (p.path.norm_coe_le_norm s)
    (p.path.norm_coe_le_norm t))

/-- The lower bound needs a point on the path at the origin. -/
theorem extent_le_diameter {p : Plane} (hp : (0 : ℂ) ∈ range p) :
    extent (quotientPath p) ≤ diameter (quotientPath p) := by
  obtain ⟨t, ht⟩ := hp
  rw [diameter_eq, extent_eq]
  apply p.norm_le_of_nonempty.mpr
  intro s
  simpa only [ht, dist_zero_right] using dist_le_pathDiameter p s t

end SLE
