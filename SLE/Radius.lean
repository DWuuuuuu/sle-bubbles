module
public import Mathlib.Analysis.Complex.Schwarz

/- AI-assisted proof, adapted from Thesis.Geometry.chart_radius in
   LeanCheck/Stage4/Conformal.lean. The proof works for arbitrary domains D.
   It requires an inverse chart. It does not prove a Riemann mapping theorem. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology

namespace SLE

/-- Supremum of derivative norms of holomorphic disks centered at z in D.
Use the geometric interpretation on domains admitting a disk chart. -/
def extremalRadius (D : Set ℂ) (z : ℂ) : ℝ :=
  sSup {r : ℝ | ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧
    u 0 = z ∧ MapsTo u (ball 0 1) D ∧ ‖deriv u 0‖ = r}

/-- A disk uniformization gives the extremal radius when a holomorphic
inverse chart is supplied. The inverse data include both equations on the indicated sets. -/
theorem radius_of_chart {D : Set ℂ} {z : ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 = z)
    (hinto : MapsTo f (ball 0 1) D)
    (hg : DifferentiableOn ℂ g D) (hginto : MapsTo g D (ball 0 1))
    (hinv : LeftInvOn g f (ball 0 1)) (hr : RightInvOn g f D) :
    extremalRadius D z = ‖deriv f 0‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg0 : g z = 0 := by rw [← hf0]; exact hinv h0
  have hle : ∀ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) →
      u 0 = z → MapsTo u (ball 0 1) D → ‖deriv u 0‖ ≤ ‖deriv f 0‖ := by
    intro u hu hu0 huD
    have hv := hg.comp hu huD
    have hv0 : (g ∘ u) 0 = 0 := by rw [Function.comp_apply, hu0, hg0]
    have hb := Complex.norm_deriv_le_one_of_mapsTo_ball hv
      (by rw [hv0]; exact fun _ hx => ball_subset_closedBall (hginto (huD hx))) one_pos
    have he : (f ∘ (g ∘ u)) =ᶠ[𝓝 (0 : ℂ)] u := by
      filter_upwards [isOpen_ball.mem_nhds h0] with w hw
      exact hr (huD hw)
    rw [← he.deriv_eq, deriv_comp 0 (hf.differentiableAt
      (isOpen_ball.mem_nhds (show (g ∘ u) 0 ∈ ball (0 : ℂ) 1 from hginto (huD h0))))
      (hv.differentiableAt (isOpen_ball.mem_nhds h0)), hv0, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hb
  exact IsGreatest.csSup_eq (s := {r : ℝ | ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧
      u 0 = z ∧ MapsTo u (ball 0 1) D ∧ ‖deriv u 0‖ = r})
    ⟨⟨f, hf, hf0, hinto, rfl⟩, by rintro _ ⟨u,hu,hu0,huD,rfl⟩; exact hle u hu hu0 huD⟩

end SLE
