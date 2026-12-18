module
public import SLE.Endpoint
public import SLE.Radius
public import SLE.Internal.Enclosure

/-!
# Ordinary SLE bubbles in the upper half-plane
A single realization carries the finite-cut weak limits, moments and
enclosure laws. Only the ordered law is asserted to be unique.
-/
@[expose] public section
noncomputable section
open Set Real MeasureTheory Thesis.Rooted Thesis.Transience Thesis.Boundary
  Thesis.Angle Thesis.Radius
open scoped ENNReal

namespace SLE

export Thesis.Rooted (Root planarRadius encloses WeakEndpoint)
export Thesis.Enclosure (E area weight)
export Thesis.Radius (Q delta)

/-- The old radius is the extremal radius in the component containing i. -/
theorem radius_eq (x : Root) :
    planarRadius x = extremalRadius (Thesis.Rooted.domain x) Complex.I := rfl

/-- A realization on the canonical Brownian space. Its representative law
lives at 0. Translated ordered laws are obtained with `Ordinary.law`. -/
structure Ordinary (κ : ℝ) where
  pos : 0 < κ
  lt_four : κ < 4
  chords : ℝ → Paths → Arc
  source : PlanarChords pathLaw Thesis.Transience.coord (√κ) chords
  lift : Measure Root
  bubble : Bubble (√κ) pathLaw chords lift

theorem exists_ordinary {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) : Nonempty (Ordinary κ) := by
  obtain ⟨p,h,m,hm,-⟩ := Thesis.Bridge.proposition_1_1_5 hk hk'
  exact ⟨⟨hk,hk',p,h,m,hm⟩⟩

def ordinary {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) : Ordinary κ :=
  Classical.choice (exists_ordinary hk hk')

/-- Mass of enclosing i at the origin in the endpoint-separation normalization. -/
def normalization (κ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (massConstant (8/κ - 1))

namespace Ordinary

variable {κ : ℝ} (B : Ordinary κ)

def law (r : ℝ) : Measure Curve := Thesis.Enclosure.law r B.lift

theorem law_zero : B.law 0 = ordered B.lift := Thesis.Enclosure.law_zero _

theorem law_unique (D : Ordinary κ) (r : ℝ) : B.law r = D.law r := by
  unfold law Thesis.Enclosure.law
  rw [B.bubble.unique D.bubble B.source D.source]

theorem weakEndpoint : WeakEndpoint (√κ) pathLaw B.chords (B.law 0) := by
  rw [B.law_zero]
  exact B.bubble.weak B.source

/-- Apply the general relative-test theorem to the actual ordinary law. -/
theorem invariant_tests {s : ℝ} (hs : 0 < s) :
    AtCut (√κ) pathLaw B.chords s (B.lift.restrict (above s)) := by
  have hw := B.weakEndpoint
  rw [B.law_zero] at hw
  exact test_limit hw B.source hs

include B in
theorem driver_pos : 0 < √κ := sqrt_pos_of_pos B.pos

include B in
theorem driver_lt : √κ < 2 := by nlinarith [sq_sqrt B.pos.le, B.lt_four]

include B in
theorem shape_eq : shape (√κ) = 8/κ - 1 := by rw [shape,sq_sqrt B.pos.le]

theorem sigmaFinite (r : ℝ) : SigmaFinite (B.law r) := Thesis.Enclosure.law_sigma B.bubble r

theorem infinite : B.law 0 univ = ∞ := by
  rw [B.law_zero,ordered,Measure.map_apply forget_cont.measurable MeasurableSet.univ,preimage_univ]
  exact B.bubble.infinite Thesis.Bridge.canonical B.driver_pos B.driver_lt B.source

theorem finite_cutoff {s : ℝ} (hs : 0 < s) :
    IsFiniteMeasure ((B.law 0).restrict (regionAbove s)) := by
  rw [B.law_zero]
  exact B.bubble.finite_ordered hs

theorem finite_diameter {s : ℝ} (hs : 0 < s) :
    B.law 0 {x | s < diameter x} < ∞ := by
  have := B.finite_cutoff (half_pos hs)
  have hf := measure_lt_top ((B.law 0).restrict (regionAbove (s/2))) univ
  rw [Measure.restrict_apply_univ] at hf
  apply lt_of_le_of_lt (measure_mono ?_) hf
  intro x hx
  change s < diameter x at hx
  change s/2 < extent x
  linarith [diameter_le_twice_extent x]

theorem mass_lift : B.lift encloses = normalization κ ∧
    0 < B.lift encloses ∧ B.lift encloses < ∞ := by
  obtain ⟨hm,hp,hf⟩ := B.bubble.mass Thesis.Bridge.canonical B.driver_pos B.driver_lt B.source
  refine ⟨?_,hp,hf⟩
  rw [normalization,← B.shape_eq,← hm,Measure.real,ENNReal.ofReal_toReal hf.ne]

theorem conditioned : IsProbabilityMeasure (ProbabilityTheory.cond B.lift encloses) :=
  (B.bubble.condition Thesis.Bridge.canonical B.driver_pos B.driver_lt B.source).2

/-- The full extended-real identity, with both endpoints excluded. -/
theorem moment (α : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((planarRadius x / 2) ^ (2 * delta (√κ) α - 2))
      ∂(ProbabilityTheory.cond B.lift encloses)) =
    if √κ/2 < α ∧ α < Q (√κ) + 2/√κ then
      ENNReal.ofReal (Real.Gamma (2*α/√κ-1) * Real.Gamma (8/κ+1-2*α/√κ) /
        Real.Gamma (8/κ-1))
    else ∞ :=
  B.bubble.formula Thesis.Bridge.canonical B.pos B.lt_four B.source α

theorem enclosure_mass (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    B.law r (E q) = normalization κ * ENNReal.ofReal
      ((q.im / ‖q - (r:ℂ)‖ ^ 2) ^ (8/κ - 1)) := by
  rw [law,Thesis.Enclosure.enclosure_mass B.driver_pos B.driver_lt B.source B.bubble r hq,
    B.mass_lift.1,B.shape_eq]
  rfl

theorem enclosure_probability (r : ℝ) {q : ℂ} (hq : 0 < q.im) :
    IsProbabilityMeasure (ProbabilityTheory.cond (B.law r) (E q)) := by
  have h := B.mass_lift
  rw [h.1] at h
  have hm := Thesis.Enclosure.good_mass h.2.1 h.2.2 (8/κ-1) r hq
  rw [Thesis.Enclosure.intensity,Thesis.Enclosure.weight,← B.enclosure_mass r hq] at hm
  exact Thesis.Enclosure.conditioned_prob hm.1 hm.2

theorem area_ae (r : ℝ) : ∀ᵐ x ∂B.law r, 0 < area x ∧ area x < ∞ :=
  Thesis.Enclosure.area_ae B.bubble r

/-- Recover the original law by forgetting an area mark with inverse-area weight. -/
theorem recover (r : ℝ) :
    B.law r = (Thesis.Enclosure.mixture (normalization κ) (8/κ-1) r (B.law r)).withDensity
      (fun x => (area x)⁻¹) := by
  have := B.sigmaFinite r
  have h := B.mass_lift.2
  rw [B.mass_lift.1] at h
  exact Thesis.Enclosure.disintegrate h.1 h.2 (fun q hq => B.enclosure_mass r hq) (B.area_ae r)

theorem integrate (r : ℝ) {F : Curve → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂B.law r) =
      ∫⁻ q in Thesis.Geometry.upper, (normalization κ * ENNReal.ofReal (weight r q ^ (8/κ-1))) *
        ∫⁻ x, (area x)⁻¹ * F x ∂ProbabilityTheory.cond (B.law r) (E q) := by
  have := B.sigmaFinite r
  exact Thesis.Enclosure.test_formula (B.recover r) hF

end Ordinary
end SLE
