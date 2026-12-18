module
public import SLE.Radius
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The extremal radius as a function of a varying domain and center

The lower semicontinuity argument uses compact subdisks. In particular,
it needs no measurable choice of holomorphic charts or representatives.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology

namespace SLE

/-- The derivative norms entering the supremum in `extremalRadius`. -/
def diskSizes (D : Set ℂ) (z : ℂ) : Set ℝ :=
  {r | ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧
    u 0 = z ∧ MapsTo u (ball 0 1) D ∧ ‖deriv u 0‖ = r}

variable {D V : Set ℂ} {z w d : ℂ}

theorem extremalRadius_nonneg (D : Set ℂ) (z : ℂ) : 0 ≤ extremalRadius D z := by
  apply Real.sSup_nonneg
  rintro _ ⟨f,_,_,_,rfl⟩
  exact norm_nonneg _

theorem radius_outside (hz : z ∉ D) : extremalRadius D z = 0 := by
  have h : diskSizes D z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨u,_,rfl,hu,_⟩
    exact hz (hu (mem_ball_self one_pos))
  change sSup (diskSizes D z) = 0
  rw [h,Real.sSup_empty]

/-- A holomorphic disk centered at z stays in the component containing z. -/
theorem radius_component (D : Set ℂ) (z : ℂ) :
    extremalRadius (connectedComponentIn D z) z = extremalRadius D z := by
  unfold extremalRadius
  congr 1
  ext r
  constructor
  · rintro ⟨f,hf,hz,hm,hd⟩
    exact ⟨f,hf,hz,hm.mono_right (connectedComponentIn_subset _ _),hd⟩
  rintro ⟨f,hf,hz,hm,hd⟩
  have hc := (convex_ball (0:ℂ) 1).isPreconnected.image f hf.continuousOn
  exact ⟨f,hf,hz,fun t ht => hc.subset_connectedComponentIn
    ⟨0,mem_ball_self one_pos,hz⟩ hm.image_subset ⟨t,ht,rfl⟩,hd⟩

/-- Composition on the left gives a one-sided comparison. Only the target
needs an a priori bound on its derivative norms. -/
theorem radius_map_le {T : ℂ → ℂ} (ht : DifferentiableOn ℂ T D)
    (hm : MapsTo T D V) (hz : T z = w) (hd : HasDerivAt T d z)
    (hd' : 0 < ‖d‖) (hv : BddAbove (diskSizes V w)) :
    ‖d‖ * extremalRadius D z ≤ extremalRadius V w := by
  by_cases h : z ∈ D
  · rw [mul_comm,← le_div_iff₀ hd']
    apply csSup_le (s := diskSizes D z) ⟨_,fun _ => z,differentiableOn_const _,rfl,fun _ _ => h,rfl⟩
    rintro _ ⟨u,hu,hu0,hi,rfl⟩
    rw [le_div_iff₀ hd',mul_comm,← norm_mul]
    have hu' := (hu.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have he : HasDerivAt T d (u 0) := hu0.symm ▸ hd
    exact le_csSup hv ⟨T ∘ u,ht.comp hu hi,by rw [Function.comp_apply,hu0,hz],
      hm.comp hi,by rw [(he.comp 0 hu').deriv]⟩
  rw [radius_outside h,mul_zero]
  exact extremalRadius_nonneg _ _

/-- The raw radius is jointly lower semicontinuous in an open family of
domains and their center. Empty families of admissible disks have value zero. -/
theorem extremalRadius_lsc {X : Type*} [TopologicalSpace X] {U : X → Set ℂ}
    (ho : IsOpen {p : X × ℂ | p.2 ∈ U p.1})
    (hb : ∀ x z, BddAbove (diskSizes (U x) z)) :
    LowerSemicontinuous (fun p : X × ℂ => extremalRadius (U p.1) p.2) := by
  intro p t ht
  change t < extremalRadius (U p.1) p.2 at ht
  by_cases ht0 : t < 0
  · exact Eventually.of_forall fun _ => ht0.trans_le (extremalRadius_nonneg _ _)
  have hp : p.2 ∈ U p.1 := by
    by_contra hn
    rw [radius_outside hn] at ht
    exact ht0 ht
  have hn : (diskSizes (U p.1) p.2).Nonempty :=
    ⟨_,fun _ => p.2,differentiableOn_const _,rfl,fun _ _ => hp,rfl⟩
  obtain ⟨_,⟨f,hf,hz,hm,rfl⟩,hd⟩ := exists_lt_of_lt_csSup hn ht
  have hd0 := (le_of_not_gt ht0).trans_lt hd
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hd0).mpr hd)
  have hs0 : 0 < s := (div_nonneg (le_of_not_gt ht0) hd0.le).trans_lt hs
  have hsub : closedBall (0:ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs'
  let K := f '' closedBall 0 s
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (hf.continuousOn.mono hsub)
  let A := {a : (X × ℂ) × ℂ | a.2 + (a.1.2 - p.2) ∈ U a.1.1}
  have ha : IsOpen A := ho.preimage (show Continuous (fun a : (X × ℂ) × ℂ =>
    (a.1.1,a.2 + (a.1.2 - p.2))) by fun_prop)
  have hpk : {p} ×ˢ K ⊆ A := by
    rintro ⟨q,v⟩ ⟨hqp,⟨u,hu,rfl⟩⟩
    change q = p at hqp
    subst q
    change f u + (p.2 - p.2) ∈ U p.1
    simpa using hm (hsub hu)
  obtain ⟨N,_,hN,_,hpN,hK,hA⟩ :=
    generalized_tube_lemma isCompact_singleton hk ha hpk
  have hi : MapsTo (fun x : ℂ => (s:ℂ)*x) (ball 0 1) (closedBall 0 s) := by
    intro x hx
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
    exact mul_le_of_le_one_right hs0.le (mem_ball_zero_iff.mp hx).le
  have hder : HasDerivAt (fun x : ℂ => f (s*x)) (deriv f 0 * s) 0 := by
    have h₁ : HasDerivAt (fun x : ℂ => (s:ℂ)*x) (s:ℂ) 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).const_mul (s:ℂ)
    have h₂ := (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    exact (show HasDerivAt f (deriv f 0) ((s:ℂ)*0) by rw [mul_zero]; exact h₂).comp _ h₁
  filter_upwards [hN.mem_nhds (hpN (mem_singleton p))] with q hq
  have ht' : t < ‖deriv f 0 * (s:ℂ)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0,mul_comm]
    exact (div_lt_iff₀ hd0).mp hs
  apply ht'.trans_le
  apply le_csSup (hb q.1 q.2)
  exact ⟨fun x => f (s*x) + (q.2 - p.2),
    (hf.comp (by fun_prop) (hi.mono_right hsub)).add_const _,
    by simp [hz],fun x hx => hA (show (q,f (s*x)) ∈ _ from ⟨hq,hK ⟨(s:ℂ)*x,hi hx,rfl⟩⟩),
    by rw [(hder.add_const _).deriv]⟩

end SLE
