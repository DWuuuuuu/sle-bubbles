module
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.Ascoli
public import SLE.Curve.Core
public import SLE.Internal.Transience

-- Source: Stage8/Clock.lean
/-! # Changes of speed on an arc and its closing segment -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

def rush (t : Time) : Time :=
  ⟨min (2*t.val) 1, le_min (by linarith [t.2.1]) zero_le_one,min_le_right _ _⟩

def tailTime (t : Time) := max 0 (2*t.val-1)

theorem rush_cont : Continuous rush :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).min continuous_const) _

theorem tail_cont : Continuous tailTime :=
  continuous_const.max ((continuous_const.mul continuous_subtypeVal).sub continuous_const)

theorem rush_zero : rush 0 = 0 := by ext; norm_num [rush]
theorem rush_one : rush 1 = 1 := by ext; norm_num [rush]
theorem tail_zero : tailTime 0 = 0 := by norm_num [tailTime]
theorem tail_one : tailTime 1 = 1 := by norm_num [tailTime]

theorem early {t : Time} (h : 2*t.val ≤ 1) :
    (rush t).val = 2*t.val ∧ tailTime t = 0 :=
  ⟨min_eq_left h,max_eq_left (by linarith)⟩

theorem late {t : Time} (h : 1 ≤ 2*t.val) :
    rush t = 1 ∧ tailTime t = 2*t.val-1 :=
  ⟨Subtype.ext (min_eq_right h),max_eq_right (by linarith)⟩

theorem split_time (t : Time) : (rush t).val + tailTime t = 2*t.val := by
  rcases le_total (2*t.val) 1 with h|h
  · rw [(early h).1,(early h).2,add_zero]
  rw [(late h).1,(late h).2]
  change 1 + _ = _
  ring

def extendTime (σ : Time ≃ₜ Time) (t : Time) : Time :=
  ⟨((σ (rush t)).val + tailTime t) / 2, by
    have ha : 0 ≤ tailTime t := le_max_left _ _
    have hb : tailTime t ≤ 1 := max_le zero_le_one (by linarith [t.2.2])
    constructor <;> linarith [(σ (rush t)).2.1,(σ (rush t)).2.2]⟩

theorem extendTime_cont (σ : Time ≃ₜ Time) : Continuous (extendTime σ) :=
  Continuous.subtype_mk ((continuous_subtypeVal.comp (σ.continuous.comp rush_cont)).add
    tail_cont |>.div_const 2) _

theorem extendTime_eq {σ : Time ≃ₜ Time} (hσ : σ 1 = 1) (t : Time) :
    rush (extendTime σ t) = σ (rush t) ∧ tailTime (extendTime σ t) = tailTime t := by
  have he : 2*(extendTime σ t).val = (σ (rush t)).val + tailTime t := by
    change 2*((_+_)/2) = _
    ring
  rcases le_total (2*t.val) 1 with h|h
  · rw [(early h).2,add_zero] at he
    obtain ⟨a,b⟩ := early (he.trans_le (σ (rush t)).2.2)
    exact ⟨Subtype.ext (a.trans he),b.trans (early h).2.symm⟩
  rw [(late h).1,hσ] at he ⊢
  change 2*(extendTime σ t).val = 1 + tailTime t at he
  have ha : 0 ≤ tailTime t := le_max_left _ _
  obtain ⟨a,b⟩ := late (t := extendTime σ t) (by linarith)
  exact ⟨a,by linarith⟩

theorem extendTime_inv {σ : Time ≃ₜ Time} (hσ : σ 1 = 1) (t : Time) :
    extendTime σ.symm (extendTime σ t) = t := by
  apply Subtype.ext
  change ((σ.symm (rush (extendTime σ t))).val + tailTime (extendTime σ t))/2 = t.val
  rw [(extendTime_eq hσ t).1,(extendTime_eq hσ t).2,σ.symm_apply_apply,split_time]
  ring

def fullTime (σ : Time ≃ₜ Time) (hσ : σ 1 = 1) : Time ≃ₜ Time where
  toFun := extendTime σ
  invFun := extendTime σ.symm
  left_inv := extendTime_inv hσ
  right_inv := extendTime_inv (σ.symm_apply_eq.mpr hσ.symm)
  continuous_toFun := extendTime_cont _
  continuous_invFun := extendTime_cont _

theorem full_zero {σ : Time ≃ₜ Time} (h₀ : σ 0 = 0) (h₁ : σ 1 = 1) :
    fullTime σ h₁ 0 = 0 := by
  change extendTime σ 0 = 0
  ext
  simp [extendTime,rush_zero,tail_zero,h₀]

theorem full_one {σ : Time ≃ₜ Time} (h₁ : σ 1 = 1) : fullTime σ h₁ 1 = 1 := by
  change extendTime σ 1 = 1
  ext
  norm_num [extendTime,rush_one,tail_one,h₁]

end Thesis.Rooted

end
end

-- Source: Stage8/Plane.lean
/-! # Planar arcs in the upper half-plane and the pinned chart -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

/-- Oriented paths from the real axis to zero avoiding the mark, with their uniform metric. -/
abbrev Arc := {p : Plane // (p 0).im = 0 ∧ p 1 = 0 ∧
  ∀ t, 0 ≤ (p t).im ∧ p t ≠ Complex.I}

abbrev Root := {p : Arc // p.val 0 = 0}

def SimpleArc (p : Arc) := InjOn p.val (Iio 1)
def Reaches (a : ℝ) (p : Arc) := ∃ t, a < ‖p.val t‖

theorem reaches_open (a : ℝ) : IsOpen {p | Reaches a p} := by
  simp only [Reaches,ofPred_exists]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const
    (continuous_subtypeVal.eval (continuous_const (y := t))).norm

theorem chart_den {z : ℂ} (hz : 0 ≤ z.im) : z - conj Complex.I ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp at hh
  linarith

theorem pin_bounds {z : ℂ} (hz : 0 ≤ z.im) (ha : z ≠ Complex.I) :
    cayley Complex.I z ≠ 0 ∧ ‖cayley Complex.I z‖ ≤ 1 ∧ cayley Complex.I z ≠ 1 := by
  have hn := chart_den hz
  refine ⟨div_ne_zero (sub_ne_zero.mpr ha) hn,?_,?_⟩
  · rcases hz.eq_or_lt with h|h
    · have he : (z.re:ℂ) = z := Complex.ext rfl (by simpa)
      exact le_of_eq (by simpa only [boundary,he] using boundary_unit z.re)
    exact (mem_ball_zero_iff.mp (cayley_into (by simp) h)).le
  intro he
  have hh := congrArg Complex.im ((div_eq_one_iff_eq hn).mp he)
  simp at hh
  linarith

theorem unpin {z : ℂ} (h : 0 ≤ z.im) : original (cayley Complex.I z) = z := by
  have hn : z + Complex.I ≠ 0 := by simpa using chart_den h
  have hd : 1-(z-Complex.I)/(z+Complex.I) ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    have hh := congrArg Complex.im ((div_eq_one_iff_eq hn).mp he.symm)
    simp at hh
    linarith
  rw [original,cayley,Complex.conj_I,sub_neg_eq_add,div_eq_iff hd]
  field_simp
  ring

theorem unpin_boundary (r : ℝ) : original (boundary r) = r := unpin (by simp)

theorem repin {z : ℂ} (hz : ‖z‖ ≤ 1) (hn : z ≠ 1) :
    0 ≤ (original z).im ∧ cayley Complex.I (original z) = z := by
  rcases hz.eq_or_lt with he|he
  · obtain ⟨r,rfl⟩ := boundary_point he hn
    rw [unpin_boundary]
    exact ⟨le_rfl,rfl⟩
  exact ⟨(original_pos (mem_ball_zero_iff.mpr he)).le,original_inverse (mem_ball_zero_iff.mpr he)⟩

def intoDisk (p : Plane) (hc : p 0 = p 1)
    (hh : ∀ t, 0 ≤ (p t).im ∧ p t ≠ Complex.I) : Loop := by
  let q := fun t => cayley Complex.I (p t)
  have hq : Continuous q := (p.continuous.sub continuous_const).div
    (p.continuous.sub continuous_const) (fun t => chart_den (hh t).1)
  let K : NonemptyCompacts ℂ := ⟨⟨range q,isCompact_range hq⟩,range_nonempty _⟩
  have he : (0:ℂ) ∉ (K : Set ℂ) := by
    rintro ⟨t,ht⟩
    exact (pin_bounds (hh t).1 (hh t).2).1 ht
  have hu : ∀ z ∈ (K : Set ℂ), ‖z‖ ≤ 1 := by
    rintro _ ⟨t,rfl⟩
    exact (pin_bounds (hh t).1 (hh t).2).2.1
  exact ⟨q,hq,congrArg (cayley Complex.I) hc,⟨K,he,hu⟩,rfl⟩

def loopOf (p : Root) := intoDisk p.val.val (p.2.trans p.val.2.2.1.symm) p.val.2.2.2

theorem in_plane (p : Root) : original ∘ (loopOf p).path = p.val.val := by
  funext t
  exact unpin (p.val.2.2.2 t).1

theorem loop_jordan {p : Root} (h : SimpleArc p.val) : Jordan (loopOf p) := by
  refine ⟨?_,fun t => (pin_bounds (p.val.2.2.2 t).1 (p.val.2.2.2 t).2).2.2⟩
  intro t ht s hs he
  apply h ht hs
  rw [← in_plane p]
  exact congrArg original he

theorem loop_cont : Continuous (fun p => curve (loopOf p)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun x : Root × Time => x.1.val.val x.2) :=
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)).eval continuous_snd
  exact (h.sub continuous_const).div (h.sub continuous_const)
    (fun x => chart_den (x.1.val.2.2.2 x.2).1)

end Thesis.Rooted

end
end

-- Source: Stage8/Pause.lean
/-! # A terminal pause leaves every curve test unchanged -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

theorem clock_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Time ≃ₜ Time, σ 0 = 0 ∧ σ 1 = 1 ∧ ∀ t, dist (rush t) (σ t) < ε := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hε (show (0:ℝ) < 1 from zero_lt_one))
  have hdε := hd'.trans_le (min_le_left _ _)
  have hd₁ := hd'.trans_le (min_le_right _ _)
  let f : Time → Time := fun t => ⟨(1-d)*(rush t).val+d*t.val,by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) (rush t).2.1) (mul_nonneg hd.le t.2.1)
    nlinarith [(rush t).2.2,t.2.2]⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtypeVal.comp rush_cont)).add
      (continuous_const.mul continuous_subtypeVal)) _
  have h₀ : f 0 = 0 := by ext; simp [f,rush_zero]
  have h₁ : f 1 = 1 := by ext; simp [f,rush_one]
  have hm : StrictMono f := by
    intro s t hst
    change s.val < t.val at hst
    have hv : (rush s).val ≤ (rush t).val := min_le_min (by linarith) le_rfl
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-d))
      (mul_lt_mul_of_pos_left hst hd)
  have hs : Function.Surjective f := by
    intro t
    apply intermediate_value_univ 0 1 hf
    rw [h₀,h₁]
    exact ⟨t.2.1,t.2.2⟩
  refine ⟨(hm.orderIsoOfSurjective f hs).toHomeomorph,h₀,h₁,fun t => ?_⟩
  change dist (rush t).val ((1-d)*(rush t).val+d*t.val) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith [t.2.1,t.2.2,(rush t).2.1,(rush t).2.2]

theorem same_test {f : Loop → ℝ} (hf : CurveTest f) {l k : Loop}
    (hn : ∀ δ > 0, Near l k δ) : f l = f k := by
  by_contra h
  obtain ⟨δ,hδ,hh⟩ := hf.2 l _ (dist_pos.mpr h)
  exact (lt_irrefl _) (hh k (hn δ hδ))

theorem pause_test {f : Loop → ℝ} (hf : CurveTest f) {l k : Loop}
    (he : ∀ t, l.path t = k.path (rush t)) : f l = f k := by
  apply same_test hf
  intro δ hδ
  obtain ⟨ε,hε,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous k.continuous) δ hδ
  obtain ⟨σ,h₀,h₁,hs⟩ := clock_approx hε
  exact ⟨σ,h₀,h₁,fun t => he t ▸ hu (hs t)⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Close.lean
/-! # Closing a planar arc, including a degenerate interval at the root -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

def shut (p : Arc) : Plane where
  toFun t := p.val (rush t) + (tailTime t : ℂ) * p.val 0
  continuous_toFun := (p.val.continuous.comp rush_cont).add
    ((Complex.continuous_ofReal.comp tail_cont).mul continuous_const)

theorem shut_cont : Continuous (fun x : Arc × Time => shut x.1 x.2) := by
  have h : Continuous (fun x : Arc × Time => x.1.val) := continuous_subtypeVal.comp continuous_fst
  exact (h.eval (rush_cont.comp continuous_snd)).add
    ((Complex.continuous_ofReal.comp (tail_cont.comp continuous_snd)).mul (h.eval continuous_const))

theorem shut_closed (p : Arc) : shut p 0 = shut p 1 := by
  simp [shut,rush_zero,rush_one,tail_zero,tail_one,p.2.2.1]

theorem shut_early (p : Arc) {t : Time} (h : 2*t.val ≤ 1) :
    shut p t = p.val (rush t) := by simp [shut,(early h).2]

theorem shut_late (p : Arc) {t : Time} (h : 1 ≤ 2*t.val) :
    shut p t = (tailTime t:ℂ)*p.val 0 := by simp [shut,(late h).1,p.2.2.1]

theorem shut_valid (p : Arc) (t : Time) : 0 ≤ (shut p t).im ∧ shut p t ≠ Complex.I := by
  rcases le_total (2*t.val) 1 with h|h
  · rw [shut_early p h]
    exact p.2.2.2 _
  rw [shut_late p h]
  have he : ((tailTime t:ℂ)*p.val 0).im = 0 := by simp [Complex.mul_im,p.2.1]
  refine ⟨he.ge,fun hh => ?_⟩
  simp [hh] at he

def closedArc (p : Arc) : Loop := intoDisk (shut p) (shut_closed p) (shut_valid p)

theorem closed_cont : Continuous (fun p => curve (closedArc p)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (shut_cont.sub continuous_const).div (shut_cont.sub continuous_const)
    (fun x => chart_den (shut_valid x.1 x.2).1)

theorem closed_original (p : Arc) (t : Time) :
    original ((closedArc p).path t) = shut p t := unpin (shut_valid p t).1

def halfTime (t : Time) : Time := ⟨t.val/2,by constructor <;> linarith [t.2.1,t.2.2]⟩

theorem shut_half (p : Arc) (t : Time) : shut p (halfTime t) = p.val t := by
  have h : 2*(halfTime t).val ≤ 1 := by
    change 2*(t.val/2) ≤ 1
    linarith [t.2.2]
  rw [shut_early p h]
  exact congrArg p.val (Subtype.ext ((early h).1.trans (by change 2*(t.val/2) = _; ring)))

theorem reaches_shut {p : Arc} {a : ℝ} : (∃ t, a < ‖shut p t‖) ↔ Reaches a p := by
  constructor
  · rintro ⟨t,ht⟩
    rcases le_total (2*t.val) 1 with h|h
    · exact ⟨rush t,by rwa [shut_early p h] at ht⟩
    refine ⟨0,ht.trans_le ?_⟩
    rw [shut_late p h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ tailTime t from le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (by linarith [t.2.2]))
  rintro ⟨t,ht⟩
  exact ⟨halfTime t,by rwa [shut_half]⟩

theorem reaches_iff (p : Arc) : Reaches (1/2) p ↔ Large (closedArc p) := by
  rw [← reaches_shut,Large]
  apply exists_congr
  intro t
  have hn : (closedArc p).path t ≠ 1 :=
    (pin_bounds (shut_valid p t).1 (shut_valid p t).2).2.2
  rw [large_iff hn,closed_original]

theorem degenerate {f : Loop → ℝ} (hf : CurveTest f) (p : Root) :
    f (closedArc p.val) = f (loopOf p) := by
  apply pause_test hf
  intro t
  change cayley _ (shut _ _) = cayley _ _
  simp [shut,p.2]

end Thesis.Rooted

end
end

-- Source: Stage8/Tests.lean
/-! # Bounded continuous observables modulo endpoint-preserving time changes -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

def SameArc (p q : Arc) := ∃ σ : Time ≃ₜ Time, σ 0 = 0 ∧ σ 1 = 1 ∧
  ∀ t, p.val t = q.val (σ t)

def ArcTest (F : Arc → ℝ) := Continuous F ∧ (∃ C : ℝ, ∀ p, ‖F p‖ ≤ C) ∧
  ∀ p q, SameArc p q → F p = F q

theorem same_closed {p q : Arc} (h : SameArc p q) {δ : ℝ} (hδ : 0 < δ) :
    Near (closedArc p) (closedArc q) δ := by
  obtain ⟨σ,h₀,h₁,he⟩ := h
  refine ⟨fullTime σ h₁,full_zero h₀ h₁,full_one h₁,fun t => ?_⟩
  have hv : shut p t = shut q (extendTime σ t) := by
    simp [shut,he,(extendTime_eq h₁ t).1,(extendTime_eq h₁ t).2,h₀]
  change dist (cayley _ (shut p t)) (cayley _ (shut q (extendTime σ t))) < δ
  rwa [hv,dist_self]

theorem pull_test {f : Loop → ℝ} (hf : CurveTest f) : ArcTest (f ∘ closedArc) := by
  obtain ⟨C,hC⟩ := hf.1
  refine ⟨continuous_iff_continuousAt.mpr ?_,⟨C,fun _ => hC _⟩,fun _ _ h =>
    same_test hf (fun _ hδ => same_closed h hδ)⟩
  intro p
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨d,hd,hv⟩ := hf.2 (closedArc p) ε hε
  obtain ⟨δ,hδ,hw⟩ := Metric.continuousAt_iff.mp (closed_cont.continuousAt (x := p)) d hd
  refine ⟨δ,hδ,fun q hq => ?_⟩
  rw [dist_comm]
  refine hv _ ⟨Homeomorph.refl _,rfl,rfl,fun t => ?_⟩
  have hh := hw hq
  rw [dist_comm] at hh
  exact (ContinuousMap.dist_lt_iff hd).mp hh t

theorem same_start {p q : Arc} (he : SameArc p q) : p.val 0 = q.val 0 := by
  obtain ⟨_,h,_,hp⟩ := he
  rw [hp,h]

theorem same_reaches {p q : Arc} (he : SameArc p q) (a : ℝ) : Reaches a p ↔ Reaches a q := by
  obtain ⟨σ,_,_,hp⟩ := he
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨σ t,by rwa [hp] at ht⟩
  rintro ⟨t,ht⟩
  exact ⟨σ.symm t,by rwa [hp,σ.apply_symm_apply]⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Curve.lean
/-! # The completed space of ordered curves -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

theorem quotient_equal {p q : Arc} (h : SameArc p q) : quotientPath p.val = quotientPath q.val := by
  obtain ⟨σ,h₀,h₁,he⟩ := h
  apply dist_le_zero.mp
  rw [curve_distance]
  apply (frechet_le p.val q.val ⟨σ,h₀,h₁⟩).trans
  apply (ContinuousMap.dist_le le_rfl).mpr
  exact fun t => le_of_eq (dist_eq_zero.mpr (he t))

theorem curve_test (f : BoundedContinuousFunction Curve ℝ) :
    ArcTest (fun a => f (quotientPath a.val)) :=
  ⟨f.continuous.comp (quotient_lipschitz.continuous.comp continuous_subtypeVal),
    ⟨‖f‖,fun _ => f.norm_coe_le_norm _⟩,fun _ _ h => congrArg f (quotient_equal h)⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Density.lean
/-! # Paths without constant intervals are dense in the completion -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

def Moving (p : Plane) := ∀ s t : Time, s < t →
  ∃ u ∈ Ioo s t, ∃ v ∈ Ioo s t, p u ≠ p v

theorem moves_simple {p : Arc} (h : SimpleArc p) : Moving p.val := by
  intro s t hst
  obtain ⟨u,hs,ht⟩ := exists_between hst
  obtain ⟨v,hu,hv⟩ := exists_between ht
  have ht' : t ≤ 1 := t.property.2
  exact ⟨u,⟨hs,ht⟩,v,⟨hs.trans hu,hv⟩,fun he =>
    hu.ne (h (ht.trans_le ht') (hv.trans_le ht') he)⟩

/-- A small linear perturbation can avoid the slopes of all intervals whose
endpoints lie in a fixed countable dense set. -/
theorem moving_approx (p : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Plane, Moving q ∧ dist p q < ε := by
  let d := denseSeq Time
  let slope : ℕ × ℕ → ℝ := fun i =>
    ((p (d i.1)).re - (p (d i.2)).re) / ((d i.2).val - (d i.1).val)
  have hn : ¬Ioo 0 ε ⊆ range slope := by
    intro ha
    have hz := measure_mono_null ha ((countable_range slope).measure_zero volume)
    rw [Real.volume_Ioo,sub_zero] at hz
    exact (ENNReal.ofReal_pos.mpr hε).ne' hz
  obtain ⟨a,⟨ha,hε'⟩,hm⟩ := not_subset.mp hn
  let q : Plane := ⟨fun t => p t + (a*t.val : ℝ), by fun_prop⟩
  refine ⟨q,?_,(ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  · intro s t hst
    obtain ⟨i,hi⟩ := (denseRange_denseSeq Time).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hst)
    obtain ⟨j,hj⟩ := (denseRange_denseSeq Time).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hi.2)
    refine ⟨d i,hi,d j,⟨hi.1.trans hj.1,hj.2⟩,fun he => hm ⟨(i,j),?_⟩⟩
    have ht : (d i).val < (d j).val := hj.1
    have ha' := congrArg Complex.re he
    simp only [q,ContinuousMap.coe_mk,Complex.add_re,Complex.ofReal_re] at ha'
    apply (div_eq_iff (sub_pos.mpr ht).ne').mpr
    change (p (d i)).re - (p (d j)).re = a * ((d j).val - (d i).val)
    linarith
  intro t
  change dist (p t) (p t + ((a*t.val : ℝ) : ℂ)) < ε
  rw [dist_self_add_right,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ha.le t.property.1)]
  exact (mul_le_of_le_one_right ha.le t.property.2).trans_lt hε'

theorem moving_dense : DenseRange (fun p : {p : Plane // Moving p} => quotientPath p.val) := by
  have hd : DenseRange (fun p : {p : Plane // Moving p} => Route.mk p.val) := by
    apply Metric.denseRange_iff.mpr
    intro p r hr
    obtain ⟨q,hm,hq⟩ := moving_approx p.path hr
    exact ⟨⟨q,hm⟩,(frechet_uniform _ _).trans_lt hq⟩
  exact UniformSpace.Completion.denseRange_coe.comp hd (UniformSpace.Completion.continuous_coe _)

end Thesis.Rooted

end
end

-- Source: Stage8/Open.lean
/-! # Recover the actual planar chord before adjoining the closing segment -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {b : ℝ → ℝ} {r : ℝ}

theorem path_ext {l k : Loop} (h : l.path = k.path) : l = k := by
  have he : l.trace = k.trace := by
    apply Subtype.ext
    apply NonemptyCompacts.ext
    change hull l.trace = hull k.trace
    rw [← l.image,← k.image,h]
  cases l
  cases k
  congr

theorem half_eq (b : ℝ → ℝ) (r : ℝ) (t : Time) :
    walk b r (halfTime t) = chord b r t := by
  change joinPath b r (2*(t.val/2)) = joinPath b r t.val
  rw [mul_div_cancel₀ _ two_ne_zero]

theorem chord_bounds (h : Marked b r) (he : Escapes b) (t : Time) :
    ‖chord b r t‖ ≤ 1 ∧ chord b r t ≠ 1 ∧ chord b r t ≠ 0 := by
  rw [← half_eq]
  let l := loop h he
  exact ⟨l.trace.2.2 _ (show l.path (halfTime t) ∈ hull l.trace by
    rw [← l.image]; exact mem_range_self _),walk_avoids_pole h _,l.away _⟩

def rawArc (h : Marked b r) (he : Escapes b) : Arc := by
  have hc : Continuous (chord b r) := (join_cont h he).comp continuous_subtypeVal
  have ht : Continuous (original ∘ chord b r) :=
    (continuous_const.mul (continuous_const.add hc)).div (continuous_const.sub hc)
      (fun t => sub_ne_zero.mpr (chord_bounds h he t).2.1.symm)
  refine ⟨⟨original ∘ chord b r,ht⟩,?_,?_,fun t => ?_⟩
  · change (original (chord b r 0)).im = 0
    rw [chord_start h,unpin_boundary,Complex.ofReal_im]
  · change original (chord b r 1) = 0
    rw [chord_end,unpin_boundary,Complex.ofReal_zero]
  obtain ⟨hu,hn,h₀⟩ := chord_bounds h he t
  obtain ⟨hp,hq⟩ := repin hu hn
  refine ⟨hp,fun hv => h₀ ?_⟩
  change original (chord b r t) = Complex.I at hv
  rw [hv,cayley_center] at hq
  exact hq.symm

theorem raw_start (h : Marked b r) (he : Escapes b) :
    (rawArc h he).val 0 = (r:ℂ) := by
  change original (chord b r 0) = _
  rw [chord_start h,unpin_boundary]

theorem raw_injective (h : Marked b r) (he : Escapes b) :
    Function.Injective (rawArc h he).val := by
  intro s t ht
  exact chord_injective h (original_inj (chord_bounds h he s).2.1 (chord_bounds h he t).2.1 ht)

theorem raw_closed (h : Marked b r) (he : Escapes b) :
    closedArc (rawArc h he) = loop h he := by
  apply path_ext
  funext t
  change cayley _ (shut (rawArc h he) t) = walk b r t
  rcases le_total (2*t.val) 1 with ht|ht
  · rw [shut_early _ ht]
    change cayley _ (original (chord b r (rush t))) = _
    have hv := chord_bounds h he (rush t)
    rw [(repin hv.1 hv.2.1).2]
    exact congrArg (joinPath b r) (early ht).1
  rw [shut_late _ ht,raw_start,(late ht).2,walk,joinPath,ite_eq_right (not_lt.mpr ht),
    boundary,Complex.ofReal_mul]

end Thesis.Rooted

end
end

-- Source: Stage8/Planar.lean
/-! # Measurable Brownian chords in the original half-plane -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g r : ℝ} {p : Ω → Arc}

structure PlanarChord (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g r : ℝ) (p : Ω → Arc) : Prop where
  measurable : Measurable p
  start : ∀ w, (p w).val 0 = (r:ℂ)
  simple : ∀ w, Function.Injective (p w).val
  formula : ∀ᵐ w ∂P, ∀ t, (p w).val t = original (chord (drive B g w) r t)
  closed : ChordSample P B g r (closedArc ∘ p)

theorem planar_chord (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hr : r ∈ Ioc (0:ℝ) 1) : ∃ p, PlanarChord P B g r p := by
  obtain ⟨C,hc,hw,h⟩ := nice_version hB g (F := fun b => Marked b r ∧ Escapes b)
    ((marked_ae hB hg hg' hr.1).and (escapes_ae hB hg hg'))
  let p := fun w => rawArc (h w).1 (h w).2
  have hm : Measurable p := by
    have hme : Measurable (fun w => (p w).val) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      have hv : Measurable (fun w => chord (drive C g w) r t) := by
        by_cases ht : (t:ℝ) < 1
        · simp only [chord,joinPath,ite_eq_left ht]
          exact pinned_measurable hc (fun w => (h w).1.path) (toTime_pos ht) _
        simp only [chord,joinPath,ite_eq_right ht]
        exact measurable_const
      exact (measurable_const.mul (measurable_const.add hv)).div (measurable_const.sub hv)
    exact hme.subtype_mk
  refine ⟨p,hm,fun w => raw_start _ _,fun w => raw_injective _ _,?_,?_⟩
  · filter_upwards [hw] with w hh t
    rw [same_driver hh g]
    rfl
  have hm' : Measurable (fun w => curve ((closedArc ∘ p) w)) :=
    closed_cont.measurable.comp hm
  have he (w) : (closedArc ∘ p) w = loop (h w).1 (h w).2 := raw_closed _ _
  refine ⟨⟨⟨parametrized_loop hm',?_,?_⟩,?_⟩,hm',?_⟩
  · exact Eventually.of_forall fun w => (he w).symm ▸ closing (h w).1 (h w).2 hr.2
  · filter_upwards [hw] with w hh
    rw [he,same_driver hh g]
    exact ⟨_,(h w).1.slits (h w).2⟩
  · filter_upwards [hw] with w hh
    rw [he,same_driver hh g]
    rfl
  intro w
  rw [he]
  exact jordan_loop _ _

def PlanarChords (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g : ℝ) (p : ℝ → Ω → Arc) :=
  ∀ r ∈ Ioc (0:ℝ) 1, PlanarChord P B g r (p r)

theorem planar_chords (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∃ p, PlanarChords P B g p := by
  classical
  obtain ⟨d,-⟩ := planar_chord hB hg hg' (right_mem_Ioc.mpr one_pos)
  have hs (r : ℝ) : ∃ p, r ∈ Ioc (0:ℝ) 1 → PlanarChord P B g r p := by
    by_cases hr : r ∈ Ioc (0:ℝ) 1
    · obtain ⟨p,hp⟩ := planar_chord hB hg hg' hr
      exact ⟨p,fun _ => hp⟩
    exact ⟨d,fun h => (hr h).elim⟩
  choose p hp using hs
  exact ⟨p,hp⟩

theorem PlanarChords.closed {q : ℝ → Ω → Arc} (h : PlanarChords P B g q) :
    Chords P B g (fun r => closedArc ∘ q r) := fun _ hr => (h _ hr).closed

theorem PlanarChord.agree {q : Ω → Arc} (h : PlanarChord P B g r p) (k : PlanarChord P B g r q) :
    p =ᵐ[P] q := by
  filter_upwards [h.formula,k.formula] with w hw hv
  exact Subtype.ext (ContinuousMap.ext fun t => (hw t).trans (hv t).symm)

end Thesis.Rooted

end
end

-- Source: Stage8/Domain.lean
/-! # The enclosing event and conformal radius in the original half-plane -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

def encloses := {p : Root | Inside p.val.val Complex.I}

def domain (p : Root) := connectedComponentIn (Geometry.upper \ range p.val.val) Complex.I

def planarRadius (p : Root) := sSup {d : ℝ | ∃ u : ℂ → ℂ, DifferentiableOn ℂ u disk ∧
  u 0 = Complex.I ∧ MapsTo u disk (domain p) ∧ ‖deriv u 0‖ = d}

theorem enclosure_exact : encloses = enclosesI loopOf := by
  ext p
  simp only [encloses,enclosesI,Surrounds,in_plane]

theorem component_exact (p : Root) : domain p = component (loopOf p).trace := by
  suffices Geometry.upper \ range p.val.val = region (loopOf p).trace by
    rw [domain,component,this]
  ext z
  change (0 < z.im ∧ z ∉ range p.val.val) ↔
    0 < z.im ∧ cayley Complex.I z ∉ hull (loopOf p).trace
  rw [← (loopOf p).image]
  apply and_congr_right
  intro hz
  constructor
  · rintro h ⟨t,ht⟩
    exact h ⟨t,(congrFun (in_plane p).symm t).trans ((congrArg original ht).trans (unpin hz.le))⟩
  rintro h ⟨t,rfl⟩
  exact h ⟨t,rfl⟩

theorem radius_exact (p : Root) : planarRadius p = Rad (loopOf p).trace := by
  rw [planarRadius,Rad]
  congr 1
  ext d
  constructor
  · rintro ⟨u,hu,h₀,hm,h⟩
    rw [component_exact] at hm
    have hv := hm.mono_right (connectedComponentIn_subset _ _)
    exact ⟨u,⟨hu,h₀,fun _ hz => (hv hz).1,fun _ hz => (hv hz).2⟩,h⟩
  rintro ⟨u,hu,h⟩
  exact ⟨u,hu.hol,hu.center,by rw [component_exact]; exact hu.into_component,h⟩

theorem random_root : RandomLoop loopOf := parametrized_loop loop_cont.measurable

theorem radius_measurable : Measurable planarRadius := by
  have he : planarRadius = fun p => 2 * cr (traces loopOf p) := funext fun p =>
    (radius_exact p).trans (factor_two _)
  rw [he]
  exact measurable_const.mul (cr_continuous.measurable.comp random_root.trace)

def SimpleRoot (p : Root) := SimpleArc p.val

theorem encloses_iff {p : Root} (h : SimpleRoot p) :
    p ∈ encloses ↔ Winds (loopOf p) := by
  rw [enclosure_exact]
  exact surrounds_iff (loop_jordan h)

theorem reaches_of_encloses {p : Root} (h : SimpleRoot p) (he : p ∈ encloses) :
    Reaches (1/2) p.val := by
  obtain ⟨t,ht⟩ := ((encloses_iff h).mp he).large
  have h₁ := (large_iff ((loop_jordan h).2 t)).mp ht
  exact ⟨t,by rw [← in_plane]; exact h₁⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Endpoint.lean
/-! # From the planar endpoint normalization to the closed-loop theorem -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g κ : ℝ} {ν : Measure Root}

def outer (p : Ω → Arc) := {w | Reaches (1/2) (p w)}

def weightedTest (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (f : Arc → ℝ) (r : ℝ) :=
  r ^ (-shape g) * ∫ w in outer (p r), f (p r w) ∂P

/-- Endpoint convergence tested on the original open arcs. The limiting measure
is on paths rooted at zero. No winding or conditional convergence occurs here. -/
def Endpoint (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (ν : Measure Root) :=
  ∀ f, ArcTest f → Tendsto (weightedTest g P p f) (𝓝[>] (0:ℝ))
    (𝓝 (∫ q, f q.val ∂ν))

omit [MeasurableSpace Ω] in
theorem outer_eq (a : Ω → Arc) : outer a = large (closedArc ∘ a) :=
  Set.ext fun _ => reaches_iff _

theorem Endpoint.coalesces (h : Endpoint g P p ν) :
    Coalesces g P (fun r => closedArc ∘ p r) ν loopOf := by
  intro f hf
  have he : (∫ q : Root, (f ∘ closedArc) q.val ∂ν) = ∫ q, f (loopOf q) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun q => degenerate hf q)
  rw [← he]
  apply (h _ (pull_test hf)).congr'
  filter_upwards with r
  rw [weightedTest,outer_eq]
  rfl

theorem Endpoint.mass (hl : Endpoint g P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (hj : ∀ᵐ q ∂ν, SimpleRoot q) :
    ν.real encloses = massConstant (shape g) ∧ 0 < ν.real encloses := by
  rw [enclosure_exact]
  exact enclosure_mass hB hg hg' h.closed random_root
    (hj.mono fun _ hq => loop_jordan hq) hl.coalesces

theorem Endpoint.condition [IsFiniteMeasure ν] (hl : Endpoint g P p ν)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (hj : ∀ᵐ q ∂ν, SimpleRoot q) :
    NullMeasurableSet encloses ν ∧ IsProbabilityMeasure (ProbabilityTheory.cond ν encloses) := by
  rw [enclosure_exact]
  exact conditioned_probability hB hg hg' h.closed random_root
    (hj.mono fun _ hq => loop_jordan hq) hl.coalesces

def Formula (κ : ℝ) (ν : Measure Root) := ∀ α : ℝ,
    (∫⁻ q, ENNReal.ofReal ((planarRadius q / 2) ^ (2 * delta (√κ) α - 2))
      ∂(ProbabilityTheory.cond ν encloses)) =
      if √κ/2 < α ∧ α < Q (√κ) + 2/√κ then
        ENNReal.ofReal (Real.Gamma (2*α/√κ-1) * Real.Gamma (8/κ+1-2*α/√κ) /
          Real.Gamma (8/κ-1))
      else ∞

theorem Endpoint.formula [IsFiniteMeasure ν] (hl : Endpoint (√κ) P p ν)
    (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4)
    (h : PlanarChords P B (√κ) p) (hj : ∀ᵐ q ∂ν, SimpleRoot q) : Formula κ ν := by
  intro α
  simp only [radius_exact,enclosure_exact]
  exact h.closed.bubble_radius hB hk hk' loop_cont.measurable
    (hj.mono fun _ hq => loop_jordan hq) hl.coalesces α

theorem Endpoint.conditional (hl : Endpoint g P p ν) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (hj : ∀ᵐ q ∂ν, SimpleRoot q) {f : Loop → ℝ} (hf : CurveTest f) :
    Tendsto (fun r => ∫ w, f (closedArc (p r w))
        ∂(ProbabilityTheory.cond P (enclosesI (closedArc ∘ p r)))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ q, f (loopOf q) ∂(ProbabilityTheory.cond ν encloses))) := by
  rw [enclosure_exact]
  exact conditional_curves hB hg hg' h.closed random_root
    (hj.mono fun _ hq => loop_jordan hq) hl.coalesces hf

end Thesis.Rooted

end
end

-- Source: Stage8/Control.lean
/-! # Path estimates that prevent collapse to a nonsimple limit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

/-- Pointwise bounds are uniform over the chosen family of parametrized chords.
The endpoints are allowed to coalesce. -/
structure Control (S : Set Plane) : Prop where
  bounded : ∀ t, ∃ M : ℝ, ∀ p ∈ S, ‖p t‖ ≤ M
  modulus : Equicontinuous (fun p : S => (p.val : Time → ℂ))
  gap : ∀ t, ∃ d > 0, ∀ p ∈ S, d ≤ dist (p t) Complex.I
  separate : ∀ s t : Time, s < 1 → t < 1 → s ≠ t →
    ∃ d > 0, ∀ p ∈ S, d ≤ dist (p s) (p t)

variable {S : Set Plane}

theorem Control.compact (h : Control S) : IsCompact (closure S) := by
  have : T2Space (UniformOnFun Time ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun p : Plane => (p : Time → ℂ)) (𝔖 := {K : Set Time | IsCompact K})
    (fun _ hk => hk) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · exact fun K _ => h.modulus.equicontinuousOn K
  intro K hK t ht
  obtain ⟨M,hM⟩ := h.bounded t
  exact ⟨_,isCompact_closedBall (0:ℂ) M,fun p hp => mem_closedBall_zero_iff.mpr (hM p hp)⟩

theorem Control.avoids (h : Control S) {p : Plane} (hp : p ∈ closure S) (t : Time) :
    p t ≠ Complex.I := by
  obtain ⟨d,hd,hv⟩ := h.gap t
  have hc : IsClosed {q : Plane | d ≤ dist (q t) Complex.I} :=
    isClosed_le continuous_const (by fun_prop)
  exact dist_pos.mp (hd.trans_le (show d ≤ dist (p t) Complex.I from
    closure_minimal (fun _ hq => hv _ hq) hc hp))

theorem Control.simple (h : Control S) {p : Arc} (hp : p.val ∈ closure S) : SimpleArc p := by
  intro s hs t ht he
  by_contra hn
  obtain ⟨d,hd,hv⟩ := h.separate s t hs ht hn
  have hc : IsClosed {q : Plane | d ≤ dist (q s) (q t)} :=
    isClosed_le continuous_const (by fun_prop)
  exact dist_pos.mp (hd.trans_le (show d ≤ dist (p.val s) (p.val t) from
    closure_minimal (fun _ hq => hv _ hq) hc hp)) he

theorem arc_range {p : Plane} (hp : p ∈ closure (range (Subtype.val : Arc → Plane)))
    (ha : ∀ t, p t ≠ Complex.I) : p ∈ range (Subtype.val : Arc → Plane) := by
  have h₀ : IsClosed {q : Plane | (q 0).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h₁ : IsClosed {q : Plane | q 1 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h₂ (t : Time) : IsClosed {q : Plane | 0 ≤ (q t).im} :=
    isClosed_le continuous_const (by fun_prop)
  refine ⟨⟨p,closure_minimal ?_ h₀ hp,closure_minimal ?_ h₁ hp,
    fun t => ⟨closure_minimal ?_ (h₂ t) hp,ha t⟩⟩,rfl⟩
  · rintro _ ⟨q,rfl⟩; exact q.2.1
  · rintro _ ⟨q,rfl⟩; exact q.2.2.1
  rintro _ ⟨q,rfl⟩
  exact (q.2.2.2 _).1

theorem Control.compact_arcs (h : Control S) :
    ∃ K : Set Arc, IsCompact K ∧ (∀ p ∈ K, SimpleArc p) ∧ ∀ p : Arc, p.val ∈ S → p ∈ K := by
  let V := range (Subtype.val : Arc → Plane)
  let K := {p : Arc | p.val ∈ closure S}
  refine ⟨K,?_,fun p hp => h.simple hp,fun p hp => subset_closure hp⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' K = closure S ∩ closure V := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq,subset_closure (mem_range_self q)⟩
    rintro ⟨hp,hv⟩
    obtain ⟨q,rfl⟩ := arc_range hv (h.avoids hp)
    exact ⟨q,hp,rfl⟩
  rw [he]
  exact h.compact.inter_right isClosed_closure

end Thesis.Rooted

end
end

-- Source: Stage8/Compact.lean
/-! # Compactness of traces with positive lower radius bounds -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

def clear (d : ℝ) := {K : Trace | ∀ z ∈ hull K, d ≤ ‖z‖}

theorem clear_compact {d : ℝ} (hd : 0 < d) : IsCompact (clear d) := by
  let A := closedBall (0:ℂ) 1 ∩ {z : ℂ | d ≤ ‖z‖}
  have ha : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' clear d = {K : NonemptyCompacts ℂ | (K : Set ℂ) ⊆ A} := by
    ext K
    constructor
    · rintro ⟨L,hL,rfl⟩
      exact fun z hz => ⟨mem_closedBall_zero_iff.mpr (L.2.2 z hz),hL z hz⟩
    intro hK
    have hn : (0:ℂ) ∉ (K : Set ℂ) := fun h =>
      (show d ≤ ‖(0:ℂ)‖ from (hK h).2).not_gt (by simpa using hd)
    exact ⟨⟨K,hn,fun _ hz => mem_closedBall_zero_iff.mp (hK hz).1⟩,fun _ hz => (hK hz).2,rfl⟩
  rw [he]
  exact NonemptyCompacts.isCompact_subsets_of_isCompact ha

theorem radius_compact {d : ℝ} (hd : 0 < d) : IsCompact {K : Trace | d ≤ cr K} := by
  refine (clear_compact (show 0 < (d/4)^2 by positivity)).of_isClosed_subset
    (isClosed_le continuous_const cr_continuous) ?_
  intro K hK z hz
  have h : d ≤ 4 * √‖z‖ := (show d ≤ cr K from hK).trans (omitted_bound hz)
  exact (pow_le_pow_left₀ (by positivity) (show d/4 ≤ √‖z‖ by linarith) 2).trans_eq
    (sq_sqrt (norm_nonneg z))

theorem radius_pos (K : Trace) : 0 < cr K := by
  obtain ⟨d,hd,h⟩ := gap_at_origin K
  let a := min d 1
  have ha : 0 < a := lt_min hd one_pos
  have hb : Admissible K (fun z => (a:ℂ)*z) := by
    have small (z : ℂ) (hz : z ∈ disk) : ‖(a:ℂ)*z‖ < a := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
      exact mul_lt_of_lt_one_right ha (mem_ball_zero_iff.mp hz)
    refine ⟨by fun_prop, by simp, fun z hz =>
      mem_ball_zero_iff.mpr ((small z hz).trans_le (min_le_right _ _)),?_⟩
    intro z hz hm
    linarith [small z hz,h _ hm,show a ≤ d from min_le_left _ _]
  have hl := adm_le hb
  have he : HasDerivAt (fun z : ℂ => (a:ℂ)*z) ((a:ℂ)*1) 0 :=
    (hasDerivAt_id' (0:ℂ)).const_mul _
  rw [he.deriv,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ha] at hl
  exact ha.trans_le hl

end Thesis.Rooted

end
end

-- Source: Stage8/Tight.lean
/-! # Tightness of trace laws from convergence of their radii -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

def radii (ν : ProbabilityMeasure Trace) := ν.map cr

theorem small_tail (ρ : ProbabilityMeasure ℝ) (h : ∀ᵐ x ∂(ρ : Measure ℝ), 0 < x) :
    Tendsto (fun j => (ρ : Measure ℝ) (Iic (layer j))) atTop (𝓝 0) := by
  have hm : Antitone (fun j => Iic (layer j)) := by
    intro m n hmn
    exact Iic_subset_Iic.mpr (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast add_le_add_left hmn 1))
  have hz : (ρ : Measure ℝ) (⋂ j, Iic (layer j)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro x hx hp
    obtain ⟨j,hj⟩ := exists_ix x hp
    exact hj.not_ge (mem_iInter.mp hx j)
  rw [← hz]
  exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩

theorem radii_pos (ν : ProbabilityMeasure Trace) :
    ∀ᵐ x ∂(radii ν : Measure ℝ), 0 < x := by
  rw [radii,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff cr_continuous.measurable.aemeasurable measurableSet_Ioi).mpr
    (Eventually.of_forall radius_pos)

theorem small_uniform {μ : ℕ → ProbabilityMeasure Trace} {ρ : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun n => radii (μ n)) atTop (𝓝 ρ))
    (hp : ∀ᵐ y ∂(ρ : Measure ℝ), 0 < y) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ n, (radii (μ n) : Measure ℝ) (Iic d) ≤ ε := by
  obtain ⟨j,hj⟩ := ((small_tail ρ hp).eventually (gt_mem_nhds hε)).exists
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl
    (isClosed_Iic (a := layer j))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (he.trans_lt hj))
  have aux (m : ℕ) : ∃ d > (0:ℝ), d ≤ layer j ∧
      ∀ n < m, (radii (μ n) : Measure ℝ) (Iic d) ≤ ε := by
    induction m with
    | zero => exact ⟨_,layer_pos j,le_rfl,fun n hn => False.elim (Nat.not_lt_zero _ hn)⟩
    | succ m ih =>
      obtain ⟨d,hd,hd',hv⟩ := ih
      obtain ⟨k,hk⟩ := ((small_tail _ (radii_pos (μ m))).eventually (gt_mem_nhds hε)).exists
      refine ⟨min d (layer k),lt_min hd (layer_pos k),(min_le_left _ _).trans hd',?_⟩
      intro n hn
      rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl|hn'
      · exact (measure_mono (Iic_subset_Iic.mpr (min_le_right _ _))).trans hk.le
      exact (measure_mono (Iic_subset_Iic.mpr (min_le_left _ _))).trans (hv n hn')
  obtain ⟨d,hd,hd',hv⟩ := aux N
  refine ⟨d,hd,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact hv n hn
  exact (measure_mono (Iic_subset_Iic.mpr hd')).trans (hN n hn).le

theorem tight_traces {μ : ℕ → ProbabilityMeasure Trace} {ρ : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun n => radii (μ n)) atTop (𝓝 ρ))
    (hp : ∀ᵐ y ∂(ρ : Measure ℝ), 0 < y) :
    IsTightMeasureSet (range (fun n => (μ n : Measure Trace))) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨d,hd,hm⟩ := small_uniform hl hp hε
  refine ⟨_,radius_compact hd,?_⟩
  rintro _ ⟨n,rfl⟩
  specialize hm n
  rw [radii,ProbabilityMeasure.toMeasure_map,Measure.map_apply cr_continuous.measurable
    measurableSet_Iic] at hm
  exact (measure_mono fun K hK => (lt_of_not_ge (show ¬d ≤ cr K from hK)).le).trans hm

theorem extract_traces {μ : ℕ → ProbabilityMeasure Trace} {ρ : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun n => radii (μ n)) atTop (𝓝 ρ))
    (hp : ∀ᵐ y ∂(ρ : Measure ℝ), 0 < y) :
    ∃ ν : ProbabilityMeasure Trace, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have he : {x | ∃ m ∈ range μ, (m : Measure Trace) = x} =
        (range (fun n => (μ n : Measure Trace))) := by
      ext x
      simp
    rw [he]
    exact tight_traces hl hp
  obtain ⟨ν,_,h⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  exact ⟨ν,h⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Separator.lean
/-! # The compact trace retains the root, connectedness and separation -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {K : Trace} {U : Set ℂ}

theorem near_subset (hu : IsOpen U) (hk : hull K ⊆ U) :
    ∀ᶠ L in 𝓝 K, hull L ⊆ U :=
  ((NonemptyCompacts.isOpen_subsets_of_isOpen hu).preimage continuous_subtypeVal).mem_nhds hk

theorem near_meets (hu : IsOpen U) (hk : (hull K ∩ U).Nonempty) :
    ∀ᶠ L in 𝓝 K, (hull L ∩ U).Nonempty :=
  ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hu).preimage
    continuous_subtypeVal).mem_nhds hk

theorem connected_closed : IsClosed {K : Trace | IsConnected (hull K)} := by
  refine isClosed_iff_frequently.mpr fun K hK => ⟨K.1.nonempty,?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed K.1.isCompact.isClosed).mpr
  intro a b ha hb hab hd
  obtain ⟨u,v,hu,hv,hu',hv',hd'⟩ := normal_separation ha hb hd
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h.1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h.2
  have hu₀ := near_meets (K := K) hu ⟨y,hy,hu' ((hab hy).resolve_right hy')⟩
  have hv₀ := near_meets (K := K) hv ⟨x,hx,hv' ((hab hx).resolve_left hx')⟩
  have huv := near_subset (K := K) (hu.union hv) (hab.trans (union_subset_union hu' hv'))
  obtain ⟨L,hL,hl,hl',hl''⟩ := (hK.and_eventually (huv.and (hu₀.and hv₀))).exists
  obtain ⟨z,_,hz,hz'⟩ := (show IsConnected (hull L) from hL).2 u v hu hv hl hl' hl''
  exact disjoint_left.mp hd' hz hz'

/-- The component of the mark cannot reach the exterior of the closed disk. -/
def Separates (K : Trace) :=
  ∀ z ∈ connectedComponentIn (hull K)ᶜ (0:ℂ), ‖z‖ ≤ 1

theorem separates_closed : IsClosed {K | Separates K} := by
  refine isClosed_iff_frequently.mpr fun K hK z hz => ?_
  have h₀ : (0:ℂ) ∈ connectedComponentIn (hull K)ᶜ 0 := mem_connectedComponentIn K.2.1
  have ho : IsOpen (connectedComponentIn (hull K)ᶜ 0) :=
    K.1.isCompact.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨p,hp⟩ := (ho.isConnected_iff_isPathConnected.mp
    ⟨⟨0,h₀⟩,isPreconnected_connectedComponentIn⟩).joinedIn 0 h₀ z hz
  have he : hull K ⊆ (range p)ᶜ := by
    rintro _ hx ⟨t,rfl⟩
    exact connectedComponentIn_subset _ _ (hp t) hx
  obtain ⟨L,hL,hle⟩ := (hK.and_eventually
    (near_subset (isCompact_range p.continuous).isClosed.isOpen_compl he)).exists
  refine (show Separates L from hL) z ((isPreconnected_range p.continuous).subset_connectedComponentIn
    ⟨0,p.source⟩ ?_ ⟨1,p.target⟩)
  exact fun _ hx h => hle h hx

theorem winds_separates {l : Loop} (h : Winds l) : Separates l.trace := by
  intro z hz
  rw [← l.image] at hz
  have he : Lift (fun t => l.path t - 0) ↔ Lift (fun t => l.path t - z) := by
    refine isPreconnected_connectedComponentIn.induction₂
      (fun x y => Lift (fun t => l.path t - x) ↔ Lift (fun t => l.path t - y)) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (mem_connectedComponentIn (by rw [l.image]; exact l.trace.2.1)) hz
    exact fun _ hx => (lift_near l.continuous l.closed
      (connectedComponentIn_subset _ _ hx)).filter_mono nhdsWithin_le_nhds
  by_contra! hv
  apply h
  simpa only [sub_zero] using he.mpr (lift_far l.continuous l.closed (fun t =>
    lt_of_le_of_lt (l.trace.2.2 _ (show l.path t ∈ hull l.trace by
      rw [← l.image]; exact mem_range_self _)) hv))

def MarkedTrace (K : Trace) :=
  boundary 0 ∈ hull K ∧ IsConnected (hull K) ∧ Separates K

theorem marked_closed : IsClosed {K | MarkedTrace K} := by
  have he : IsClosed {K : Trace | boundary 0 ∈ hull K} :=
    NonemptyCompacts.isClosed_setOfPred_mem.preimage
      (continuous_const.prodMk continuous_subtypeVal)
  exact he.inter (connected_closed.inter separates_closed)

theorem marked_loop {l : Loop} (h : Winds l) (h₀ : boundary 0 ∈ hull l.trace) :
    MarkedTrace l.trace :=
  ⟨h₀,by rw [← l.image]; exact isConnected_range l.continuous,winds_separates h⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Law.lean
/-! # Conditioned chordal traces as random compact sets -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {l : Ω → Loop} {g r : ℝ} {c : ℝ → Ω → Loop}

def law (P : Measure Ω) (l : Ω → Loop) : Measure Trace :=
  (ProbabilityTheory.cond P (enclosesI l)).map (traces l)

theorem probability (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hr : 0 < r) (h : ChordSample P B g r l) : IsProbabilityMeasure (law P l) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have := cond_isProbabilityMeasure (h.probability hB hg hg' hr).2.ne'
  unfold law
  infer_instance

theorem law_radius (h : ChordSample P B g r l) :
    (law P l).map cr = enclosedLaw P l := by
  rw [law,Measure.map_map cr_continuous.measurable h.closed.1.random.trace,enclosedLaw]
  congr 1
  ext w
  simp [traces,factor_two]

theorem law_support (h : ChordSample P B g r l) : ∀ᵐ K ∂law P l, MarkedTrace K := by
  apply (ae_map_iff h.closed.1.random.trace.aemeasurable marked_closed.measurableSet).mpr
  have he := h.closed.2.filter_mono
    (cond_absolutelyContinuous (μ := P) (s := enclosesI l)).ae_le
  filter_upwards [ae_cond_mem h.event_meas,he] with w hw hw'
  rw [enclosure_event h.jordan] at hw
  apply marked_loop (show Winds (l w) from hw)
  rw [← (l w).image,hw']
  let a : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  refine ⟨a,?_⟩
  change joinPath _ r (2*(1/2)) = _
  norm_num [joinPath]

/-- Closed support conditions survive weak limits. -/
theorem support_limit {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} {s : Set X}
    (hs : IsClosed s) (hl : Tendsto μ atTop (𝓝 ν)) (hp : ∀ n, ∀ᵐ x ∂(μ n : Measure X), x ∈ s) :
    ∀ᵐ x ∂(ν : Measure X), x ∈ s := by
  have he : (fun n => (μ n : Measure X) sᶜ) = fun _ => (0:ℝ≥0∞) :=
    funext fun n => ae_iff.mp (hp n)
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hs.isOpen_compl
  rw [he,liminf_const] at h
  exact ae_iff.mpr (le_antisymm h bot_le)

def laws (P : Measure Ω) (c : ℝ → Ω → Loop) (u : ℕ → ℝ)
    (p : ∀ n, IsProbabilityMeasure (law P (c (u n)))) (n : ℕ) : ProbabilityMeasure Trace :=
  ⟨_,p n⟩

theorem laws_radii {ρ : ProbabilityMeasure ℝ} {u : ℕ → ℝ}
    (h : Chords P B g c) (hu : ∀ n, u n ∈ Ioc (0:ℝ) 1) (hz : Tendsto u atTop (𝓝[>] 0))
    (hp : ∀ n, IsProbabilityMeasure (law P (c (u n))))
    (hl : Weak (fun r => enclosedLaw P (c r)) (ρ : Measure ℝ)) :
    Tendsto (fun n => radii (laws P c u hp n)) atTop (𝓝 ρ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply ((hl f f.continuous.continuousOn).comp hz).congr'
  filter_upwards with n
  rw [radii,ProbabilityMeasure.toMeasure_map,laws,ProbabilityMeasure.coe_mk,
    law_radius (h _ (hu n))]
  rfl

end Thesis.Rooted

end
end

-- Source: Stage8/Cluster.lean
/-! # Geometric limits along arbitrary sequences of separations -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g : ℝ} {c : ℝ → Ω → Loop} {u : ℕ → ℝ} {ν : ProbabilityMeasure Trace}

/-- Weak convergence on marked compact traces with their Hausdorff metric. -/
def Along (P : Measure Ω) (c : ℝ → Ω → Loop) (u : ℕ → ℝ) (ν : ProbabilityMeasure Trace) :=
  ∃ hp : ∀ n, IsProbabilityMeasure (law P (c (u n))), Tendsto (laws P c u hp) atTop (𝓝 ν)

theorem Along.support (hl : Along P c u ν) (h : Chords P B g c)
    (hu : ∀ n, u n ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ K ∂(ν : Measure Trace), MarkedTrace K := by
  obtain ⟨_,hv⟩ := hl
  exact support_limit marked_closed hv (fun n => law_support (h _ (hu n)))

theorem Along.radii_eq (hl : Along P c u ν) (h : Chords P B g c)
    (hu : ∀ n, u n ∈ Ioc (0:ℝ) 1) (hz : Tendsto u atTop (𝓝[>] 0))
    {ρ : ProbabilityMeasure ℝ} (hw : Weak (fun r => enclosedLaw P (c r)) (ρ : Measure ℝ)) :
    radii ν = ρ := by
  obtain ⟨hp,hv⟩ := hl
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hv cr_continuous)
    (laws_radii h hu hz hp hw)

theorem clusters (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : Chords P B g c) (hu : ∀ n, u n ∈ Ioc (0:ℝ) 1) (hz : Tendsto u atTop (𝓝[>] 0)) :
    ∃ ν : ProbabilityMeasure Trace, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Along P c (u ∘ φ) ν := by
  obtain ⟨ρ,⟨hp,hs,hw,_⟩,_⟩ := h.limit hB hg hg'
  have hm (n) := probability hB hg hg' (hu n).1 (h _ (hu n))
  have ht := laws_radii h hu hz hm (ρ := ⟨ρ,hp⟩) hw
  obtain ⟨m,φ,hφ,hv⟩ := extract_traces ht (hs.mono fun _ hx => hx.1)
  exact ⟨m,φ,hφ,fun n => hm (φ n),hv⟩

def Moments (κ : ℝ) (ν : Measure Trace) := ∀ α : ℝ,
    (∫⁻ K, ENNReal.ofReal ((Rad K / 2) ^ (2 * delta (√κ) α - 2)) ∂ν) =
      if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
        ENNReal.ofReal (Real.Gamma (2*α/√κ-1) * Real.Gamma (8/κ+1-2*α/√κ) /
          Real.Gamma (8/κ-1))
      else ∞

theorem Along.moments (hl : Along P c u ν) (hB : IsBrownianReal B P)
    {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) (h : Chords P B (√κ) c)
    (hu : ∀ n, u n ∈ Ioc (0:ℝ) 1) (hz : Tendsto u atTop (𝓝[>] 0)) :
    Moments κ (ν : Measure Trace) := by
  obtain ⟨ρ,⟨hp,_,hw,hm⟩,_⟩ := h.limit hB (sqrt_pos_of_pos hk) (by nlinarith [sq_sqrt hk.le])
  have he : (ν : Measure Trace).map cr = ρ :=
    congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ))
      (hl.radii_eq h hu hz (ρ := ⟨ρ,hp⟩) hw)
  intro α
  specialize hm α
  rw [← he,lintegral_map' (by fun_prop) cr_continuous.measurable.aemeasurable,sq_sqrt hk.le] at hm
  simpa only [factor_two,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hm

/-- Every sequence approaching zero has a subsequential law of connected,
rooted, separating compact sets satisfying the thesis moment formula. -/
theorem marked_limit (hB : IsBrownianReal B P) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4) :
    ∃ c, Chords P B (√κ) c ∧ ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioc (0:ℝ) 1) →
      Tendsto u atTop (𝓝[>] 0) → ∃ ν : ProbabilityMeasure Trace, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Along P c (u ∘ φ) ν ∧ (∀ᵐ K ∂(ν : Measure Trace), MarkedTrace K) ∧
        Moments κ (ν : Measure Trace) := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨c,h⟩ := chords hB hg hg'
  refine ⟨c,h,fun u hu hz => ?_⟩
  obtain ⟨ν,φ,hφ,hl⟩ := clusters hB hg hg' h hu hz
  exact ⟨ν,φ,hφ,hl,hl.support h (fun n => hu _),
    hl.moments hB hk hk' h (fun n => hu _) (hz.comp hφ.tendsto_atTop)⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Selection.lean
/-! # Extraction of a simple rooted law by compact containment -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

variable {μ : ℕ → ProbabilityMeasure Arc} {ν : ProbabilityMeasure Arc}

/-- For arbitrarily high probability, one common family controls the full sequence. -/
def Controlled (μ : ℕ → ProbabilityMeasure Arc) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set Plane, Control S ∧
    ∀ n, (μ n : Measure Arc) {p | p.val ∉ S} ≤ ε

theorem Controlled.compacts (h : Controlled μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Arc, IsCompact K ∧ (∀ p ∈ K, SimpleArc p) ∧
      ∀ n, (μ n : Measure Arc) Kᶜ ≤ ε := by
  obtain ⟨S,hs,hb⟩ := h ε hε
  obtain ⟨K,hK,hj,hv⟩ := hs.compact_arcs
  exact ⟨K,hK,hj,fun n => (measure_mono (show Kᶜ ⊆ {p : Arc | p.val ∉ S} from fun p hp hq => hp (hv p hq))).trans (hb n)⟩

theorem Controlled.extract (h : Controlled μ) :
    ∃ ν : ProbabilityMeasure Arc, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    obtain ⟨K,hK,_,hb⟩ := h.compacts hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact hb n
  obtain ⟨m,_,hm⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  exact ⟨m,hm⟩

theorem Controlled.simple (h : Controlled μ) {φ : ℕ → ℕ}
    (hl : Tendsto (μ ∘ φ) atTop (𝓝 ν)) : ∀ᵐ p ∂(ν : Measure Arc), SimpleArc p := by
  apply ae_iff.mpr
  by_contra hn
  obtain ⟨ε,hε,hv⟩ := exists_between (pos_of_ne_zero hn)
  obtain ⟨K,hK,hj,hb⟩ := h.compacts hε
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hK.isClosed.isOpen_compl
  apply hv.not_ge
  exact (measure_mono (show {p | ¬SimpleArc p} ⊆ Kᶜ from fun p hp hk => hp (hj p hk))).trans
    (ht.trans (liminf_le_of_frequently_le (Frequently.of_forall fun n => hb (φ n))))

theorem start_cont : Continuous (fun p : Arc => p.val 0) :=
  continuous_subtypeVal.eval continuous_const

theorem limit_at_root {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hs : ∀ n, ∀ᵐ p ∂(μ n : Measure Arc), p.val 0 = (u n:ℂ))
    (hl : Tendsto μ atTop (𝓝 ν)) : ∀ᵐ p ∂(ν : Measure Arc), p.val 0 = 0 := by
  have he (j : ℕ) : ∀ᵐ p ∂(ν : Measure Arc), ‖p.val 0‖ ≤ layer j := by
    let G := {p : Arc | layer j < ‖p.val 0‖}
    have ho : IsOpen G := isOpen_lt continuous_const start_cont.norm
    have hv := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl ho
    have hz : (fun n => (μ n : Measure Arc) G) =ᶠ[atTop] fun _ => (0:ℝ≥0∞) := by
      have hc : Tendsto (fun n => ‖(u n:ℂ)‖) atTop (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hu).norm
      filter_upwards [hc.eventually (gt_mem_nhds (layer_pos j))] with n hn
      refine measure_mono_null ?_ (ae_iff.mp (hs n))
      intro p hp hh
      exact hn.not_ge (hh ▸ (show layer j < ‖p.val 0‖ from hp).le)
    rw [liminf_congr hz,liminf_const] at hv
    apply ae_iff.mpr
    simpa only [not_le] using (le_antisymm hv bot_le)
  filter_upwards [ae_all_iff.mpr he] with p hp
  by_contra hn
  obtain ⟨j,hj⟩ := exists_ix _ (norm_pos_iff.mpr hn)
  exact hj.not_ge (hp j)

end Thesis.Rooted

end
end

-- Source: Stage8/Measure.lean
/-! # The finite outer cutoff measure on planar loops rooted at zero -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {ν : ProbabilityMeasure Arc} {M : ℝ}

theorem root_embedding : MeasurableEmbedding (Subtype.val : Root → Arc) :=
  MeasurableEmbedding.subtypeVal (isClosed_eq start_cont continuous_const).measurableSet

def rooted (ν : ProbabilityMeasure Arc) : Measure Root :=
  (ν : Measure Arc).comap Subtype.val

theorem rooted_map (h : ∀ᵐ p ∂(ν : Measure Arc), p.val 0 = 0) :
    (rooted ν).map Subtype.val = (ν : Measure Arc) := by
  rw [rooted,root_embedding.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem (h.mono fun p hp => ⟨⟨p,hp⟩,rfl⟩)

theorem rooted_prob (h : ∀ᵐ p ∂(ν : Measure Arc), p.val 0 = 0) :
    IsProbabilityMeasure (rooted ν) := by
  rw [← Measure.isProbabilityMeasure_map_iff root_embedding.measurable.aemeasurable,rooted_map h]
  infer_instance

def cutoff (M : ℝ) (ν : ProbabilityMeasure Arc) : Measure Root :=
  ENNReal.ofReal M • rooted ν

theorem cutoff_total (M : ℝ) (h : ∀ᵐ p ∂(ν : Measure Arc), p.val 0 = 0) :
    cutoff M ν univ = ENNReal.ofReal M := by
  have := rooted_prob h
  simp [cutoff]

theorem cutoff_finite (M : ℝ) (h : ∀ᵐ p ∂(ν : Measure Arc), p.val 0 = 0) :
    IsFiniteMeasure (cutoff M ν) :=
  ⟨by rw [cutoff_total M h]; exact ENNReal.ofReal_lt_top⟩

theorem cutoff_simple (M : ℝ) (h : ∀ᵐ p ∂(ν : Measure Arc), p.val 0 = 0)
    (hj : ∀ᵐ p ∂(ν : Measure Arc), SimpleArc p) :
    ∀ᵐ q ∂cutoff M ν, SimpleRoot q := by
  rw [← rooted_map h,root_embedding.ae_map_iff] at hj
  rw [ae_iff,cutoff,smul_apply,smul_eq_mul,show rooted ν {q | ¬SimpleRoot q} = 0
    from ae_iff.mp hj,mul_zero]

theorem cutoff_integral (hM : 0 ≤ M) (h : ∀ᵐ p ∂(ν : Measure Arc), p.val 0 = 0)
    {f : Arc → ℝ} (hf : Continuous f) :
    (∫ q, f q.val ∂cutoff M ν) = M * ∫ p, f p ∂(ν : Measure Arc) := by
  rw [cutoff,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hM,
    ← integral_map root_embedding.measurable.aemeasurable hf.measurable.aestronglyMeasurable,
    rooted_map h]

end Thesis.Rooted

end
end

-- Source: Stage8/Weight.lean
/-! # Unconditioned cutoff mass and tests of reparametrized chords -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r : ℝ} {a q : Ω → Arc}

theorem PlanarChord.outer_meas (h : PlanarChord P B g r a) : MeasurableSet (outer a) :=
  (reaches_open _).measurableSet.preimage h.measurable

theorem PlanarChord.subset (h : PlanarChord P B g r a) :
    enclosesI (closedArc ∘ a) ⊆ outer a := by
  rw [outer_eq,enclosure_event h.closed.jordan]
  exact fun _ hw => Winds.large hw

theorem PlanarChord.outer_pos (h : PlanarChord P B g r a) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) : 0 < P (outer a) :=
  (h.closed.probability hB hg hg' hr).2.trans_le (measure_mono h.subset)

def weight (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (r : ℝ) :=
  r ^ (-shape g) * P.real (outer (p r))

/-- A scalar Cauchy condition on finite chordal experiments, without a limiting measure. -/
def Stable (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) := ∀ f, ArcTest f →
  Cauchy (Filter.map (weightedTest g P p f) (𝓝[>] (0:ℝ)))

theorem Stable.total (h : Stable g P p) :
    ∃ M, Tendsto (weight g P p) (𝓝[>] (0:ℝ)) (𝓝 M) := by
  have hf : ArcTest (fun _ => 1) :=
    ⟨continuous_const,⟨1,fun _ => by simp⟩,fun _ _ _ => rfl⟩
  obtain ⟨M,hM⟩ := cauchy_map_iff_exists_tendsto.mp (h _ hf)
  refine ⟨M,hM.congr' (Eventually.of_forall fun r => ?_)⟩
  simp [weightedTest,weight]

theorem weight_lower (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) {M : ℝ} (hl : Tendsto (weight g P p) (𝓝[>] 0) (𝓝 M)) :
    0 < massConstant (shape g) ∧ massConstant (shape g) ≤ M := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs : 0 < shape g := by linarith [shape_gt hg hg']
  constructor
  · exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  refine le_of_tendsto_of_tendsto (h.closed.mass hB hg hg') hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr'
  exact mul_le_mul_of_nonneg_left (measureReal_mono (h _ ⟨hr,hr'⟩).subset)
    (Real.rpow_nonneg (le_of_lt hr) _)

def sampleLaw (P : Measure Ω) (a q : Ω → Arc) :=
  (ProbabilityTheory.cond P (outer a)).map q

theorem sample_prob [IsFiniteMeasure P] (hp : 0 < P (outer a)) (q : Ω → Arc) :
    IsProbabilityMeasure (sampleLaw P a q) := by
  have := cond_isProbabilityMeasure hp.ne'
  unfold sampleLaw
  infer_instance

theorem weight_times [IsFiniteMeasure P] (hp : 0 < P (outer (p r)))
    (hm : Measurable q) (he : ∀ᵐ w ∂P, SameArc (p r w) (q w)) {f : Arc → ℝ} (hf : ArcTest f) :
    weightedTest g P p f r = weight g P p r * (∫ x, f x ∂sampleLaw P (p r) q) := by
  have h₀ := ENNReal.toReal_pos hp.ne' (measure_ne_top P _)
  rw [sampleLaw,integral_map hm.aemeasurable hf.1.measurable.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    weight,measureReal_def,mul_assoc,← mul_assoc (P (outer (p r))).toReal,_root_.mul_inv_cancel₀ h₀.ne',one_mul,weightedTest]
  exact congrArg _ (integral_congr_ae ((he.filter_mono Measure.absolutelyContinuous_restrict.ae_le).mono
    fun _ hv => hf.2.2 _ _ hv))

end Thesis.Rooted

end
end

-- Source: Stage8/Construct.lean
/-! # Construction of the rooted measure from estimates on the approximating arcs -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g : ℝ} {u : ℕ → ℝ} {q : ℕ → Ω → Arc}

/-- These bounds are needed only along one sequence. Each sample may be
reparametrized before checking them. The event conditions only on outer size. -/
structure Estimates (P : Measure Ω) (p : ℝ → Ω → Arc) (u : ℕ → ℝ) (q : ℕ → Ω → Arc) : Prop where
  range : ∀ n, u n ∈ Ioc (0:ℝ) 1
  zero : Tendsto u atTop (𝓝[>] 0)
  measurable : ∀ n, Measurable (q n)
  change : ∀ n, ∀ᵐ w ∂P, SameArc (p (u n) w) (q n w)
  bounds : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set Plane, Control S ∧
    ∀ n, sampleLaw P (p (u n)) (q n) {a | a.val ∉ S} ≤ ε

theorem Estimates.select (e : Estimates P p u q)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∃ (μ : ℕ → ProbabilityMeasure Arc) (ν : ProbabilityMeasure Arc) (φ : ℕ → ℕ),
      (∀ n, (μ n : Measure Arc) = sampleLaw P (p (u n)) (q n)) ∧ StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧ (∀ᵐ a ∂(ν : Measure Arc), a.val 0 = 0) ∧
      ∀ᵐ a ∂(ν : Measure Arc), SimpleArc a := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let μ : ℕ → ProbabilityMeasure Arc := fun n =>
    ⟨_,sample_prob ((h _ (e.range n)).outer_pos hB hg hg' (e.range n).1) (q n)⟩
  have hb : Controlled μ := e.bounds
  obtain ⟨ν,φ,hφ,ht⟩ := hb.extract
  refine ⟨μ,ν,φ,fun _ => rfl,hφ,ht,?_,hb.simple ht⟩
  apply limit_at_root ((tendsto_nhdsWithin_iff.mp e.zero).1.comp hφ.tendsto_atTop) _ ht
  intro n
  let m := φ n
  apply (ae_map_iff (e.measurable m).aemeasurable
    (isClosed_eq start_cont continuous_const).measurableSet).mpr
  exact ((e.change m).filter_mono cond_absolutelyContinuous.ae_le).mono fun w hw =>
    (same_start hw).symm.trans ((h _ (e.range m)).start w)

theorem Estimates.subsequence (e : Estimates P p u q)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    {M : ℝ} (hl : Tendsto (weight g P p) (𝓝[>] 0) (𝓝 M)) :
    ∃ (m : Measure Root) (φ : ℕ → ℕ), IsFiniteMeasure m ∧ m univ = ENNReal.ofReal M ∧
      (∀ᵐ a ∂m, SimpleRoot a) ∧ StrictMono φ ∧ ∀ f, ArcTest f →
        Tendsto (weightedTest g P p f ∘ (u ∘ φ)) atTop (𝓝 (∫ a, f a.val ∂m)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨μ,ν,φ,hm,hφ,hν,hr,hj⟩ := e.select hB hg hg' h
  have hM := weight_lower hB hg hg' h hl
  refine ⟨cutoff M ν,φ,cutoff_finite M hr,cutoff_total M hr,cutoff_simple M hr hj,hφ,?_⟩
  intro f hf
  obtain ⟨C,hC⟩ := hf.2.1
  have hi := ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le C hf.1 hC hν
  rw [cutoff_integral (hM.1.le.trans hM.2) hr hf.1]
  apply (((hl.comp e.zero).comp hφ.tendsto_atTop).mul hi).congr'
  filter_upwards with n
  simp only [Function.comp_apply,hm]
  exact (weight_times ((h _ (e.range _)).outer_pos hB hg hg' (e.range _).1)
    (e.measurable _) (e.change _) hf).symm

/-- No candidate limiting law is supplied. Stability identifies the limits of
all tests with the single law obtained by extraction. -/
theorem construct (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (e : Estimates P p u q) (hs : Stable g P p) :
    ∃ m : Measure Root, IsFiniteMeasure m ∧ (∀ᵐ a ∂m, SimpleRoot a) ∧ Endpoint g P p m ∧
      0 < m univ := by
  obtain ⟨M,hM⟩ := hs.total
  obtain ⟨m,φ,hf,he,hj,hφ,ht⟩ := e.subsequence hB hg hg' h hM
  have hp := weight_lower hB hg hg' h hM
  refine ⟨m,hf,hj,?_,by rw [he]; exact ENNReal.ofReal_pos.mpr (hp.1.trans_le hp.2)⟩
  intro f hv
  obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp (hs f hv)
  have hi := tendsto_nhds_unique (hx.comp (e.zero.comp hφ.tendsto_atTop)) (ht f hv)
  rwa [← hi]

end Thesis.Rooted

end
end

-- Source: Stage8/Scaling.lean
/-! # Exact dilation of the chordal experiments and their radial tails -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g r a b : ℝ}

def size (p : Arc) := ‖p.val‖
def above (s : ℝ) := {q : Root | s < size q.val}
def beyond (s : ℝ) (a : Ω → Arc) := {w | s < size (a w)}
def scaleTest (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (s : ℝ) (f : Arc → ℝ) (r : ℝ) :=
  r ^ (-shape g) * ∫ w in beyond s (p r), f (p r w) ∂P

theorem size_cont : Continuous size := continuous_subtypeVal.norm
theorem above_open (s : ℝ) : IsOpen (above s) :=
  isOpen_lt continuous_const (size_cont.comp continuous_subtypeVal)

theorem size_iff {q : Arc} : a < size q ↔ Reaches a q := by
  rw [size,← not_le,q.val.norm_le_of_nonempty]
  simp only [not_forall,not_le,Reaches]

theorem same_size {q v : Arc} (he : SameArc q v) : size q = size v :=
  le_antisymm (le_of_not_gt fun h =>
    (lt_irrefl _) (size_iff.mpr ((same_reaches he _).mp (size_iff.mp h))))
    (le_of_not_gt fun h =>
      (lt_irrefl _) (size_iff.mpr ((same_reaches he _).mpr (size_iff.mp h))))

omit [MeasurableSpace Ω] in
theorem beyond_half (a : Ω → Arc) : beyond (1/2) a = outer a := Set.ext fun _ => size_iff

theorem half_test (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (f : Arc → ℝ) :
    scaleTest g P p (1/2) f = weightedTest g P p f := by
  funext r
  rw [scaleTest,beyond_half,weightedTest]

theorem plane_point {d : ℝ → ℝ} (hd : Simple d) (hr : 0 < r) (t : Time) :
    original (chord d r t) =
      if t.val < 1 then (r:ℂ)/(1-trace d (toTime t.val)) else 0 := by
  rcases t.2.2.eq_or_lt with h|h
  · have ht : t = 1 := Subtype.ext h
    rw [ht,chord_end,unpin_boundary]
    simp
  rw [chord,joinPath,ite_eq_left h,ite_eq_left h]
  rcases t.2.1.eq_or_lt with h₀|h₀
  · rw [← h₀,show toTime 0 = 0 by simp [toTime],pin_start hd hr,hd.toGenerated.zero,
      unpin_boundary,sub_zero,div_one]
  have ht : 0 < toTime t.val := div_pos (lt_max_of_lt_right h₀) (sub_pos.mpr h)
  have hm := pin_disk hd hr ht
  have hv : (original (pinned d r (toTime t.val)) - r)/original (pinned d r (toTime t.val)) =
      trace d (toTime t.val) := (move_eq hm r).trans ((movement hr).right (hd.interior _ ht))
  have ho : original (pinned d r (toTime t.val)) ≠ 0 := by
    intro he
    simpa [he] using original_pos hm
  have hn : 1 - trace d (toTime t.val) ≠ 0 := by
    intro he
    have hp := hd.interior _ ht
    change 0 < (trace d (toTime t.val)).im at hp
    rw [← sub_eq_zero.mp he,Complex.one_im] at hp
    exact hp.false
  rw [eq_div_iff hn]
  linear_combination (div_eq_iff ho).mp hv

theorem dilate (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (hr : r ∈ Ioc (0:ℝ) 1) (ha : 0 < a) (har : a*r ≤ 1) :
    ∀ᵐ w ∂P, (p (a*r) w).val = (a:ℂ) • (p r w).val := by
  filter_upwards [simple_ae hB hg hg',(h _ hr).formula,
    (h _ ⟨mul_pos ha hr.1,har⟩).formula] with w hw hr' ht
  ext t
  change (p _ w).val t = (a:ℂ)*(p r w).val t
  rw [ht,hr',plane_point hw (mul_pos ha hr.1),plane_point hw hr.1,Complex.ofReal_mul]
  split <;> ring

theorem size_mul {v w : Arc} (ha : 0 < a) (he : v.val = (a:ℂ) • w.val) :
    size v = a * size w := by
  rw [size,size,he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]

theorem div_right_zero (ha : 0 < a) :
    Tendsto (fun r => r/a) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin (fun _ hr => div_pos hr ha)⟩
  simpa using ((continuous_id.div_const a).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

end Thesis.Rooted

end
end

-- Source: Stage8/Tail.lean
/-! # Scaling of the mass at every positive outer radius -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b : ℝ} {m : Measure Root}

def AtCut (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (s : ℝ) (m : Measure Root) :=
  ∀ f, ArcTest f → Tendsto (scaleTest g P p s f) (𝓝[>] (0:ℝ)) (𝓝 (∫ q, f q.val ∂m))

theorem half_cut : AtCut g P p (1/2) m ↔ Endpoint g P p m := by
  simp only [AtCut,Endpoint,half_test]

def tail (g M s : ℝ) := (2*s) ^ (-shape g) * M

theorem tail_half (g M : ℝ) : tail g M (1/2) = M := by
  simp [tail]

theorem tail_continuous {s : ℝ} (hs : 0 < s) (g M : ℝ) :
    ContinuousAt (tail g M) s :=
  ((continuousAt_const.mul continuousAt_id).rpow_const
    (Or.inl (show 2*s ≠ 0 by positivity))).mul_const _

theorem one_test : ArcTest (fun _ => 1) :=
  ⟨continuous_const,⟨1,fun _ => by simp⟩,fun _ _ _ => rfl⟩

theorem Endpoint.total (h : Endpoint g P p m) :
    Tendsto (weight g P p) (𝓝[>] (0:ℝ)) (𝓝 (m.real univ)) := by
  have ht := h _ one_test
  rw [integral_const,smul_eq_mul,mul_one] at ht
  exact ht.congr' (Eventually.of_forall fun r => by simp [weightedTest,weight])

theorem scale_ae (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᵐ w ∂P, (p r w).val = (a:ℂ) • (p (r/a) w).val := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ha),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with r hr hu hr'
  have he := dilate hB hg hg' h (r := r/a)
    ⟨div_pos hr ha,(div_le_one ha).mpr hu⟩ ha (by rwa [mul_div_cancel₀ _ ha.ne'])
  rwa [mul_div_cancel₀ _ ha.ne'] at he

theorem reach_scaled {x y : Arc} (ha : 0 < a) (hs : x.val = (a:ℂ) • y.val) :
    b < size x ↔ b/a < size y := by
  rw [size_mul ha hs,div_lt_iff₀ ha,mul_comm]

theorem Endpoint.tail_limit (hl : Endpoint g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (ha : 0 < a) :
    Tendsto (fun r => r ^ (-shape g) * P.real (beyond a (p r))) (𝓝[>] (0:ℝ))
      (𝓝 (tail g (m.real univ) a)) := by
  have ha' : 0 < 2*a := by positivity
  apply ((hl.total.comp (div_right_zero ha')).const_mul ((2*a) ^ (-shape g))).congr'
  filter_upwards [scale_ae hB hg hg' h ha',self_mem_nhdsWithin] with r hr hr'
  have he : beyond a (p r) =ᵐ[P] outer (p (r/(2*a))) := by
    rw [← beyond_half]
    filter_upwards [hr] with w hw
    exact (reach_scaled (b := a) ha' hw).trans (by rw [show a/(2*a) = 1/2 by field_simp]; rfl)
  rw [Function.comp_apply,weight,measureReal_def,measureReal_def,measure_congr he,
    ← mul_assoc,← Real.mul_rpow ha'.le (div_pos (show 0 < r from hr') ha').le,
    mul_div_cancel₀ _ ha'.ne']

end Thesis.Rooted

end
end

-- Source: Stage8/Ramp.lean
/-! # Continuous radial cutoffs on the space of planar arcs -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {a b : ℝ} {f : Arc → ℝ}

def ramp (a b : ℝ) (p : Arc) := min 1 (max 0 ((size p - a) / (b-a)))

theorem ramp_unit (a b : ℝ) (p : Arc) : ramp a b p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_zero (hab : a < b) {p : Arc} (hp : size p ≤ a) : ramp a b p = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
    (sub_nonneg.mpr hab.le)),min_eq_right zero_le_one]

theorem ramp_one (hab : a < b) {p : Arc} (hp : b ≤ size p) : ramp a b p = 1 := by
  have he : 1 ≤ (size p - a) / (b-a) :=
    (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  exact min_eq_left (le_max_of_le_right he)

theorem ramp_test (a b : ℝ) : ArcTest (ramp a b) := by
  refine ⟨continuous_const.min (continuous_const.max
    ((size_cont.sub continuous_const).div_const _)),⟨1,fun p => ?_⟩,fun p q h => ?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (ramp_unit a b p).1]
    exact (ramp_unit a b p).2
  simp only [ramp,same_size h]

theorem ArcTest.cut (hf : ArcTest f) (a b : ℝ) :
    ArcTest (fun p => ramp a b p * f p) := by
  obtain ⟨C,hC⟩ := hf.2.1
  refine ⟨(ramp_test a b).1.mul hf.1,⟨C,fun p => ?_⟩,fun p q he => ?_⟩
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (ramp_unit a b p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_unit a b p).2).trans (hC p)
  simp only [(ramp_test a b).2.2 _ _ he,hf.2.2 _ _ he]

theorem ArcTest.integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hf : ArcTest f) {x : X → Arc} (hx : Measurable x) :
    Integrable (fun w => f (x w)) μ := by
  obtain ⟨C,hC⟩ := hf.2.1
  exact (integrable_const C).mono' (hf.1.measurable.comp hx).aestronglyMeasurable
    (Eventually.of_forall fun _ => hC _)

theorem bracket {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {x : X → Arc} (hx : Measurable x) (hab : a < b) :
    μ.real {w | b ≤ size (x w)} ≤ (∫ w, ramp a b (x w) ∂μ) ∧
      (∫ w, ramp a b (x w) ∂μ) ≤ μ.real {w | a < size (x w)} := by
  have H (s : Set X) (hs : MeasurableSet s) :
      (∫ w, s.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real s := by
    simp [integral_indicator hs]
  have hm := size_cont.measurable.comp hx
  have hl : MeasurableSet {w | b ≤ size (x w)} := measurableSet_le measurable_const hm
  have hu : MeasurableSet {w | a < size (x w)} := measurableSet_lt measurable_const hm
  rw [← H _ hl,← H _ hu]
  constructor
  · apply integral_mono ((integrable_const _).indicator hl) ((ramp_test _ _).integrable hx)
    intro w
    dsimp only
    by_cases h : b ≤ size (x w)
    · rw [indicator_of_mem h,ramp_one hab h]
    exact (indicator_of_notMem h _).le.trans (ramp_unit _ _ _).1
  apply integral_mono ((ramp_test _ _).integrable hx) ((integrable_const _).indicator hu)
  intro w
  dsimp only
  by_cases h : a < size (x w)
  · rw [indicator_of_mem h]
    exact (ramp_unit _ _ _).2
  rw [indicator_of_notMem h,ramp_zero hab (le_of_not_gt h)]

end Thesis.Rooted

end
end

-- Source: Stage8/Radial.lean
/-! # Exact outer-radius distribution and absence of atoms -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

def Radial (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (M : ℝ) :=
  ∀ s > 0, Tendsto (fun r => r ^ (-shape g) * P.real (beyond s (p r))) (𝓝[>] (0:ℝ))
    (𝓝 (tail g M s))

theorem Endpoint.radial (hl : Endpoint g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    Radial g P p (m.real univ) := fun _ hs => hl.tail_limit hB hg hg' h hs

theorem beyond_meas {x : Ω → Arc} (hx : Measurable x) (b : ℝ) :
    MeasurableSet (beyond b x) := measurableSet_lt measurable_const (size_cont.measurable.comp hx)

theorem between_tails [IsFiniteMeasure P] {x : Ω → Arc} (hx : Measurable x)
    (hs : s ≤ a) (hab : a < b) :
    P.real (beyond b x) ≤ (∫ w in beyond s x, ramp a b (x w) ∂P) ∧
    (∫ w in beyond s x, ramp a b (x w) ∂P) ≤ P.real (beyond a x) := by
  have hv := bracket (P.restrict (beyond s x)) hx hab
  rw [measureReal_restrict_apply' (beyond_meas hx s),
    measureReal_restrict_apply' (beyond_meas hx s)] at hv
  exact ⟨(measureReal_mono (show beyond b x ⊆ {w | b ≤ size (x w)} ∩ beyond s x from
    fun w hw => ⟨(show b < size (x w) from hw).le,(hs.trans_lt hab).trans hw⟩)).trans hv.1,
    hv.2.trans (measureReal_mono inter_subset_left)⟩

theorem AtCut.bounds [IsFiniteMeasure P] (hl : AtCut g P p s m) (h : PlanarChords P B g p)
    (ht : Radial g P p M) (hs : s ≤ a) (ha : 0 < a) (hab : a < b) :
    tail g M b ≤ (∫ q, ramp a b q.val ∂m) ∧ (∫ q, ramp a b q.val ∂m) ≤ tail g M a := by
  have hv := hl _ (ramp_test a b)
  constructor
  · refine le_of_tendsto_of_tendsto (ht b (ha.trans hab)) hv ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
      with r hr hr'
    exact mul_le_mul_of_nonneg_left (between_tails (P := P) (h _ ⟨hr,hr'⟩).measurable hs hab).1
      (Real.rpow_nonneg (le_of_lt hr) _)
  refine le_of_tendsto_of_tendsto hv (ht a ha) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr'
  exact mul_le_mul_of_nonneg_left (between_tails (P := P) (h _ ⟨hr,hr'⟩).measurable hs hab).2
    (Real.rpow_nonneg (le_of_lt hr) _)

theorem AtCut.tail_ge [IsFiniteMeasure P] [IsFiniteMeasure m] (hl : AtCut g P p s m)
    (h : PlanarChords P B g p) (ht : Radial g P p M) (hs : s ≤ a) (ha : 0 < a) :
    tail g M a ≤ m.real (above a) := by
  apply le_of_tendsto ((tail_continuous ha g M).continuousWithinAt (s := Ioi a)).tendsto
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (hl.bounds h ht hs ha hb).1.trans (bracket m root_embedding.measurable hb).2

theorem AtCut.tail_eq [IsFiniteMeasure P] [IsFiniteMeasure m] (hl : AtCut g P p s m)
    (h : PlanarChords P B g p) (ht : Radial g P p M) (hs : 0 < s) (hb : s < b) :
    m.real (above b) = tail g M b ∧ m.real {q | b ≤ size q.val} = tail g M b := by
  have hp := hs.trans hb
  have hv : m.real {q | b ≤ size q.val} ≤ tail g M b := by
    apply ge_of_tendsto ((tail_continuous hp g M).continuousWithinAt (s := Iio b)).tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)] with a ha ha'
    exact (bracket m root_embedding.measurable ha).1.trans
      (hl.bounds h ht (le_of_lt ha') (hs.trans ha') ha).2
  have hu := hl.tail_ge h ht hb.le hp
  have hw : m.real (above b) ≤ m.real {q | b ≤ size q.val} :=
    measureReal_mono (show above b ⊆ {q : Root | b ≤ size q.val} from
      fun q hq => (show b < size q.val from hq).le)
  exact ⟨le_antisymm (hw.trans hv) hu,le_antisymm hv (hu.trans hw)⟩

theorem Endpoint.strict_cutoff [IsFiniteMeasure P] [IsFiniteMeasure m] (hl : Endpoint g P p m)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    ∀ᵐ q ∂m, 1/2 < size q.val := by
  have hv := (half_cut.mpr hl).tail_ge h (hl.radial hB hg hg' h) le_rfl (by norm_num)
  rw [tail_half] at hv
  have he := measureReal_add_measureReal_compl (μ := m) (above_open (1/2)).measurableSet
  have hz : m.real (above (1/2))ᶜ = 0 := by linarith [measureReal_nonneg (μ := m) (s := (above (1/2))ᶜ)]
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _))

end Thesis.Rooted

end
end

-- Source: Stage8/Restrict.lean
/-! # Restriction of the planar test limit to larger radial cutoffs -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}
open Thesis.Angle

theorem smooth_indicator [IsFiniteMeasure m] (hf : ArcTest f) (b : ℝ) :
    Tendsto (fun n => ∫ q : Root, ramp b (b+layer n) q.val * f q.val ∂m) atTop
      (𝓝 (∫ q in above b, f q.val ∂m)) := by
  rw [← integral_indicator (above_open b).measurableSet]
  obtain ⟨C,hC⟩ := hf.2.1
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((hf.cut b (b+layer n)).integrable root_embedding.measurable).aestronglyMeasurable)
    (integrable_const _) ?_ (Eventually.of_forall fun q => ?_)
  · intro n
    filter_upwards with q
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (ramp_unit _ _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_unit _ _ _).2).trans (hC _)
  apply tendsto_const_nhds.congr'
  by_cases hv : b < size q.val
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.mpr hv))] with n hn
    change layer n < size q.val - b at hn
    rw [indicator_of_mem (show q ∈ above b from hv),
      ramp_one (lt_add_of_pos_right _ (layer_pos n)) (by linarith : b+layer n ≤ size q.val),one_mul]
  filter_upwards with n
  rw [indicator_of_notMem (show q ∉ above b from hv),
    ramp_zero (lt_add_of_pos_right _ (layer_pos n)) (le_of_not_gt hv),zero_mul]

theorem lower_ramp [IsFiniteMeasure P] {x : Ω → Arc} (hx : Measurable x) (hs : s ≤ b)
    (hba : b < a) (hf : ArcTest f) (hp : ∀ z, 0 ≤ f z) :
    (∫ w in beyond s x, ramp b a (x w) * f (x w) ∂P) ≤ ∫ w in beyond b x, f (x w) ∂P := by
  have hsub : beyond b x ⊆ beyond s x := fun _ hw => hs.trans_lt hw
  have he : P.restrict (beyond b x) = (P.restrict (beyond s x)).restrict (beyond b x) :=
    (Measure.restrict_restrict_of_subset hsub).symm
  rw [he,← integral_indicator (beyond_meas hx b)]
  refine integral_mono ((hf.cut b a).integrable hx)
    ((hf.integrable hx).indicator (beyond_meas hx b)) ?_
  intro w
  by_cases hw : w ∈ beyond b x
  · exact (mul_le_of_le_one_left (hp _) (ramp_unit _ _ _).2).trans_eq (indicator_of_mem hw (fun v => f (x v))).symm
  simp only [indicator_of_notMem hw,
    ramp_zero hba (le_of_not_gt (show ¬ b < size (x w) from hw)),zero_mul,le_refl]

theorem ArcTest.shift (hf : ArcTest f) (C : ℝ) : ArcTest (fun p => f p + C) := by
  obtain ⟨A,hA⟩ := hf.2.1
  exact ⟨hf.1.add continuous_const,⟨A+‖C‖,fun p =>
    (norm_add_le _ _).trans (add_le_add_left (hA p) _)⟩,fun _ _ he =>
    congrArg (· + C) (hf.2.2 _ _ he)⟩

theorem ArcTest.neg (hf : ArcTest f) : ArcTest (fun p => -f p) := by
  obtain ⟨C,hC⟩ := hf.2.1
  exact ⟨hf.1.neg,⟨C,fun p => (norm_neg _).trans_le (hC p)⟩,fun _ _ he =>
    congrArg Neg.neg (hf.2.2 _ _ he)⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Raise.lean
/-! # Weak convergence above a larger cutoff -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}
open Thesis.Angle

theorem AtCut.lower [IsFiniteMeasure P] [IsFiniteMeasure m]
    (hl : AtCut g P p s m) (h : PlanarChords P B g p) (ht : Radial g P p M)
    (hs : 0 < s) (hb : s < b) (hf : ArcTest f) {y : ℝ}
    (hy : y < ∫ q in above b, f q.val ∂m) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), y < scaleTest g P p b f r := by
  obtain ⟨C,hC⟩ := hf.2.1
  let F := fun p => f p + C
  have hF : ArcTest F := hf.shift C
  have hpos (x : Arc) : 0 ≤ F x := by
    have hw := neg_le_abs (f x)
    have hv := hC x
    rw [Real.norm_eq_abs] at hv
    unfold F
    linarith
  have hv : y + tail g M b * C < ∫ q in above b, F q.val ∂m := by
    unfold F
    rw [integral_add (hf.integrable root_embedding.measurable) (integrable_const C),
      setIntegral_const,smul_eq_mul,(hl.tail_eq h ht hs hb).1]
    exact add_lt_add_left hy _
  obtain ⟨n,hn⟩ := ((smooth_indicator hF b).eventually (lt_mem_nhds hv)).exists
  have hw := (ht b (hs.trans hb)).mul_const C
  have hu := (hl _ (hF.cut b (b+layer n))).sub hw
  have hj := hu.eventually (lt_mem_nhds (lt_sub_iff_add_lt.mpr hn))
  filter_upwards [hj,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with r hr hr₀ hr₁
  apply lt_of_lt_of_le hr
  have hm := (h _ ⟨hr₀,hr₁⟩).measurable
  have hz := lower_ramp (P := P) hm hb.le (lt_add_of_pos_right b (layer_pos n)) hF hpos
  unfold F at hz
  rw [integral_add (hf.integrable hm) (integrable_const C),setIntegral_const,smul_eq_mul] at hz
  change r ^ (-shape g) * _ - r ^ (-shape g) * _ * C ≤ r ^ (-shape g) * _
  linarith only [mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg (le_of_lt hr₀) (-shape g))]

theorem AtCut.raise [IsFiniteMeasure P] [IsFiniteMeasure m]
    (hl : AtCut g P p s m) (h : PlanarChords P B g p) (ht : Radial g P p M)
    (hs : 0 < s) (hb : s < b) : AtCut g P p b (m.restrict (above b)) := by
  intro f hf
  refine tendsto_order.mpr ⟨fun _ hy => hl.lower h ht hs hb hf hy,fun y hy => ?_⟩
  have hv : -y < ∫ q in above b, -f q.val ∂m := by rwa [integral_neg,neg_lt_neg_iff]
  filter_upwards [hl.lower h ht hs hb hf.neg hv] with r hr
  simpa only [scaleTest,integral_neg,mul_neg,neg_lt_neg_iff] using hr

end Thesis.Rooted

end
end

-- Source: Stage8/Halve.lean
/-! # Halving small loops while keeping continuous tests away from the mark -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

/-- On the unit ball this is the homothety of ratio one half. The radial
extension outside the ball keeps the map defined on the full marked path space. -/
def ratio (x : Arc) := (1/2 : ℝ) / max 1 (size x)

theorem ratio_pos (x : Arc) : 0 < ratio x :=
  div_pos (by norm_num) (lt_max_of_lt_left one_pos)

theorem ratio_cont : Continuous ratio :=
  continuous_const.div (continuous_const.max size_cont)
    (fun _ => (lt_max_of_lt_left one_pos).ne')

def halve (x : Arc) : Arc := by
  let y := (ratio x:ℂ) • x.val
  have hy (t : Time) : y t = (ratio x:ℂ) * x.val t := rfl
  have him (t : Time) : (y t).im = ratio x * (x.val t).im := by
    simp [hy,Complex.mul_im]
  refine ⟨y,by simp [him,x.2.1],by simp [hy,x.2.2.1],fun t =>
    ⟨by rw [him]; exact mul_nonneg (ratio_pos x).le (x.2.2.2 t).1,?_⟩⟩
  have hb : ‖y t‖ ≤ 1/2 := by
    rw [hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ratio_pos x)]
    refine (mul_le_mul_of_nonneg_left ((x.val.norm_coe_le_norm t).trans
      (le_max_right 1 (size x))) (ratio_pos x).le).trans_eq ?_
    exact div_mul_cancel₀ _ (lt_max_of_lt_left one_pos).ne'
  intro he
  rw [he,Complex.norm_I] at hb
  norm_num at hb

theorem halve_cont : Continuous halve :=
  Continuous.subtype_mk ((Complex.continuous_ofReal.comp ratio_cont).smul continuous_subtypeVal) _

theorem half_value {x : Arc} (hx : size x ≤ 1) : (halve x).val = ((1/2:ℝ):ℂ) • x.val := by
  change (ratio x:ℂ) • x.val = _
  rw [ratio,max_eq_left hx,div_one]

theorem half_size {x : Arc} (hx : size x ≤ 1) : size (halve x) = size x / 2 := by
  rw [size_mul (by norm_num : (0:ℝ) < 1/2) (half_value hx)]
  ring

theorem halve_test {f : Arc → ℝ} (hf : ArcTest f) : ArcTest (f ∘ halve) := by
  obtain ⟨C,hC⟩ := hf.2.1
  refine ⟨hf.1.comp halve_cont,⟨C,fun _ => hC _⟩,fun p q he => hf.2.2 _ _ ?_⟩
  have he' : ratio p = ratio q := by rw [ratio,ratio,same_size he]
  obtain ⟨σ,h₀,h₁,hh⟩ := he
  refine ⟨σ,h₀,h₁,fun t => ?_⟩
  change (ratio p:ℂ) * p.val t = (ratio q:ℂ) * q.val (σ t)
  rw [he',hh]

def halfRoot (q : Root) : Root :=
  ⟨halve q.val,by change (ratio q.val:ℂ) * q.val.val 0 = 0; rw [q.2,mul_zero]⟩

theorem halfRoot_cont : Continuous halfRoot :=
  Continuous.subtype_mk (halve_cont.comp continuous_subtypeVal) _

theorem halfRoot_simple {q : Root} (hq : SimpleRoot q) : SimpleRoot (halfRoot q) := by
  intro x hx y hy he
  exact hq hx hy (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ratio_pos q.val).ne') he)

end Thesis.Rooted

end
end

-- Source: Stage8/Band.lean
/-! # Rescaling the difference between two radial cutoffs -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

theorem band_integral [IsFiniteMeasure P] {x y : Ω → Arc} (hx : Measurable x)
    (hy : Measurable y) (he : ∀ᵐ w ∂P, (x w).val = ((1/2:ℝ):ℂ) • (y w).val)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hf : ArcTest f) :
    (∫ w in beyond (s/2) x, f (x w) ∂P) - (∫ w in beyond s x, f (x w) ∂P) =
      (∫ w in beyond s y, f (halve (y w)) ∂P) -
        (∫ w in beyond (2*s) y, f (halve (y w)) ∂P) := by
  have hs₁ : beyond s x ⊆ beyond (s/2) x := fun _ h => (half_lt_self hs).trans h
  have hs₂ : beyond (2*s) y ⊆ beyond s y := fun _ h =>
    lt_trans (by linarith : s < 2*s) h
  have hv : beyond (s/2) x \ beyond s x =ᵐ[P] beyond s y \ beyond (2*s) y := by
    filter_upwards [he] with w hw
    have h := size_mul (by norm_num : (0:ℝ) < 1/2) hw
    simp only [Set.mem_sdiff,beyond,mem_ofPred_eq,h,not_lt]
    constructor <;> rintro ⟨hu,ht⟩ <;> constructor <;> linarith
  have hi : Integrable (fun w => f (halve (y w))) P := (halve_test hf).integrable hy
  rw [← setIntegral_sdiff (beyond_meas hx s) (hf.integrable hx).integrableOn hs₁,
    ← setIntegral_sdiff (beyond_meas hy (2*s)) hi.integrableOn hs₂,
    setIntegral_congr_set hv]
  apply integral_congr_ae
  filter_upwards [he.filter_mono Measure.absolutelyContinuous_restrict.ae_le,
    ae_restrict_mem ((beyond_meas hy s).diff (beyond_meas hy (2*s)))] with w hw hv'
  have hb : size (y w) ≤ 1 := (le_of_not_gt (show ¬2*s < size (y w) from hv'.2)).trans
    (by linarith)
  exact congrArg f (Subtype.ext (hw.trans (half_value hb).symm))

def stretch (g : ℝ) := (1/2:ℝ) ^ (-shape g)

theorem band_test [IsFiniteMeasure P] (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hf : ArcTest f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
    scaleTest g P p (s/2) f r = scaleTest g P p s f r + stretch g *
      (scaleTest g P p s (f ∘ halve) (r/(1/2)) - scaleTest g P p (2*s) (f ∘ halve) (r/(1/2))) := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [scale_ae hB hg hg' h ha,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ha)] with r he hr hr'
  have hv := band_integral (h r ⟨hr,le_trans hr' (by norm_num)⟩).measurable
    (h (r/(1/2)) ⟨div_pos hr ha,(div_le_one ha).mpr hr'⟩).measurable he hs hs' hf
  simp only [scaleTest,Function.comp_apply,stretch]
  rw [← mul_sub,← mul_assoc,← Real.mul_rpow ha.le (div_pos (show 0 < r from hr) ha).le,
    mul_div_cancel₀ _ ha.ne',← hv]
  ring

end Thesis.Rooted

end
end

-- Source: Stage8/Simple.lean
/-! # Measurability of simplicity for rooted loops -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

/-- A double point at separated times, both bounded away from the endpoint. -/
def collision (j : ℕ) : Set Root :=
  {q | ∃ t : Time × Time, t.1.val ≤ 1 - layer j ∧ t.2.val ≤ 1 - layer j ∧
    layer j ≤ dist t.1 t.2 ∧ q.val.val t.1 = q.val.val t.2}

theorem collision_closed (j : ℕ) : IsClosed (collision j) := by
  let S : Set (Root × (Time × Time)) := {p | p.2.1.val ≤ 1 - layer j ∧
    p.2.2.val ≤ 1 - layer j ∧ layer j ≤ dist p.2.1 p.2.2 ∧
    p.1.val.val p.2.1 = p.1.val.val p.2.2}
  have hc : IsClosed S := by
    have h : Continuous (fun p : Root × (Time × Time) => p.1.val.val) := by fun_prop
    have ht : Continuous (fun p : Root × (Time × Time) => p.2.1) := by fun_prop
    have hu : Continuous (fun p : Root × (Time × Time) => p.2.2) := by fun_prop
    have hc := continuous_const (X := Root × (Time × Time)) (y := 1 - layer j)
    exact (isClosed_le (continuous_subtypeVal.comp ht) hc).inter
      ((isClosed_le (continuous_subtypeVal.comp hu) hc).inter
        ((isClosed_le (continuous_const (y := layer j)) (ht.dist hu)).inter
          (isClosed_eq (h.eval ht) (h.eval hu))))
  have he : collision j = Prod.fst '' S := by ext p; simp [S,collision]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem simpleRoot_meas : MeasurableSet {q | SimpleRoot q} := by
  have he : {q | SimpleRoot q} = (⋃ j, collision j)ᶜ := by
    ext q
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · rintro h ⟨j,⟨s,t⟩,hs,ht,hd,he⟩
      change s.val ≤ 1 - layer j at hs
      change t.val ≤ 1 - layer j at ht
      have hv : s = t := h (show s.val < 1 by linarith [layer_pos j])
        (show t.val < 1 by linarith [layer_pos j]) he
      change layer j ≤ dist s t at hd
      rw [hv,dist_self] at hd
      exact (layer_pos j).not_ge hd
    · intro h s hs t ht he
      by_contra hn
      obtain ⟨j,hj⟩ := exists_ix _ (lt_min (sub_pos.mpr (show s.val < 1 from hs))
        (lt_min (sub_pos.mpr (show t.val < 1 from ht)) (dist_pos.mpr hn)))
      rw [lt_min_iff,lt_min_iff] at hj
      exact h ⟨j,(s,t),show s.val ≤ 1 - layer j by linarith [hj.1],
        show t.val ≤ 1 - layer j by linarith [hj.2.1],hj.2.2.le,he⟩
  rw [he]
  exact (MeasurableSet.iUnion fun j => (collision_closed j).measurableSet).compl

end Thesis.Rooted

end
end

-- Source: Stage8/Shell.lean
/-! # Adding one shell of smaller rooted loops -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

def shell (g s : ℝ) (m : Measure Root) :=
  ENNReal.ofReal (stretch g) • (m.restrict (above (2*s))ᶜ).map halfRoot

theorem shell_finite [IsFiniteMeasure m] (g s : ℝ) : IsFiniteMeasure (shell g s m) := by
  refine ⟨?_⟩
  rw [shell,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem shell_ae {F : Root → Prop} (g s : ℝ) (hF : MeasurableSet {q | F q})
    (h : ∀ᵐ q ∂m, size q.val ≤ 2*s → F (halfRoot q)) :
    ∀ᵐ q ∂shell g s m, F q := by
  have hh : ∀ᵐ q ∂m.restrict (above (2*s))ᶜ, F (halfRoot q) := by
    filter_upwards [h.filter_mono Measure.absolutelyContinuous_restrict.ae_le,
      ae_restrict_mem (above_open (2*s)).measurableSet.compl] with q hq hv
    exact hq (le_of_not_gt hv)
  have he : ((m.restrict (above (2*s))ᶜ).map halfRoot) {p | ¬F p} = 0 :=
    ae_iff.mp ((ae_map_iff halfRoot_cont.measurable.aemeasurable hF).mpr hh)
  rw [ae_iff,shell,smul_apply,smul_eq_mul,he,mul_zero]

theorem shell_band (g : ℝ) (hs : s ≤ 1/2) (hm : ∀ᵐ q ∂m, q ∈ above s) :
    ∀ᵐ q ∂shell g s m, q ∈ above (s/2) ∧ q ∉ above s := by
  apply shell_ae
  · exact (above_open _).measurableSet.inter (above_open _).measurableSet.compl
  filter_upwards [hm] with q hq hq'
  have hv : s < size q.val := hq
  change s/2 < size (halve q.val) ∧ ¬s < size (halve q.val)
  rw [half_size (show size q.val ≤ 1 by linarith)]
  constructor <;> linarith

theorem shell_simple (g s : ℝ) (hj : ∀ᵐ q ∂m, SimpleRoot q) :
    ∀ᵐ q ∂shell g s m, SimpleRoot q :=
  shell_ae g s simpleRoot_meas (hj.mono fun _ hq _ => halfRoot_simple hq)

theorem shell_integral [IsFiniteMeasure m] (g s : ℝ) (hf : ArcTest f) :
    (∫ q, f q.val ∂shell g s m) = stretch g *
    ((∫ q : Root, (f ∘ halve) q.val ∂m) - ∫ q in above (2*s), (f ∘ halve) q.val ∂m) := by
  have hv : 0 < stretch g := by unfold stretch; positivity
  rw [shell,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hv.le,
    integral_map (f := fun q : Root => f q.val) halfRoot_cont.measurable.aemeasurable
      (hf.1.measurable.comp root_embedding.measurable).aestronglyMeasurable,
    ← setIntegral_compl (f := fun q : Root => (f ∘ halve) q.val) (above_open _).measurableSet ((halve_test hf).integrable root_embedding.measurable)]
  rfl

theorem AtCut.lower_cut [IsFiniteMeasure m] [IsFiniteMeasure P] (hl : AtCut g P p s m)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (ht : Radial g P p M) (hs : 0 < s) (hs' : s ≤ 1/2) :
    AtCut g P p (s/2) (m + shell g s m) := by
  have := shell_finite (m := m) g s
  intro f hf
  have hu := hl.raise h ht hs (show s < 2*s by linarith) _ (halve_test hf)
  have hd := div_right_zero (show (0:ℝ) < 1/2 by norm_num)
  rw [integral_add_measure (hf.integrable root_embedding.measurable)
    (hf.integrable root_embedding.measurable),shell_integral g s hf]
  exact ((hl _ hf).add ((((hl _ (halve_test hf)).sub hu).comp hd).const_mul _)).congr'
    ((band_test hB hg hg' h hs hs' hf).mono fun _ he => he.symm)

end Thesis.Rooted

end
end

-- Source: Stage8/Tower.lean
/-! # Compatible finite laws at a sequence of shrinking radii -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

def level (n : ℕ) := (1/2:ℝ) ^ (n+1)

theorem level_zero : level 0 = 1/2 := by simp [level]

theorem level_succ (n : ℕ) : level (n+1) = level n / 2 := by
  unfold level
  rw [pow_succ _ (n+1)]
  ring

theorem level_pos (n : ℕ) : 0 < level n := by unfold level; positivity

theorem level_anti : Antitone level :=
  antitone_nat_of_succ_le fun n => by rw [level_succ]; exact (half_lt_self (level_pos n)).le

theorem level_le (n : ℕ) : level n ≤ 1/2 := (level_anti (Nat.zero_le n)).trans_eq level_zero

theorem level_small (hs : 0 < s) : ∃ n, level n < s := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (1/2:ℝ) < 1)
  exact ⟨n,(pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (Nat.le_succ n)).trans_lt hn⟩

def tower (g : ℝ) (m : Measure Root) : ℕ → Measure Root
  | 0 => m
  | n+1 => tower g m n + shell g (level n) (tower g m n)

def part (g : ℝ) (m : Measure Root) (n : ℕ) := shell g (level n) (tower g m n)

theorem tower_finite [IsFiniteMeasure m] (g : ℝ) (n : ℕ) : IsFiniteMeasure (tower g m n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFiniteMeasure m)
  | succ n ih =>
    have := shell_finite (m := tower g m n) g (level n)
    rw [tower]
    infer_instance

theorem tower_carry (g : ℝ) (hm : ∀ᵐ q ∂m, q ∈ above (1/2)) (n : ℕ) :
    ∀ᵐ q ∂tower g m n, q ∈ above (level n) := by
  induction n with
  | zero => rw [level_zero]; exact hm
  | succ n ih =>
    rw [tower,level_succ,ae_add_measure_iff]
    exact ⟨ih.mono fun _ hq => (half_lt_self (level_pos n)).trans hq,
      (shell_band g (level_le n) ih).mono fun _ hq => hq.1⟩

theorem part_band (g : ℝ) (hm : ∀ᵐ q ∂m, q ∈ above (1/2)) (n : ℕ) :
    ∀ᵐ q ∂part g m n, q ∈ above (level (n+1)) ∧ q ∉ above (level n) := by
  rw [level_succ]
  exact shell_band g (level_le n) (tower_carry g hm n)

theorem tower_simple (g : ℝ) (hj : ∀ᵐ q ∂m, SimpleRoot q) (n : ℕ) :
    ∀ᵐ q ∂tower g m n, SimpleRoot q := by
  induction n with
  | zero => exact hj
  | succ n ih =>
    rw [tower,ae_add_measure_iff]
    exact ⟨ih,shell_simple g _ ih⟩

theorem Endpoint.tower_limit [IsFiniteMeasure P] [IsFiniteMeasure m] (hl : Endpoint g P p m)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (n : ℕ) :
    AtCut g P p (level n) (tower g m n) := by
  induction n with
  | zero => rw [level_zero]; exact half_cut.mpr hl
  | succ n ih =>
    have := tower_finite (m := m) g n
    rw [tower,level_succ]
    exact ih.lower_cut hB hg hg' h (hl.radial hB hg hg' h) (level_pos n) (level_le n)

end Thesis.Rooted

end
end

-- Source: Stage8/Whole.lean
/-! # A sigma-finite measure realizing all finite restrictions -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

/-- Extend a finite cutoff by adjoining disjoint bands at smaller scales. -/
def whole (g : ℝ) (m : Measure Root) := m + Measure.sum (part g m)

theorem whole_simple (g : ℝ) (hj : ∀ᵐ q ∂m, SimpleRoot q) :
    ∀ᵐ q ∂whole g m, SimpleRoot q := by
  rw [whole,ae_add_measure_iff,Measure.ae_sum_iff]
  exact ⟨hj,fun n => shell_simple g _ (tower_simple g hj n)⟩

theorem whole_positive (g : ℝ) (hm : ∀ᵐ q ∂m, q ∈ above (1/2)) :
    ∀ᵐ q ∂whole g m, q ∈ above 0 := by
  rw [whole,ae_add_measure_iff,Measure.ae_sum_iff]
  exact ⟨hm.mono fun _ hq => (show (0:ℝ) < 1/2 by norm_num).trans hq,
    fun n => (part_band g hm n).mono fun _ hq => (level_pos (n+1)).trans hq.1⟩

theorem tower_apply (g : ℝ) (m : Measure Root) (T : Set Root) (n : ℕ) :
    tower g m n T = m T + ∑ i ∈ Finset.range n, part g m i T := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    rw [tower,add_apply,ih,Finset.sum_range_succ,add_assoc]
    rfl

theorem whole_restrict (g : ℝ) (hm : ∀ᵐ q ∂m, q ∈ above (1/2)) (n : ℕ) :
    (whole g m).restrict (above (level n)) = tower g m n := by
  have hv := Measure.restrict_eq_self_of_ae_mem (tower_carry g hm n)
  apply Measure.ext
  intro T hT
  have he : tower g m n (T ∩ above (level n)) = tower g m n T := by
    rw [← Measure.restrict_apply hT,hv]
  rw [Measure.restrict_apply hT,← he,whole,add_apply,Measure.sum_apply_of_countable,tower_apply]
  congr 1
  apply tsum_eq_sum
  intro i hi
  have hni : n ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
  apply measure_mono_null _ (ae_iff.mp (part_band g hm i))
  intro q hq hq'
  exact hq'.2 ((level_anti hni).trans_lt hq.2)

theorem whole_sigma [IsFiniteMeasure m] (g : ℝ) (hm : ∀ᵐ q ∂m, q ∈ above (1/2)) :
    SigmaFinite (whole g m) := by
  apply Measure.sigmaFinite_of_countable
    (countable_range fun n => above (level n) ∪ (above 0)ᶜ)
  · rintro _ ⟨n,rfl⟩
    have := tower_finite (m := m) g n
    apply lt_of_le_of_lt (measure_union_le _ _)
    have hz : whole g m (above 0)ᶜ = 0 := ae_iff.mp (whole_positive g hm)
    rw [hz,add_zero,← Measure.restrict_apply_univ,whole_restrict g hm]
    exact measure_lt_top _ _
  · rw [sUnion_range]
    ext q
    simp only [mem_iUnion,mem_univ,iff_true]
    by_cases hq : q ∈ above 0
    · obtain ⟨n,hn⟩ := level_small (show 0 < size q.val from hq)
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr hq⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Bubble.lean
/-! # Rooted measures at every positive outer cutoff -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

/-- A measure on planar representatives with convergence tested modulo speed.
Simplicity is imposed only on the limiting paths. -/
structure Bubble (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (ν : Measure Root) : Prop where
  sigma : SigmaFinite ν
  simple : ∀ᵐ q ∂ν, SimpleRoot q
  limit : ∀ s : ℝ, 0 < s → IsFiniteMeasure (ν.restrict (above s)) ∧
    AtCut g P p s (ν.restrict (above s))

theorem Endpoint.extend [IsFiniteMeasure m] (hl : Endpoint g P p m)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (hj : ∀ᵐ q ∂m, SimpleRoot q) : Bubble g P p (whole g m) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm := hl.strict_cutoff hB hg hg' h
  refine ⟨whole_sigma g hm,whole_simple g hj,fun s hs => ?_⟩
  obtain ⟨n,hn⟩ := level_small hs
  have hh : above s ⊆ above (level n) := fun _ hq => hn.trans hq
  have := tower_finite (m := m) g n
  rw [← Measure.restrict_restrict_of_subset hh,whole_restrict g hm]
  exact ⟨inferInstance,(hl.tower_limit hB hg hg' h n).raise h (hl.radial hB hg hg' h)
    (level_pos n) hn⟩

theorem bubble_exists (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : PlanarChords P B g p) {u : ℕ → ℝ} {q : ℕ → Ω → Arc}
    (e : Estimates P p u q) (hs : Stable g P p) : ∃ ν, Bubble g P p ν := by
  obtain ⟨m,hf,hj,hl,-⟩ := construct hB hg hg' h e hs
  exact ⟨_,hl.extend hB hg hg' h hj⟩

theorem Bubble.endpoint (hb : Bubble g P p m) : Endpoint g P p (m.restrict (above (1/2))) :=
  half_cut.mp (hb.limit _ (by norm_num : (0:ℝ) < 1/2)).2

theorem Bubble.tail (hb : Bubble g P p m)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (hs : 0 < s) :
    m.real (above s) = (2*s) ^ (-shape g) * m.real (above (1/2)) ∧
    m.real {q | s ≤ size q.val} = m.real (above s) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hf,hl⟩ := hb.limit _ (half_pos hs)
  have hr := hb.endpoint.radial hB hg hg' h
  rw [measureReal_restrict_apply_univ] at hr
  obtain ⟨ha,hb'⟩ := hl.tail_eq h hr (half_pos hs) (half_lt_self hs)
  have h₁ : above s ⊆ above (s/2) := fun _ hq => (half_lt_self hs).trans hq
  have h₂ : {q : Root | s ≤ size q.val} ⊆ above (s/2) :=
    fun _ hq => (half_lt_self hs).trans_le hq
  rw [measureReal_restrict_apply' (above_open _).measurableSet,inter_eq_self_of_subset_left h₁] at ha
  rw [measureReal_restrict_apply' (above_open _).measurableSet,inter_eq_self_of_subset_left h₂] at hb'
  exact ⟨ha,hb'.trans ha.symm⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Mass.lean
/-! # Radial mass, absence of atoms and divergence at the root -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

theorem Bubble.half_pos (hb : Bubble g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) : 0 < m.real (above (1/2)) := by
  have hw := weight_lower hB hg hg' h hb.endpoint.total
  rw [measureReal_restrict_apply_univ] at hw
  exact hw.1.trans_le hw.2

theorem Bubble.finite_pos (hb : Bubble g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (hs : 0 < s) :
    0 < m (above s) ∧ m (above s) < ∞ := by
  apply ENNReal.toReal_pos_iff.mp
  rw [← measureReal_def,(hb.tail hB hg hg' h hs).1]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (hb.half_pos hB hg hg' h)

theorem Bubble.no_atoms (hb : Bubble g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) (hs : 0 < s) :
    m {q | size q.val = s} = 0 := by
  let T : Set Root := {q | s ≤ size q.val}
  have h₁ : above s ⊆ T := fun _ hq => (show s < _ from hq).le
  have h₂ : T ⊆ above (s/2) := fun _ hq => (half_lt_self hs).trans_le hq
  have ht := (measure_lt_top_of_subset h₂
    (hb.finite_pos hB hg hg' h (show 0 < s/2 by positivity)).2.ne).ne
  have he : {q : Root | size q.val = s} = T \ above s := by
    ext q
    change size q.val = s ↔ s ≤ size q.val ∧ ¬s < size q.val
    rw [not_lt]
    exact ⟨fun he => ⟨he.ge,he.le⟩,fun he => le_antisymm he.2 he.1⟩
  rw [he,← measureReal_eq_zero_iff (measure_lt_top_of_subset sdiff_subset ht).ne,
    measureReal_sdiff h₁ (above_open _).measurableSet ht,sub_eq_zero]
  exact (hb.tail hB hg hg' h hs).2

theorem Bubble.infinite (hb : Bubble g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) : m univ = ∞ := by
  by_contra hn
  have ht := (tendsto_rpow_neg_nhdsGT_zero (show -shape g < 0 by linarith [shape_gt hg hg'])).atTop_mul_const
    (hb.half_pos hB hg hg' h)
  obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (ht.eventually (eventually_gt_atTop
    (m.real univ)))).exists
  have he := (hb.tail hB hg hg' h (show 0 < x/2 from _root_.half_pos hx)).1
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at he
  exact (not_lt.mpr (measureReal_mono (subset_univ _) hn)) (hx'.trans_eq he.symm)

end Thesis.Rooted

end
end

-- Source: Stage8/Enclosure.lean
/-! # Enclosure and the exact normalized formula on the sigma-finite law -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}
variable {κ : ℝ}

theorem encloses_inter (hj : ∀ᵐ q ∂m, SimpleRoot q) :
    encloses ∩ above (1/2) =ᵐ[m] encloses := by
  filter_upwards [hj] with q hq
  exact ⟨fun h => h.1,fun he => ⟨he,size_iff.mpr (reaches_of_encloses hq he)⟩⟩

theorem encloses_cut (hj : ∀ᵐ q ∂m, SimpleRoot q) :
    (m.restrict (above (1/2))) encloses = m encloses := by
  rw [Measure.restrict_apply' (above_open _).measurableSet,measure_congr (encloses_inter hj)]

theorem encloses_cond (hj : ∀ᵐ q ∂m, SimpleRoot q) :
    ProbabilityTheory.cond (m.restrict (above (1/2))) encloses = ProbabilityTheory.cond m encloses := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,encloses_cut hj,
    Measure.restrict_restrict' (above_open _).measurableSet,
    Measure.restrict_congr_set (encloses_inter hj)]

theorem Bubble.mass (hb : Bubble g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    m.real encloses = massConstant (shape g) ∧ 0 < m encloses ∧ m encloses < ∞ := by
  have he := hb.endpoint.mass hB hg hg' h
    (hb.simple.filter_mono Measure.absolutelyContinuous_restrict.ae_le)
  simp only [measureReal_def,encloses_cut hb.simple] at he
  exact ⟨he.1,ENNReal.toReal_pos_iff.mp he.2⟩

theorem Bubble.condition (hb : Bubble g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) :
    NullMeasurableSet encloses m ∧ IsProbabilityMeasure (ProbabilityTheory.cond m encloses) := by
  have hp := (hb.mass hB hg hg' h).2
  refine ⟨?_,cond_isProbabilityMeasure_of_finite hp.1.ne' hp.2.ne⟩
  rw [enclosure_exact]
  exact random_root.meas.nullMeasurableSet.congr
    (enclosure_eq (hb.simple.mono fun _ hq => loop_jordan hq)).symm

theorem Bubble.formula (hb : Bubble (√κ) P p m) (hB : IsBrownianReal B P)
    (hk : 0 < κ) (hk' : κ < 4) (h : PlanarChords P B (√κ) p) : Formula κ m := by
  have := (hb.limit _ (show (0:ℝ) < 1/2 by norm_num)).1
  have hw := hb.endpoint.formula hB hk hk' h
    (hb.simple.filter_mono Measure.absolutelyContinuous_restrict.ae_le)
  rwa [Formula,encloses_cond hb.simple] at hw

theorem Bubble.conditional (hb : Bubble g P p m) (hB : IsBrownianReal B P)
    (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p) {F : Loop → ℝ} (hF : CurveTest F) :
    Tendsto (fun r => ∫ w, F (closedArc (p r w))
        ∂(ProbabilityTheory.cond P (enclosesI (closedArc ∘ p r)))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ q, F (loopOf q) ∂(ProbabilityTheory.cond m encloses))) := by
  rw [← encloses_cond hb.simple]
  exact hb.endpoint.conditional hB hg hg' h
    (hb.simple.filter_mono Measure.absolutelyContinuous_restrict.ae_le) hF

end Thesis.Rooted

end
end

-- Source: Stage8/Extent.lean
/-! # Outer radius and finite restrictions in the completed metric -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

def forgetSpeed (q : Root) := quotientPath q.val.val

theorem forget_cont : Continuous forgetSpeed := quotient_lipschitz.continuous.comp
  (continuous_subtypeVal.comp continuous_subtypeVal)

def ordered (ν : Measure Root) := ν.map forgetSpeed

theorem ordered_restrict (m : Measure Root) (s : ℝ) :
    (ordered m).restrict (regionAbove s) = (m.restrict (above s)).map forgetSpeed := by
  rw [ordered,Measure.restrict_map forget_cont.measurable (regionAbove_open _).measurableSet]
  have he : forgetSpeed ⁻¹' regionAbove s = above s := by
    ext q
    simp only [mem_preimage,regionAbove,mem_ofPred,forgetSpeed,extent_eq,above,size]
  rw [he]

theorem Bubble.finite_ordered (hb : Bubble g P p m) (hs : 0 < s) :
    IsFiniteMeasure ((ordered m).restrict (regionAbove s)) := by
  have := (hb.limit _ hs).1
  rw [ordered_restrict]
  infer_instance

end Thesis.Rooted

end
end

-- Source: Stage8/Weak.lean
/-! # Weak convergence of finite measures for the thesis curve metric -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}

def observation (a : Ω → Arc) (w : Ω) := quotientPath (a w).val

theorem observation_meas {a : Ω → Arc} (ha : Measurable a) : Measurable (observation a) :=
  quotient_lipschitz.continuous.measurable.comp (measurable_subtypeVal.comp ha)

/-- The unconditioned chord law restricted by Euclidean radius, with
the normalization defined by the distance between its endpoints. -/
def experiments (g : ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (p : ℝ → Ω → Arc) (s r : ℝ) : FiniteMeasure Curve :=
  ⟨ENNReal.ofReal (r ^ (-shape g)) • (P.map (observation (p r))).restrict (regionAbove s),
    ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

theorem experiments_integral [IsFiniteMeasure P] (g s : ℝ) {r : ℝ} (hr : 0 < r)
    (hp : Measurable (p r)) (F : BoundedContinuousFunction Curve ℝ) :
    (∫ x, F x ∂(experiments g P p s r : Measure Curve)) =
      scaleTest g P p s (fun q => F (quotientPath q.val)) r := by
  have he : observation (p r) ⁻¹' regionAbove s = beyond s (p r) := by
    ext w
    simp only [mem_preimage,regionAbove,mem_ofPred,observation,extent_eq,beyond,size]
  change (∫ x, F x ∂(ENNReal.ofReal (r ^ (-shape g)) •
    (P.map (observation (p r))).restrict (regionAbove s))) = _
  rw [integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),Measure.restrict_map
      (observation_meas hp) (regionAbove_open s).measurableSet,he]
  rw [integral_map (observation_meas hp).aemeasurable F.continuous.measurable.aestronglyMeasurable]
  rfl

def slice (μ : Measure Curve) (s : ℝ) (hf : IsFiniteMeasure (μ.restrict (regionAbove s))) :
    FiniteMeasure Curve := ⟨μ.restrict (regionAbove s),hf⟩

def WeakEndpoint (g : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (p : ℝ → Ω → Arc)
    (μ : Measure Curve) := ∀ s : ℝ, 0 < s → ∃ hf : IsFiniteMeasure (μ.restrict (regionAbove s)),
      Tendsto (experiments g P p s) (𝓝[>] (0:ℝ)) (𝓝 (slice μ s hf))

theorem Bubble.weak [IsFiniteMeasure P] (hb : Bubble g P p m) (h : PlanarChords P B g p) :
    WeakEndpoint g P p (ordered m) := by
  intro s hs
  refine ⟨hb.finite_ordered hs,FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro F
  change Tendsto _ _ (𝓝 (∫ x, F x ∂(ordered m).restrict (regionAbove s)))
  rw [ordered_restrict,integral_map forget_cont.measurable.aemeasurable
    F.continuous.measurable.aestronglyMeasurable]
  apply ((hb.limit s hs).2 _ (curve_test F)).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with r hr hr'
  exact (experiments_integral g s hr (h _ ⟨hr,le_of_lt hr'⟩).measurable F).symm

end Thesis.Rooted

end
end

-- Source: Stage8/Unique.lean
/-! # Uniqueness of the measure on ordered curves -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}
variable {μ ν : Measure Curve} {c : ℝ → Ω → Arc}

theorem SimpleRoot.pos {q : Root} (h : SimpleRoot q) : 0 < size q.val := by
  apply norm_pos_iff.mpr
  intro he
  obtain ⟨u,-,v,-,hne⟩ := moves_simple h 0 1 zero_lt_one
  exact hne (by rw [he]; rfl)

theorem ordered_positive (hj : ∀ᵐ q ∂m, SimpleRoot q) : ∀ᵐ x ∂ordered m, x ∈ regionAbove 0 := by
  apply (ae_map_iff forget_cont.measurable.aemeasurable (regionAbove_open 0).measurableSet).mpr
  filter_upwards [hj] with q hq
  change 0 < extent (quotientPath q.val.val)
  rw [extent_eq]
  exact hq.pos

theorem positive_cover (hμ : ∀ᵐ x ∂μ, x ∈ regionAbove 0) :
    μ.restrict (⋃ n, regionAbove (level n)) = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [hμ] with x hx
  exact mem_iUnion.mpr (level_small (show 0 < extent x from hx))

theorem Bubble.sigma_ordered (hb : Bubble g P p m) : SigmaFinite (ordered m) := by
  apply Measure.sigmaFinite_of_countable
    (countable_range fun n => regionAbove (level n) ∪ (regionAbove 0)ᶜ)
  · rintro _ ⟨n,rfl⟩
    have := hb.finite_ordered (level_pos n)
    apply lt_of_le_of_lt (measure_union_le _ _)
    have hz : ordered m (regionAbove 0)ᶜ = 0 := ae_iff.mp (ordered_positive hb.simple)
    rw [hz,add_zero,← Measure.restrict_apply_univ]
    exact measure_lt_top _ _
  · rw [sUnion_range]
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    by_cases hx : x ∈ regionAbove 0
    · obtain ⟨n,hn⟩ := level_small (show 0 < extent x from hx)
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr hx⟩

theorem experiments_agree [IsFiniteMeasure P] (h : PlanarChords P B g p) (k : PlanarChords P B g c)
    (s : ℝ) : experiments g P p s =ᶠ[𝓝[>] (0:ℝ)] experiments g P c s := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr'
  have he : observation (p r) =ᵐ[P] observation (c r) := by
    have ha : r ∈ Ioc (0:ℝ) 1 := ⟨hr,le_of_lt hr'⟩
    filter_upwards [(h _ ha).agree (k _ ha)] with w hw
    simp only [observation,hw]
  apply FiniteMeasure.toMeasure_injective
  change ENNReal.ofReal (r ^ (-shape g)) • (P.map (observation (p r))).restrict (regionAbove s) =
    ENNReal.ofReal (r ^ (-shape g)) • (P.map (observation (c r))).restrict (regionAbove s)
  rw [Measure.map_congr he]

theorem WeakEndpoint.unique [IsFiniteMeasure P] (hl : WeakEndpoint g P p μ)
    (hk : WeakEndpoint g P c ν) (h : PlanarChords P B g p) (k : PlanarChords P B g c)
    (hμ : ∀ᵐ x ∂μ, x ∈ regionAbove 0) (hν : ∀ᵐ x ∂ν, x ∈ regionAbove 0) : μ = ν := by
  rw [← positive_cover hμ,← positive_cover hν,Measure.restrict_iUnion_congr]
  intro n
  obtain ⟨hf,hu⟩ := hl _ (level_pos n)
  obtain ⟨hf',hv⟩ := hk _ (level_pos n)
  exact congrArg (fun ξ : FiniteMeasure Curve => (ξ : Measure Curve))
    (tendsto_nhds_unique (hu.congr' (experiments_agree h k _)) hv)

theorem Bubble.unique [IsFiniteMeasure P] {m' : Measure Root} (hb : Bubble g P p m)
    (hb' : Bubble g P c m') (h : PlanarChords P B g p) (k : PlanarChords P B g c) :
    ordered m = ordered m' :=
  (hb.weak h).unique (hb'.weak k) h k (ordered_positive hb.simple) (ordered_positive hb'.simple)

end Thesis.Rooted

end
end

-- Source: Stage8/Approximate.lean
/-! # Approximating invariant path tests from below on the curve space -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {f : Arc → ℝ} {C : ℝ}

theorem ArcTest.local_lower (hf : ArcTest f) (p : Arc) {y : ℝ} (hy : y < f p) :
    ∃ δ > 0, ∀ q : Arc, dist (quotientPath p.val) (quotientPath q.val) < δ → y < f q := by
  obtain ⟨δ,hd,h⟩ := Metric.continuous_iff.mp hf.1 p _ (sub_pos.mpr hy)
  refine ⟨δ,hd,fun q hq => ?_⟩
  rw [curve_distance] at hq
  obtain ⟨σ,hσ⟩ := exists_lt_of_ciInf_lt hq
  let z : Arc := ⟨q.val.comp σ.val.toContinuousMap,by
    change (q.val (σ.val 0)).im = 0 ∧ q.val (σ.val 1) = 0 ∧ _
    rw [σ.property.1,σ.property.2]
    exact ⟨q.property.1,q.property.2.1,fun t => q.property.2.2 (σ.val t)⟩⟩
  have he : SameArc z q := ⟨σ.val,σ.property.1,σ.property.2,fun _ => rfl⟩
  have hw := h z (by rw [dist_comm]; exact hσ)
  rw [hf.2.2 z q he,Real.dist_eq,abs_lt] at hw
  linarith [hw.1]

instance arc_nonempty : Nonempty Arc :=
  ⟨⟨0,by simp [Complex.I_ne_zero.symm]⟩⟩

def envelope (f : Arc → ℝ) (n : ℕ) (x : Curve) :=
  ⨅ q : Arc, f q + n * dist x (quotientPath q.val)

theorem envelope_min (hC : ∀ q, ‖f q‖ ≤ C) (n : ℕ) (x : Curve) (p : Arc) :
    -C ≤ f p + n * dist x (quotientPath p.val) := by
  have hp := hC p
  rw [Real.norm_eq_abs,abs_le] at hp
  exact hp.1.trans (le_add_of_nonneg_right (by positivity))

theorem envelope_le (hC : ∀ q, ‖f q‖ ≤ C) (n : ℕ) (x : Curve) (p : Arc) :
    envelope f n x ≤ f p + n * dist x (quotientPath p.val) :=
  ciInf_le ⟨-C,by rintro _ ⟨q,rfl⟩; exact envelope_min hC n x q⟩ p

theorem envelope_lip (hC : ∀ q, ‖f q‖ ≤ C) (n : ℕ) :
    LipschitzWith (n:ℝ).toNNReal (envelope f n) := by
  apply LipschitzWith.of_le_add_mul'
  intro x y
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro q
  linarith only [envelope_le hC n x q,mul_le_mul_of_nonneg_left
    (dist_triangle x y (quotientPath q.val)) (Nat.cast_nonneg (α := ℝ) n)]

theorem envelope_bound (hC : ∀ q, ‖f q‖ ≤ C) (n : ℕ) (x : Curve) :
    ‖min C (envelope f n x)‖ ≤ C := by
  obtain ⟨p⟩ := arc_nonempty
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (neg_le_self ((norm_nonneg _).trans (hC p)))
    (le_ciInf (envelope_min hC n x)),min_le_left _ _⟩

def lowerTest (hC : ∀ q, ‖f q‖ ≤ C) (n : ℕ) : BoundedContinuousFunction Curve ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_const.min (envelope_lip hC n).continuous)
    C (envelope_bound hC n)

theorem lowerTest_lip (hC : ∀ q, ‖f q‖ ≤ C) (n : ℕ) :
    LipschitzWith (n:ℝ).toNNReal (lowerTest hC n) := (envelope_lip hC n).const_min C

theorem lowerTest_le (hC : ∀ q, ‖f q‖ ≤ C) (n : ℕ) (p : Arc) :
    lowerTest hC n (quotientPath p.val) ≤ f p := by
  apply (min_le_right _ _).trans
  simpa only [dist_self,mul_zero,add_zero] using envelope_le hC n (quotientPath p.val) p

end Thesis.Rooted

end
end

-- Source: Stage8/Lift.lean
/-! # Weak convergence in the completed metric gives convergence of invariant tests -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}
variable {C : ℝ}

theorem ArcTest.approx (hf : ArcTest f) (hC : ∀ q, ‖f q‖ ≤ C) (p : Arc) :
    Tendsto (fun n => lowerTest hC n (quotientPath p.val)) atTop (𝓝 (f p)) := by
  refine tendsto_order.mpr ⟨?_,fun y hy => Eventually.of_forall fun n =>
    (lowerTest_le hC n p).trans_lt hy⟩
  intro y hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  obtain ⟨δ,hd,h⟩ := hf.local_lower p hz'
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually
    (eventually_ge_atTop (z+C))] with n hn
  have hp := hC p
  rw [Real.norm_eq_abs,abs_le] at hp
  apply hz.trans_le
  apply le_min (hz'.le.trans hp.2)
  apply le_ciInf
  intro q
  by_cases hq : dist (quotientPath p.val) (quotientPath q.val) < δ
  · exact (h q hq).le.trans (le_add_of_nonneg_right (by positivity))
  have hv := hC q
  rw [Real.norm_eq_abs,abs_le] at hv
  have hw := hn.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hq) (Nat.cast_nonneg n))
  linarith [hv.1]

theorem ArcTest.integrals [IsFiniteMeasure m] (hf : ArcTest f) (hC : ∀ q, ‖f q‖ ≤ C) :
    Tendsto (fun n => ∫ q, lowerTest hC n (forgetSpeed q) ∂m) atTop
      (𝓝 (∫ q, f q.val ∂m)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((lowerTest hC n).continuous.measurable.comp
      forget_cont.measurable).aestronglyMeasurable) (integrable_const _) ?_
    (Eventually.of_forall fun q => hf.approx hC q.val)
  exact fun n => Eventually.of_forall fun q => envelope_bound hC n (forgetSpeed q)

/-- Tests from the completed curve space alone. -/
def OnCurves (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) (s : ℝ) (m : Measure Root) :=
  ∀ (F : BoundedContinuousFunction Curve ℝ) (K : ℝ≥0), LipschitzWith K F → Tendsto
    (scaleTest g P p s (fun q => F (quotientPath q.val))) (𝓝[>] (0:ℝ))
    (𝓝 (∫ q, F (forgetSpeed q) ∂m))

theorem OnCurves.lower [IsFiniteMeasure P] [IsFiniteMeasure m]
    (hl : OnCurves g P p s m) (h : PlanarChords P B g p)
    (hf : ArcTest f) {y : ℝ} (hy : y < ∫ q, f q.val ∂m) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), y < scaleTest g P p s f r := by
  obtain ⟨C,hC⟩ := hf.2.1
  obtain ⟨n,hn⟩ := ((hf.integrals hC).eventually (lt_mem_nhds hy)).exists
  filter_upwards [(hl (lowerTest hC n) _ (lowerTest_lip hC n)).eventually (lt_mem_nhds hn),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with r hr hr₀ hr₁
  have hm := (h _ ⟨hr₀,hr₁⟩).measurable
  apply lt_of_lt_of_le hr
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hr₀) _)
  exact integral_mono ((curve_test _).integrable hm) (hf.integrable hm) fun w =>
    lowerTest_le hC n (p r w)

theorem OnCurves.lift [IsFiniteMeasure P] [IsFiniteMeasure m]
    (hl : OnCurves g P p s m) (h : PlanarChords P B g p) : AtCut g P p s m := by
  intro f hf
  refine tendsto_order.mpr ⟨fun _ hy => hl.lower h hf hy,fun y hy => ?_⟩
  have hv : -y < ∫ q, -f q.val ∂m := by rwa [integral_neg,neg_lt_neg_iff]
  filter_upwards [hl.lower h hf.neg hv] with r hr
  simpa only [scaleTest,integral_neg,mul_neg,neg_lt_neg_iff] using hr

end Thesis.Rooted

end
end

-- Source: Stage8/Criterion.lean
/-! # From a single cutoff to the endpoint theorem -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {p : ℝ → Ω → Arc} {g a b s M : ℝ} {m : Measure Root} {f : Arc → ℝ}
variable {u : ℕ → ℝ} {q : ℕ → Ω → Arc}

/-- One real Cauchy condition per bounded Lipschitz test of the unconditioned
chords at outer radius one half. No candidate measure is used. -/
def CurveStable (g : ℝ) (P : Measure Ω) (p : ℝ → Ω → Arc) :=
  ∀ (F : BoundedContinuousFunction Curve ℝ) (K : ℝ≥0), LipschitzWith K F →
    Cauchy (Filter.map (weightedTest g P p (fun q => F (quotientPath q.val))) (𝓝[>] (0:ℝ)))

theorem CurveStable.total (hs : CurveStable g P p) :
    ∃ M, Tendsto (weight g P p) (𝓝[>] (0:ℝ)) (𝓝 M) := by
  obtain ⟨M,hM⟩ := cauchy_map_iff_exists_tendsto.mp
    (hs (BoundedContinuousFunction.const _ 1) _ (LipschitzWith.const _))
  refine ⟨M,hM.congr' (Eventually.of_forall fun r => ?_)⟩
  change weightedTest g P p (fun _ => 1) r = weight g P p r
  simp [weightedTest,weight]

theorem CurveStable.construct (hs : CurveStable g P p)
    (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (h : PlanarChords P B g p)
    (e : Estimates P p u q) : ∃ ν, Bubble g P p ν := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨M,hM⟩ := hs.total
  obtain ⟨m,φ,hf,-,hj,hφ,ht⟩ := e.subsequence hB hg hg' h hM
  have hl : OnCurves g P p (1/2) m := by
    intro F K hK
    obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp (hs F K hK)
    have hi := tendsto_nhds_unique (hx.comp (e.zero.comp hφ.tendsto_atTop)) (ht _ (curve_test F))
    rw [half_test]
    exact hi ▸ hx
  exact ⟨_,(half_cut.mp (hl.lift h)).extend hB hg hg' h hj⟩

theorem Bubble.stable (hb : Bubble g P p m) : CurveStable g P p := by
  intro F K _
  exact cauchy_map_iff_exists_tendsto.mpr ⟨_,hb.endpoint _ (curve_test F)⟩

/-- Weak convergence on the metric completion is already enough for all
invariant tests on arcs avoiding the mark, provided the limit is represented there. -/
theorem WeakEndpoint.cut [IsFiniteMeasure P] (hl : WeakEndpoint g P p (ordered m))
    (h : PlanarChords P B g p) (hs : 0 < s) : IsFiniteMeasure (m.restrict (above s)) ∧
    AtCut g P p s (m.restrict (above s)) := by
  obtain ⟨hf,ht⟩ := hl s hs
  have hm : IsFiniteMeasure (m.restrict (above s)) := by
    refine ⟨?_⟩
    have hv := measure_lt_top ((ordered m).restrict (regionAbove s)) univ
    rwa [ordered_restrict,Measure.map_apply forget_cont.measurable MeasurableSet.univ,
      preimage_univ] at hv
  refine ⟨hm,OnCurves.lift ?_ h⟩
  intro F K _
  have hv := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht F
  change Tendsto _ _ (𝓝 (∫ x, F x ∂(ordered m).restrict (regionAbove s))) at hv
  rw [ordered_restrict,integral_map forget_cont.measurable.aemeasurable
    F.continuous.measurable.aestronglyMeasurable] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with r hr hr'
  exact experiments_integral g s hr (h _ ⟨hr,hr'⟩).measurable F

theorem WeakEndpoint.bubble [IsFiniteMeasure P] [SigmaFinite m]
    (hl : WeakEndpoint g P p (ordered m)) (h : PlanarChords P B g p) (hj : ∀ᵐ q ∂m, SimpleRoot q) :
    Bubble g P p m := ⟨inferInstance,hj,fun _ hs => hl.cut h hs⟩

end Thesis.Rooted

end
end

-- Source: Stage8/Proposition.lean
/-! # Revised Proposition 1.1.5 for ordinary rooted bubbles -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory
  Thesis.LoewnerFlow Thesis.Geometry Thesis.TraceFlow Thesis.Transience Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.Rooted

open Thesis.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {κ : ℝ} {p : ℝ → Ω → Arc} {ν : Measure Root}

/-- Use the thesis's weak convergence input directly, for a sigma-finite law
represented by simple rooted paths in the marked half-plane. -/
theorem from_weak_endpoint [IsFiniteMeasure P] [SigmaFinite ν] (hB : IsBrownianReal B P)
    (hk : 0 < κ) (hk' : κ < 4) (h : PlanarChords P B (√κ) p)
    (hj : ∀ᵐ q ∂ν, SimpleRoot q) (hl : WeakEndpoint (√κ) P p (ordered ν)) :
    0 < ν encloses ∧ ν encloses < ∞ ∧ IsProbabilityMeasure (ProbabilityTheory.cond ν encloses) ∧
    Formula κ ν := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  have hb := hl.bubble h hj
  obtain ⟨-,hm,hf⟩ := hb.mass hB hg hg' h
  exact ⟨hm,hf,(hb.condition hB hg hg' h).2,hb.formula hB hk hk' h⟩

/-- Construct the law from estimates on finite chords. The two estimates are
explicit hypotheses. The conclusion includes every cutoff and every real exponent. -/
theorem proposition_1_1_5 [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hk : 0 < κ) (hk' : κ < 4) :
    ∃ p, PlanarChords P B (√κ) p ∧
      ((∃ u q, Estimates P p u q) → CurveStable (√κ) P p →
        ∃ ν : Measure Root, Bubble (√κ) P p ν ∧ SigmaFinite (ordered ν) ∧
          ordered ν univ = ∞ ∧ WeakEndpoint (√κ) P p (ordered ν) ∧
          ν.real encloses = massConstant (shape (√κ)) ∧ 0 < ν encloses ∧ ν encloses < ∞ ∧
          NullMeasurableSet encloses ν ∧ IsProbabilityMeasure (ProbabilityTheory.cond ν encloses) ∧
          Formula κ ν) := by
  have hg := sqrt_pos_of_pos hk
  have hg' : √κ < 2 := by nlinarith [sq_sqrt hk.le]
  obtain ⟨p,h⟩ := planar_chords hB hg hg'
  refine ⟨p,h,?_⟩
  rintro ⟨u,q,e⟩ hs
  obtain ⟨ν,hb⟩ := hs.construct hB hg hg' h e
  obtain ⟨he,hp,hf⟩ := hb.mass hB hg hg' h
  obtain ⟨hm,hc⟩ := hb.condition hB hg hg' h
  refine ⟨ν,hb,hb.sigma_ordered,?_,hb.weak h,he,hp,hf,hm,hc,hb.formula hB hk hk' h⟩
  rw [ordered,Measure.map_apply forget_cont.measurable MeasurableSet.univ,preimage_univ]
  exact hb.infinite hB hg hg' h

end Thesis.Rooted

end
end
