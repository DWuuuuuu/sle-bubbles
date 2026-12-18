module
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.MetricSpace.Closeds
public import SLE.Internal.CapacityTime

-- Source: Stage4/Conformal.lean
/-! # Conformal radius of the component of the origin -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

/-- A compact trace in the closed unit disk avoiding the marked point.
We use the Hausdorff metric. -/
abbrev Trace := {K : NonemptyCompacts ℂ // (0:ℂ) ∉ (K : Set ℂ) ∧
  ∀ a ∈ (K : Set ℂ), ‖a‖ ≤ 1}

abbrev disk := ball (0:ℂ) 1
def hull (K : Trace) := (K.1 : Set ℂ)

structure Admissible (K : Trace) (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f disk
  center : f 0 = 0
  into : MapsTo f disk disk
  avoid : ∀ z ∈ disk, f z ∉ hull K

def sizes (K : Trace) := {d : ℝ | ∃ f, Admissible K f ∧ ‖deriv f 0‖ = d}
def cr (K : Trace) := sSup (sizes K)

theorem center_mem : (0:ℂ) ∈ disk := mem_ball_self one_pos

theorem zero_size (K : Trace) : 0 ∈ sizes K :=
  ⟨fun _ => 0,⟨differentiableOn_const _,rfl,fun _ _ => center_mem,
    fun _ _ => K.2.1⟩,by simp⟩

theorem size_bound (K : Trace) : ∀ a ∈ sizes K, a ≤ 1 := by
  rintro _ ⟨f,hf,rfl⟩
  exact Complex.norm_deriv_le_one_of_mapsTo_ball hf.hol
    (by rw [hf.center]; exact fun z hz => ball_subset_closedBall (hf.into hz)) one_pos

theorem adm_le {K : Trace} {f : ℂ → ℂ} (hf : Admissible K f) : ‖deriv f 0‖ ≤ cr K :=
  le_csSup ⟨1,size_bound K⟩ ⟨f,hf,rfl⟩

theorem cr_unit (K : Trace) : cr K ∈ Icc (0:ℝ) 1 :=
  ⟨le_csSup ⟨1,size_bound K⟩ (zero_size K),csSup_le ⟨_,zero_size K⟩ (size_bound K)⟩

/-- A disk chart need only invert the uniformization on its own image.
For the upper bound, every admissible disk must map inside the unit disk. -/
theorem chart_radius {K : Trace} {f φ : ℂ → ℂ} (hf : Admissible K f)
    (hinv : ∀ z ∈ disk, φ (f z) = z)
    (hφ : ∀ u, Admissible K u → DifferentiableOn ℂ (φ ∘ u) disk ∧ MapsTo (φ ∘ u) disk disk)
    (hd : DifferentiableAt ℂ φ 0) :
    cr K = ‖deriv f 0‖ := by
  have h0 : φ 0 = 0 := by simpa [hf.center] using hinv 0 center_mem
  have hi : (φ ∘ f) =ᶠ[𝓝 (0:ℂ)] id :=
    Eventually.mono (isOpen_ball.mem_nhds center_mem) (fun z hz => hinv z hz)
  have he : ‖deriv φ 0‖ * ‖deriv f 0‖ = 1 := by
    have he' := hi.deriv_eq
    rw [deriv_comp 0 (by rwa [hf.center]) (hf.hol.differentiableAt
      (isOpen_ball.mem_nhds center_mem)),hf.center,deriv_id] at he'
    rw [← norm_mul,he',norm_one]
  apply le_antisymm _ (adm_le hf)
  refine csSup_le ⟨_,zero_size K⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball (hφ u hu).1
    (by rw [Function.comp_apply,hu.center,h0]; exact fun z hz =>
      ball_subset_closedBall ((hφ u hu).2 hz)) one_pos
  rw [deriv_comp 0 (by rwa [hu.center]) (hu.hol.differentiableAt
    (isOpen_ball.mem_nhds center_mem)),hu.center,norm_mul,← he] at hle
  exact le_of_mul_le_mul_left hle (lt_of_le_of_ne (norm_nonneg _) (by
    intro ha; rw [← ha,zero_mul] at he; exact zero_ne_one he))

end Thesis.Geometry

end
end

-- Source: Stage4/Omitted.lean
/-! # A uniform lower bound for the distance to every omitted point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

theorem holomorphic_log {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u disk)
    (hn : ∀ z ∈ disk, u z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L disk ∧ ∀ z ∈ disk, Complex.exp (L z) = u z := by
  have hc : ContractibleSpace disk := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,center_mem⟩
  have hs : IsSimplyConnected disk := by unfold IsSimplyConnected; infer_instance
  obtain ⟨L,hL,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_ball hu.continuousOn
    (by rintro ⟨z,hz,he⟩; exact hn z hz he)
  refine ⟨L,?_,fun z hz => he hz⟩
  intro z hz
  have hm := isOpen_ball.mem_nhds hz
  have hcomp : Complex.exp ∘ L =ᶠ[𝓝 z] u := he.eventuallyEq_of_mem hm
  exact (HasDerivAt.of_comp_left (hL.continuousAt hm) (Complex.hasDerivAt_exp _)
    (hu.differentiableAt hm).hasDerivAt (Complex.exp_ne_zero _) hcomp).differentiableAt.differentiableWithinAt

def clearance (d s : ℝ) :=
  Real.exp (Real.log d - 2 * (2 + |Real.log d|) * s / (1-s))

theorem separation {K : Trace} {u : ℂ → ℂ} (hu : Admissible K u)
    {d s : ℝ} (hd : 0 < d) (hs : s < 1)
    {a : ℂ} (ha : a ∈ hull K) (had : d ≤ ‖a‖) {z : ℂ} (hz : ‖z‖ ≤ s) :
    clearance d s ≤ dist (u z) a := by
  obtain ⟨L,hL,he⟩ := holomorphic_log (hu.hol.sub (differentiableOn_const a))
    (fun x hx => sub_ne_zero.mpr (show u x ≠ a by
      intro h; exact hu.avoid x hx (h.symm ▸ ha)))
  have hnorm (x : ℂ) (hx : x ∈ disk) :
      Real.exp (L x).re = ‖u x - a‖ := by
    rw [← Complex.norm_exp,he x hx]; rfl
  have h0 : Real.log d ≤ (L 0).re := by
    rw [← Real.exp_le_exp,Real.exp_log hd,hnorm 0 center_mem,hu.center,zero_sub,norm_neg]
    exact had
  let M := 2 + |Real.log d|
  have hM : 0 < M := by unfold M; positivity
  have hupper : MapsTo (fun x => L x - L 0) disk {x | x.re ≤ M} := by
    intro x hx
    have hi := Real.add_one_le_exp (L x).re
    rw [hnorm _ hx] at hi
    have h₁ := mem_ball_zero_iff.mp (hu.into hx)
    have h₂ := K.2.2 a ha
    simp only [mem_ofPred_eq,Complex.sub_re,M]
    linarith [norm_sub_le (u x) a,neg_le_abs (Real.log d)]
  have hb := Complex.borelCaratheodory_zero hM
    (f := fun x => L x - L 0) (hL.sub (differentiableOn_const _)) hupper one_pos
    (mem_ball_zero_iff.mpr (hz.trans_lt hs)) (by simp)
  have hle : ‖L z - L 0‖ ≤ 2 * M * s / (1-s) := by
    apply hb.trans
    have hp := sub_pos.mpr hs
    have hs' := (norm_nonneg z).trans hz
    gcongr
  rw [clearance,dist_eq_norm,← hnorm z (mem_ball_zero_iff.mpr (hz.trans_lt hs)),Real.exp_le_exp]
  have hh := (neg_le_abs (L z - L 0).re).trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re] at hh
  change Real.log d - 2 * M * s / (1-s) ≤ _
  linarith

end Thesis.Geometry

end
end

-- Source: Stage4/Kernel.lean
/-! # Continuity of conformal radius under Hausdorff convergence of traces -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

variable {K L : Trace} {s d : ℝ}

theorem close_point {δ : ℝ} (h : dist L K < δ) {x : ℂ} (hx : x ∈ hull L) :
    ∃ y ∈ hull K, dist x y < δ :=
  exists_dist_lt_of_hausdorffDist_lt hx h (edist_ne_top L.1 K.1)

theorem shrink {f : ℂ → ℂ} (hf : Admissible K f) (hd : 0 < d)
    (ha : ∀ a ∈ hull K, d ≤ ‖a‖) (hs : s ∈ Ioo (0:ℝ) 1)
    (hl : dist L K < clearance d s) :
    Admissible L (fun z => f (s*z)) := by
  have hr (z : ℂ) (hz : z ∈ disk) : ‖(s:ℂ)*z‖ ≤ s := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
    exact mul_le_of_le_one_right hs.1.le (mem_ball_zero_iff.mp hz).le
  have hm : MapsTo (fun z : ℂ => (s:ℂ)*z) disk disk :=
    fun z hz => mem_ball_zero_iff.mpr ((hr z hz).trans_lt hs.2)
  refine ⟨hf.hol.comp (by fun_prop) hm,by simpa using hf.center,
    fun z hz => hf.into (hm hz),?_⟩
  intro z hz hmem
  obtain ⟨a,ha',hh⟩ := close_point hl hmem
  exact hh.not_ge (separation hf hd hs.2 ha' (ha a ha') (hr z hz))

theorem compare_radius (hd : 0 < d) (ha : ∀ a ∈ hull K, d ≤ ‖a‖)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : dist L K < clearance d s) : cr K * s ≤ cr L := by
  rw [← le_div_iff₀ hs.1]
  apply csSup_le ⟨_,zero_size K⟩
  rintro _ ⟨f,hf,rfl⟩
  have he := adm_le (shrink hf hd ha hs hl)
  have hder : HasDerivAt (fun z : ℂ => f (s*z)) (deriv f 0 * s) 0 := by
    have hh := (hf.hol.differentiableAt (isOpen_ball.mem_nhds center_mem)).hasDerivAt
    have h₁ : HasDerivAt (fun z : ℂ => (s:ℂ)*z) (s:ℂ) 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).const_mul (s:ℂ)
    exact (show HasDerivAt f (deriv f 0) ((s:ℂ)*0) by rw [mul_zero]; exact hh).comp _ h₁
  rw [hder.deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1] at he
  exact (le_div_iff₀ hs.1).mpr he

theorem gap_at_origin (K : Trace) : ∃ d > 0, ∀ a ∈ hull K, 2*d ≤ ‖a‖ := by
  obtain ⟨a,ha,hh⟩ := K.1.isCompact.exists_isMinOn K.1.nonempty continuous_norm.continuousOn
  have hn : a ≠ 0 := fun he => K.2.1 (he ▸ ha)
  exact ⟨‖a‖/2,half_pos (norm_pos_iff.mpr hn), fun _ hx =>
    (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)).le.trans (hh hx)⟩

theorem cr_continuous : Continuous cr := by
  refine Metric.continuous_iff.mpr fun K ε he => ?_
  obtain ⟨d,hd,ha⟩ := gap_at_origin K
  obtain ⟨s,hs,hs'⟩ := exists_between (show max 0 (1-ε) < (1:ℝ) by
    rw [max_lt_iff]; constructor <;> linarith)
  have h₀ : 0 < s := (le_max_left _ _).trans_lt hs
  have h₁ : 1-ε < s := (le_max_right _ _).trans_lt hs
  refine ⟨min d (clearance d s),lt_min hd (Real.exp_pos _),?_⟩
  intro L hl
  obtain ⟨hld,hlc⟩ := lt_min_iff.mp hl
  have hb (b) (hb : b ∈ hull L) : d ≤ ‖b‖ := by
    obtain ⟨a,hak,hab⟩ := close_point hld hb
    rw [dist_comm,dist_eq_norm] at hab
    linarith [ha a hak,norm_le_norm_sub_add a b]
  have hr := compare_radius hd (fun a h => (show d ≤ 2*d by linarith).trans (ha a h))
    ⟨h₀,hs'⟩ hlc
  have hr' := compare_radius hd hb ⟨h₀,hs'⟩ ((dist_comm K L).trans_lt hlc)
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith [(cr_unit K).2,(cr_unit L).2]

end Thesis.Geometry

end
end

-- Source: Stage4/Cayley.lean
/-! # Half-plane uniformizations and the factor two -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

open scoped ComplexConjugate

def cayley (p z : ℂ) := (z-p)/(z-conj p)

theorem cayley_center (p : ℂ) : cayley p p = 0 := by simp [cayley]

theorem lower_ne {p z : ℂ} (hp : 0 < p.im) (hz : 0 < z.im) : z - conj p ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  rw [Complex.conj_im] at hz
  linarith

theorem width {p : ℂ} (hp : 0 < p.im) : ‖p - conj p‖ = 2*p.im := by
  have he : p - conj p = ((2*p.im:ℝ):ℂ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]

theorem cayley_into {p z : ℂ} (hp : 0 < p.im) (hz : 0 < z.im) : cayley p z ∈ disk := by
  rw [disk,mem_ball_zero_iff,cayley,norm_div,div_lt_one (norm_pos_iff.mpr (lower_ne hp hz))]
  have hs : ‖z - p‖^2 < ‖z - conj p‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im]
    nlinarith [mul_pos hp hz]
  nlinarith [norm_nonneg (z-p),norm_nonneg (z-conj p)]

theorem cayley_at {p : ℂ} (hp : 0 < p.im) :
    HasDerivAt (cayley p) (1 / (p-conj p)) p := by
  have hn := lower_ne hp hp
  convert! ((hasDerivAt_id' p).sub_const p).div ((hasDerivAt_id' p).sub_const (conj p)) hn using 1
  field_simp
  ring

/-- A normalized uniformization of the component of 0. The inverse disk
chart, as well as the map on the component, are part of these data. -/
structure Uniformizes (K : Trace) (G : ℂ → ℂ) : Prop where
  base : 0 < (G 0).im
  diff : DifferentiableAt ℂ G 0
  onDisk : ∀ f, Admissible K f → DifferentiableOn ℂ (G ∘ f) disk ∧
    ∀ z ∈ disk, 0 < (G (f z)).im
  inverse : ∃ f, Admissible K f ∧ ∀ z ∈ disk, cayley (G 0) (G (f z)) = z

variable {K : Trace} {G f : ℂ → ℂ}

theorem Uniformizes.normalized (h : Uniformizes K G) (hf : Admissible K f) :
    DifferentiableOn ℂ ((cayley (G 0) ∘ G) ∘ f) disk ∧
      MapsTo ((cayley (G 0) ∘ G) ∘ f) disk disk := by
  obtain ⟨hd,hm⟩ := h.onDisk f hf
  exact ⟨(hd.sub (differentiableOn_const _)).div (hd.sub (differentiableOn_const _))
    (fun z hz => lower_ne h.base (hm z hz)),fun z hz => cayley_into h.base (hm z hz)⟩

theorem Uniformizes.radius (h : Uniformizes K G) :
    cr K * ‖deriv G 0‖ = 2 * (G 0).im := by
  obtain ⟨u,hu,hinv⟩ := h.inverse
  have hd := (cayley_at h.base).comp 0 h.diff.hasDerivAt
  have he : (cayley (G 0) ∘ G) ∘ u =ᶠ[𝓝 (0:ℂ)] id :=
    Eventually.mono (isOpen_ball.mem_nhds center_mem) (fun z hz => hinv z hz)
  have h₁ := he.deriv_eq
  rw [deriv_comp 0 (by rw [hu.center]; exact hd.differentiableAt)
    (hu.hol.differentiableAt (isOpen_ball.mem_nhds center_mem)),hu.center,hd.deriv,deriv_id] at h₁
  have hn := congrArg norm h₁
  simp only [norm_mul,norm_div,norm_one,width h.base] at hn
  rw [chart_radius hu (φ := cayley (G 0) ∘ G) hinv (fun _ => h.normalized) hd.differentiableAt]
  have hp := h.base
  field_simp at hn
  linarith

theorem Uniformizes.compare (h : Uniformizes K G) (hf : Admissible K f) {z : ℂ} (hz : z ∈ disk) :
    ‖G (f z) - G 0‖ * (1-‖z‖) ≤ ‖z‖ * (2 * (G 0).im) := by
  have hh := h.normalized hf
  have hl := Complex.norm_le_norm_of_mapsTo_ball hh.1 (fun w hw =>
    ball_subset_closedBall (hh.2 hw)) (by simp [hf.center,cayley_center])
    (mem_ball_zero_iff.mp hz)
  simp only [Function.comp_apply,cayley,norm_div] at hl
  have hs := (div_le_iff₀ (norm_pos_iff.mpr (lower_ne h.base ((h.onDisk f hf).2 z hz)))).mp hl
  have ht := norm_sub_le (G (f z) - G 0) (conj (G 0) - G 0)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (conj _),width h.base] at ht
  nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg z)]

end Thesis.Geometry

end
end

-- Source: Stage4/Bank.lean
/-! # The sign of a conformal map near a real boundary interval -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

/-- Across a real boundary arc, reflect the signed half-plane map
so it takes a positive value at a and avoids the nonpositive ray. -/
structure Across (F : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop where
  hol : DifferentiableOn ℂ F (ball a R)
  positive : ∃ b : ℝ, 0 < b ∧ F a = b
  slit : MapsTo F (ball a R) Complex.slitPlane

theorem Across.near {F : ℂ → ℂ} {a z : ℂ} {R : ℝ} (h : Across F a R) (hr : 0 < R)
    (hz : dist z a < R/8) : 0 < (F z).re := by
  let L := fun u => Complex.log (F (a+u))
  let D := fun u => -Complex.I * (L u - L 0)
  have hm : MapsTo (fun u => a+u) (ball 0 R) (ball a R) := by
    intro x hx
    simpa [mem_ball,dist_eq_norm] using hx
  have hl : DifferentiableOn ℂ L (ball 0 R) :=
    (h.hol.comp (by fun_prop) hm).clog (fun u hu => h.slit (hm hu))
  have hd : DifferentiableOn ℂ D (ball 0 R) :=
    (differentiableOn_const _).mul (hl.sub (differentiableOn_const _))
  obtain ⟨b,hb,he⟩ := h.positive
  have h0 : (L 0).im = 0 := by
    simp [L,he,Complex.log_im,Complex.arg_ofReal_of_nonneg hb.le]
  have h₁ (u) : (D u).re = (F (a+u)).arg := by
    simp [D,Complex.mul_re,Complex.sub_im,h0]
    exact Complex.log_im _
  have hh : MapsTo D (ball 0 R) {x | x.re ≤ π} := by
    intro u _
    rw [mem_ofPred_eq,h₁]
    exact (le_abs_self _).trans (Complex.abs_arg_le_pi _)
  rw [dist_eq_norm] at hz
  have hlt : ‖z-a‖ < R := by linarith
  have hc := Complex.borelCaratheodory_zero pi_pos hd hh hr
    (mem_ball_zero_iff.mpr hlt) (by simp [D])
  have hp : 2*π*‖z-a‖/(R-‖z-a‖) < π/2 := by
    rw [div_lt_iff₀ (sub_pos.mpr hlt)]
    nlinarith [mul_lt_mul_of_pos_left hz pi_pos]
  have harg := (Complex.abs_re_le_norm (D (z-a))).trans_lt (hc.trans_lt hp)
  rw [h₁,add_sub_cancel] at harg
  have hne : F z ≠ 0 :=
    Complex.slitPlane_ne_zero (h.slit (mem_ball.mpr (by rwa [dist_eq_norm])))
  have hcos := Real.cos_pos_of_mem_Ioo (show (F z).arg ∈ Ioo (-(π/2)) (π/2) from abs_lt.mp harg)
  rw [Complex.cos_arg hne] at hcos
  exact (div_pos_iff_of_pos_right (norm_pos_iff.mpr hne)).mp hcos

end Thesis.Geometry

end
end

-- Source: Stage4/Mark.lean
/-! # The pinned half-plane chart at i and the endpoint map -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

open scoped ComplexConjugate

def original (z : ℂ) := Complex.I * (1+z)/(1-z)
def move (r : ℝ) (z : ℂ) := 1 + (r:ℂ) * Complex.I * (1-z)/(1+z)

theorem at_zero : original 0 = Complex.I := by simp [original]

theorem original_deriv : HasDerivAt original (2*Complex.I) 0 := by
  convert! (((hasDerivAt_id' (0:ℂ)).const_add 1).const_mul Complex.I).div
    ((hasDerivAt_id' (0:ℂ)).const_sub 1) (by simp) using 1
  ring

theorem original_hol : DifferentiableOn ℂ original disk := by
  unfold original
  apply DifferentiableOn.div (by fun_prop) (by fun_prop)
  intro z hz
  apply sub_ne_zero.mpr
  rintro rfl
  simpa using mem_ball_zero_iff.mp hz

theorem original_pos {z : ℂ} (hz : z ∈ disk) : 0 < (original z).im := by
  have hn : 1-z ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    simpa using mem_ball_zero_iff.mp hz
  have hs : z.re*z.re + z.im*z.im < 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z]
  rw [original,Complex.div_im]
  have hp := Complex.normSq_pos.mpr hn
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.mul_re,Complex.add_re,
    Complex.one_re,Complex.sub_re,Complex.sub_im,Complex.one_im,Complex.add_im]
  rw [← sub_div]
  apply div_pos _ hp
  nlinarith

theorem original_inverse {z : ℂ} (hz : z ∈ disk) :
    cayley Complex.I (original z) = z := by
  have hn : 1-z ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    simpa using mem_ball_zero_iff.mp hz
  rw [cayley,div_eq_iff (lower_ne (by simp) (original_pos hz)),Complex.conj_I,original]
  field_simp
  ring

theorem move_eq {z : ℂ} (hz : z ∈ disk) (r : ℝ) :
    (original z - r)/original z = move r z := by
  have ho : original z ≠ 0 := fun h => by simpa [h] using original_pos hz
  have h₁ : 1-z ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    simpa using mem_ball_zero_iff.mp hz
  have h₂ : 1+z ≠ 0 := by
    intro h
    have he : z = -1 := by linear_combination h
    simpa [he] using mem_ball_zero_iff.mp hz
  rw [div_eq_iff ho,move,original]
  field_simp
  ring_nf
  simp [Complex.I_sq,sub_eq_add_neg]

theorem move_deriv (r : ℝ) : HasDerivAt (move r) (-2*r*Complex.I) 0 := by
  convert! ((((hasDerivAt_id' (0:ℂ)).const_sub 1).const_mul ((r:ℂ)*Complex.I)).div
    ((hasDerivAt_id' (0:ℂ)).const_add 1) (by simp)).const_add 1 using 1
  ring

theorem move_zero (r : ℝ) : move r 0 = 1 + (r:ℂ)*Complex.I := by simp [move]

/-- Holomorphic disks in the upper half-plane avoiding the pullback trace. -/
structure Pinned (K : Trace) (u : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ u disk
  center : u 0 = Complex.I
  upper : ∀ z ∈ disk, 0 < (u z).im
  avoid : ∀ z ∈ disk, cayley Complex.I (u z) ∉ hull K

def Rad (K : Trace) := sSup {d : ℝ | ∃ u, Pinned K u ∧ ‖deriv u 0‖ = d}

theorem Admissible.pinned {K : Trace} {f : ℂ → ℂ} (h : Admissible K f) :
    Pinned K (original ∘ f) ∧ ‖deriv (original ∘ f) 0‖ = 2 * ‖deriv f 0‖ := by
  have hd := (show HasDerivAt original (2*Complex.I) (f 0) by
    rw [h.center]; exact original_deriv).comp 0
      (h.hol.differentiableAt (isOpen_ball.mem_nhds center_mem)).hasDerivAt
  refine ⟨⟨original_hol.comp h.hol h.into, by rw [Function.comp_apply,h.center,at_zero],
    fun z hz => original_pos (h.into hz),?_⟩,by rw [hd.deriv]; simp⟩
  intro z hz
  rw [Function.comp_apply,original_inverse (h.into hz)]
  exact h.avoid z hz

theorem Pinned.bound {K : Trace} {u : ℂ → ℂ} (h : Pinned K u) : ‖deriv u 0‖ ≤ 2 * cr K := by
  have hp : 0 < Complex.I.im := by simp
  have ha : Admissible K (cayley Complex.I ∘ u) :=
    ⟨(h.hol.sub (differentiableOn_const _)).div (h.hol.sub (differentiableOn_const _))
      (fun z hz => lower_ne hp (h.upper z hz)),
      by rw [Function.comp_apply,h.center,cayley_center],
      fun z hz => cayley_into hp (h.upper z hz),h.avoid⟩
  have he := adm_le ha
  rw [deriv_comp 0 (by rw [h.center]; exact (cayley_at hp).differentiableAt)
    (h.hol.differentiableAt (isOpen_ball.mem_nhds center_mem)), h.center, (cayley_at hp).deriv,
    norm_mul,norm_div,norm_one,width hp,Complex.I_im] at he
  linarith

theorem factor_two (K : Trace) : Rad K = 2 * cr K := by
  let S := {d : ℝ | ∃ u, Pinned K u ∧ ‖deriv u 0‖ = d}
  have hb : ∀ d ∈ S, d ≤ 2 * cr K := by rintro _ ⟨u,hu,rfl⟩; exact hu.bound
  obtain ⟨f,hf,-⟩ := zero_size K
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨_,_,hf.pinned.1,rfl⟩) hb) ?_
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine csSup_le ⟨_,zero_size K⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← hu.pinned.2]
  exact le_csSup (show BddAbove S from ⟨_,hb⟩) ⟨_,hu.pinned.1,rfl⟩

end Thesis.Geometry

end
end

-- Source: Stage4/Slit.lean
/-! # Ordinary chordal cuts in the pinned disk -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace Thesis.Chordal
namespace Thesis.Geometry

def boundary (x : ℝ) := cayley Complex.I x

/-- Approach a boundary point from the component of 0 by analytic disks. -/
def Access (K : Trace) (a : ℂ) : Prop :=
  ∀ δ > 0, ∃ f, Admissible K f ∧ ∃ z ∈ disk, dist (f z) a < δ

def Encloses (r : ℝ) (K : Trace) := ∃ x ∈ Ioo 0 r, Access K (boundary x)
def Exterior (r : ℝ) (K : Trace) := ∃ x, (x < 0 ∨ r < x) ∧ Access K (boundary x)

def mark (r : ℝ) := 1 + (r:ℂ)*Complex.I

/-- Evaluation of the time-n mapping-out function and its spatial derivative. -/
structure AtMark (r : ℝ) (p : Point) (u : ℂ → ℂ) : Prop where
  analytic : DifferentiableAt ℂ u (mark r)
  real : (u (mark r)).re = H p
  imag : (u (mark r)).im = Y p
  jac : ‖deriv u (mark r)‖ = J p

def shifted (g r : ℝ) (p : Point) (u : ℂ → ℂ) (z : ℂ) :=
  u (move r z) - ((g * W p : ℝ):ℂ)

variable {g r : ℝ} {p : Point} {u : ℂ → ℂ}

theorem AtMark.re (h : AtMark r p u) (g : ℝ) : (shifted g r p u 0).re = X g p := by
  simp only [shifted,move_zero,Complex.sub_re,Complex.ofReal_re,X,← h.real,mark]

theorem AtMark.im (h : AtMark r p u) (g : ℝ) : (shifted g r p u 0).im = Y p := by
  simp only [shifted,move_zero,Complex.sub_im,Complex.ofReal_im,sub_zero,← h.imag,mark]

theorem AtMark.spatial (h : AtMark r p u) (hr : 0 < r) (g : ℝ) :
    ‖deriv (shifted g r p u) 0‖ = 2*r*J p := by
  have hd : DifferentiableAt ℂ u (move r 0) := by rw [move_zero]; exact h.analytic
  have he := (hd.hasDerivAt.comp 0 (move_deriv r)).sub_const ((g * W p : ℝ):ℂ)
  rw [show deriv (shifted g r p u) 0 = _ from he.deriv, norm_mul,move_zero,
      show 1+(r:ℂ)*Complex.I = mark r from rfl,h.jac,norm_mul,norm_mul,norm_neg,
      Complex.norm_I,show ‖(2:ℂ)‖ = 2 by simp,Complex.norm_real,Real.norm_eq_abs, abs_of_pos hr]
  ring

theorem AtMark.ratio (h : AtMark r p u) (hr : 0 < r) (hj : 0 < J p) {K : Trace}
    (hu : Uniformizes K (shifted g r p u)) :
    cr K = Y p / (r * J p) := by
  have hh := hu.radius
  rw [h.spatial hr g,h.im] at hh
  apply (eq_div_iff (by positivity)).mpr
  linarith

/-- Geometric hypotheses on a single chordal cut. The boundary hypotheses
are reflection across the two open real arcs, uniformly in n at each
fixed boundary point. No limiting angle or radius is specified. -/
structure Slit (g r : ℝ) (z : ℝ → Point) (K : Trace) (Kₙ : ℕ → Trace)
    (u : ℕ → ℂ → ℂ) : Prop where
  observed : ∀ n : ℕ, AtMark r (z n) (u n)
  conformal : ∀ n : ℕ, Uniformizes (Kₙ n) (shifted g r (z n) (u n))
  included : ∀ n, hull (Kₙ n) ⊆ hull K
  complete : Tendsto Kₙ atTop (𝓝 K)
  sides : Encloses r K ∨ Exterior r K
  free : ∀ x ∈ Ioo 0 r, ∃ R > 0, ∀ n : ℕ,
    Across (fun a => -shifted g r (z n) (u n) a) (boundary x) R
  fixed : ∀ x, x < 0 ∨ r < x → ∃ R > 0, ∀ n : ℕ,
    Across (shifted g r (z n) (u n)) (boundary x) R

variable {z : ℝ → Point} {K : Trace} {Kₙ : ℕ → Trace} {maps : ℕ → ℂ → ℂ}

theorem Slit.radius (h : Slit g r z K Kₙ maps) (hr : 0 < r) (hz : Orbit g r z) :
    cr K = ⨅ n : ℕ, Chordal.ratio r (z n) := by
  have ht := cr_continuous.continuousAt.tendsto.comp h.complete
  apply tendsto_nhds_unique ht
  apply ((hz.ratio_limit hr).comp tendsto_natCast_atTop_atTop).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply]
  rw [hz.ratio_eq hr (Nat.cast_nonneg _),
    (h.observed n).ratio hr (hz.jac n (Nat.cast_nonneg n)) (h.conformal n)]

theorem Slit.control (h : Slit g r z K Kₙ maps) {f : ℂ → ℂ} (hf : Admissible K f)
    {v : ℂ} (hv : v ∈ disk) (n : ℕ) :
    |(shifted g r (z n) (maps n) (f v)).re - X g (z n)| ≤ 2 * ‖v‖ / (1-‖v‖) * Y (z n) := by
  have hf' : Admissible (Kₙ n) f :=
    ⟨hf.hol,hf.center,hf.into,fun a ha hm => hf.avoid a ha (h.included n hm)⟩
  have ht := (h.conformal n).compare hf' hv
  rw [(h.observed n).im] at ht
  rw [← (h.observed n).re g,← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr (mem_ball_zero_iff.mp hv))]
  linarith

end Thesis.Geometry

end
end

-- Source: Stage4/Enclosure.lean
/-! # Geometric enclosure and the eventual Loewner side agree -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace Thesis.Chordal MeasureTheory
namespace Thesis.Geometry

variable {g r : ℝ} {z : ℝ → Point} {K : Trace} {Kₙ : ℕ → Trace} {maps : ℕ → ℂ → ℂ}

theorem free_interval {r x : ℝ} (hr : 0 < r) :
    (x-r)/x < 0 ↔ x ∈ Ioo 0 r := by
  rw [div_neg_iff]
  constructor
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩) <;> constructor <;> linarith
  · exact fun h => Or.inr ⟨sub_neg.mpr h.2,h.1⟩

theorem Slit.exclude_free (h : Slit g r z K Kₙ maps) (hz : Orbit g r z)
    (ht : Tendsto (fun t => theta g (z t)) atTop (𝓝 0)) : ¬ Encloses r K := by
  rintro ⟨x,hx,ha⟩
  obtain ⟨R,hR,he⟩ := h.free x hx
  obtain ⟨f,hf,v,hv,hv'⟩ := ha (R/8) (by positivity)
  let C := 2 * ‖v‖ / (1-‖v‖)
  have hh : 0 < π/2 - arctan C := sub_pos.mpr (arctan_lt_pi_div_two _)
  obtain ⟨n,hn⟩ := ((ht.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hh)).exists
  change π/2 - arctan (X g (z n) / Y (z n)) < π/2 - arctan C at hn
  have hb := (lt_div_iff₀ (hz.height n (Nat.cast_nonneg n))).mp
    (arctan_lt_arctan_iff.mp ((sub_lt_sub_iff_left _).mp hn))
  have hn' := (he n).near hR hv'
  rw [Complex.neg_re] at hn'
  have hle := (abs_le.mp (h.control hf hv n)).1
  unfold C at hb
  linarith

theorem Slit.exclude_fixed (h : Slit g r z K Kₙ maps) (hz : Orbit g r z)
    (ht : Tendsto (fun t => theta g (z t)) atTop (𝓝 π)) : ¬ Exterior r K := by
  rintro ⟨x,hx,ha⟩
  obtain ⟨R,hR,he⟩ := h.fixed x hx
  obtain ⟨f,hf,v,hv,hv'⟩ := ha (R/8) (by positivity)
  let C := 2 * ‖v‖ / (1-‖v‖)
  have hh : π/2 - arctan (-C) < π := by linarith [neg_pi_div_two_lt_arctan (-C)]
  obtain ⟨n,hn⟩ := ((ht.comp tendsto_natCast_atTop_atTop).eventually (lt_mem_nhds hh)).exists
  change π/2 - arctan (-C) < π/2 - arctan (X g (z n) / Y (z n)) at hn
  have hb := (div_lt_iff₀ (hz.height n (Nat.cast_nonneg n))).mp
    (arctan_lt_arctan_iff.mp ((sub_lt_sub_iff_left _).mp hn))
  have hle := (abs_le.mp (h.control hf hv n)).2
  unfold C at hb
  linarith [(he n).near hR hv']

/-- An unparametrized slit trace realized by the given marked-point flow. -/
def Realized (g r : ℝ) (z : ℝ → Point) (K : Trace) : Prop :=
  ∃ Kₙ maps, Slit g r z K Kₙ maps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Chain Ω} {trace : Ω → Trace}

theorem identify (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) (h : System P g r e)
    (ht : ∀ᵐ w ∂P, Realized g r (fun t => e.point t w) (trace w)) :
    ∀ᵐ w ∂P, (Encloses r (trace w) ↔ w ∈ left g e) ∧
      Rad (trace w) / 2 = terminal r e w := by
  filter_upwards [h.equation,h.ends hg hg' hr,ht] with w hw he hi
  obtain ⟨Kₙ,u,hs⟩ := hi
  refine ⟨?_,by rw [factor_two,hs.radius hr hw]; unfold terminal; ring⟩
  rcases he with ⟨he,ht,-⟩|⟨he,ht,-⟩
  · exact iff_of_true (hs.sides.resolve_right (hs.exclude_fixed hw ht)) he
  · exact iff_of_false (hs.exclude_free hw ht) he

end Thesis.Geometry

end
end

-- Source: Stage4/Bubble.lean
/-! # The radius formula for every weak limit of the conditioned slit traces -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory Thesis.Chordal Thesis.Radius
namespace Thesis.Geometry

open scoped ENNReal

instance traceMeasurable : MeasurableSpace Trace := borel Trace
instance traceBorel : BorelSpace Trace := ⟨rfl⟩

def event {Ω : Type*} (r : ℝ) (K : Ω → Trace) := {w | Encloses r (K w)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g r : ℝ} {e : Chain Ω} {K : Ω → Trace}

/-- Input from the construction of ordinary chordal SLE at separation r. -/
structure Chord (P : Measure Ω) (g r : ℝ) (e : Chain Ω) (K : Ω → Trace) : Prop where
  system : System P g r e
  measurable : Measurable K
  paths : ∀ᵐ w ∂P, Realized g r (fun t => e.point t w) (K w)

theorem Chord.agree (h : Chord P g r e K) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    event r K =ᵐ[P] left g e :=
  (identify hg hg' hr h.system h.paths).mono fun _ hw => hw.1

theorem Chord.map_radius (h : Chord P g r e K) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ((cond P (event r K)).map K).map cr = law P g r e := by
  have he := h.agree hg hg' hr
  rw [Measure.map_map cr_continuous.measurable h.measurable,law,ProbabilityTheory.cond,ProbabilityTheory.cond,
    Measure.restrict_congr_set he,measure_congr he]
  apply Measure.map_congr
  apply Filter.Eventually.filter_mono (cond_absolutelyContinuous (s := left g e) (μ := P)).ae_le
  filter_upwards [identify hg hg' hr h.system h.paths] with w hw
  simpa [factor_two] using hw.2

theorem Chord.mass (h : Chord P g r e K) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    (P (event r K)).toReal = scale g (arctan r) / scale g π ∧ 0 < P (event r K) := by
  rw [measure_congr (h.agree hg hg' hr)]
  exact h.system.scale_mass hg hg' hr

def conditioned (P : Measure Ω) (K : ℝ → Ω → Trace) (r : ℝ) : Measure Trace :=
  (cond P (event r (K r))).map (K r)

/-- Weak convergence on traces, expressed by bounded continuous tests. -/
def WeakTraces (ν : ℝ → Measure Trace) (μ : Measure Trace) : Prop :=
  ∀ f : Trace → ℝ, Continuous f → (∃ C : ℝ, ∀ K, ‖f K‖ ≤ C) →
    Tendsto (fun r => ∫ K, f K ∂ν r) (𝓝[>] (0:ℝ)) (𝓝 (∫ K, f K ∂μ))

variable {E : ℝ → Chain Ω} {S : ℝ → Ω → Trace} {μ : Measure Trace} [IsProbabilityMeasure μ]

theorem limit_law (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Chord P g r (E r) (S r))
    (hl : WeakTraces (conditioned P S) μ) : LimitLaw g (μ.map cr) := by
  obtain ⟨ρ,hρ,-⟩ := limit_exists_unique hg hg'
  have := hρ.prob
  have hμ : IsProbabilityMeasure (μ.map cr) :=
    ⟨by rw [Measure.map_apply cr_continuous.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hs : ∀ᵐ y ∂μ.map cr, y ∈ Angle.unit :=
    (ae_map_iff cr_continuous.measurable.aemeasurable measurableSet_Icc).mpr
      (Eventually.of_forall cr_unit)
  have he : μ.map cr = ρ := by
    apply Angle.unique_on_unit hs (hρ.support.mono fun _ hy => Ioc_subset_Icc_self hy)
    intro f hf
    have ha : Continuous (f ∘ cr) := hf.comp_continuous cr_continuous cr_unit
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have ht := hl _ ha ⟨C,fun k => hC _ (cr_unit k)⟩
    have hc := convergence hg hg' (h.mono fun _ hh => hh.system) hρ f hf
    rw [integral_map cr_continuous.measurable.aemeasurable
      (Angle.continuous_test hs hf).aestronglyMeasurable]
    apply tendsto_nhds_unique ht
    apply hc.congr'
    filter_upwards [h,self_mem_nhdsWithin] with r hr hp
    have := hr.system.prob hg hg' hp
    have hm := hr.map_radius hg hg' hp
    have hi := (Angle.continuous_test (hr.system.support hp) hf).aestronglyMeasurable
    change (∫ y, f y ∂law P g r (E r)) = _
    rw [← hm] at hi ⊢
    exact integral_map cr_continuous.measurable.aemeasurable hi
  rw [he]
  exact hρ

/-- Revised Proposition 1.1.5 for a distribution of enclosing bubble traces
arising as a conditional weak limit of the stated chordal data. -/
theorem proposition_1_1_5 (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Chord P g r (E r) (S r))
    (hl : WeakTraces (conditioned P S) μ) (a : ℝ) :
    (∫⁻ K, ENNReal.ofReal ((Rad K / 2) ^ (2 * delta g a - 2)) ∂μ) =
      if g / 2 < a ∧ a < Q g + 2/g then
        ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
          Real.Gamma (8/g^2-1))
      else ∞ := by
  have he := (limit_law hg hg' h hl).formula hg hg' a
  rw [lintegral_map' (by fun_prop) cr_continuous.measurable.aemeasurable] at he
  simpa only [factor_two,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using he

end Thesis.Geometry

end
end

-- Source: Stage4/Winding.lean
/-! # Winding is locally constant modulo increasing time changes -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

/-- The chord is closed by the boundary interval. At zero separation
the closing interval degenerates to the root. -/
structure Loop where
  path : unitInterval → ℂ
  continuous : Continuous path
  closed : path 0 = path 1
  trace : Trace
  image : range path = hull trace

/-- A periodic logarithm is exactly the obstruction to nonzero winding. -/
def Lift (p : unitInterval → ℂ) : Prop :=
  ∃ L : unitInterval → ℂ, Continuous L ∧ L 0 = L 1 ∧ ∀ t, Complex.exp (L t) = p t

def Winds (c : Loop) := ¬ Lift c.path

def Large (c : Loop) := ∃ t, ‖1-c.path t‖ < 2*‖1+c.path t‖

theorem Loop.away (c : Loop) (t : unitInterval) : c.path t ≠ 0 := by
  intro he
  apply c.trace.2.1
  change (0:ℂ) ∈ hull c.trace
  rw [← c.image]
  exact ⟨t,he⟩

theorem large_iff {z : ℂ} (hz : z ≠ 1) : ‖1-z‖ < 2*‖1+z‖ ↔ 1/2 < ‖original z‖ := by
  rw [original,norm_div,norm_mul,Complex.norm_I,one_mul,
    lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))]
  constructor <;> intro h <;> linarith

theorem Winds.large {c : Loop} (h : Winds c) : Large c := by
  by_contra hn
  have hs (t : unitInterval) : -c.path t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.neg_re,neg_pos]
    by_contra! ht
    have he : ‖1-c.path t‖ ≤ ‖1+c.path t‖ := by
      have hh : ‖1-c.path t‖^2 ≤ ‖1+c.path t‖^2 := by
        simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
          Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
        linarith
      nlinarith [norm_nonneg (1-c.path t),norm_nonneg (1+c.path t)]
    have hp : 0 < ‖1+c.path t‖ := norm_pos_iff.mpr (fun h0 => by
      have hr := congrArg Complex.re h0; simp at hr; linarith)
    exact hn ⟨t,by linarith⟩
  apply h
  refine ⟨fun t => Complex.log (-c.path t) + π * Complex.I,
    (c.continuous.neg.clog hs).add continuous_const,by simp only [c.closed],?_⟩
  intro t
  rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hs t)),
    Complex.exp_pi_mul_I]
  simp

def Near (c d : Loop) (δ : ℝ) : Prop :=
  ∃ σ : unitInterval ≃ₜ unitInterval, σ 0 = 0 ∧ σ 1 = 1 ∧
    ∀ t, dist (c.path t) (d.path (σ t)) < δ

theorem Near.symm {c d : Loop} {δ : ℝ} (h : Near c d δ) : Near d c δ := by
  obtain ⟨σ,h₀,h₁,hs⟩ := h
  refine ⟨σ.symm,σ.symm_apply_eq.mpr h₀.symm,σ.symm_apply_eq.mpr h₁.symm,?_⟩
  intro t
  rw [dist_comm]
  simpa using hs (σ.symm t)

theorem Near.traces {c d : Loop} {δ : ℝ} (h : Near c d δ) (hd : 0 < δ) :
    dist c.trace d.trace ≤ δ := by
  obtain ⟨σ,-,-,hs⟩ := h
  change hausdorffDist (hull c.trace) (hull d.trace) ≤ δ
  rw [← c.image,← d.image]
  apply hausdorffDist_le_of_mem_dist hd.le
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,mem_range_self (σ t),(hs t).le⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,mem_range_self (σ.symm t),by rw [dist_comm]; simpa using (hs (σ.symm t)).le⟩

theorem Near.transfer {c d : Loop} {δ : ℝ} (h : Near c d δ)
    (hb : ∀ t, δ ≤ ‖c.path t‖) (hl : Lift c.path) : Lift d.path := by
  obtain ⟨σ,h₀,h₁,hs⟩ := h
  obtain ⟨L,hL,he,hex⟩ := hl
  let A := fun t => d.path (σ t) / c.path t
  have ha (t) : A t ∈ Complex.slitPlane := by
    have hi : ‖A t - 1‖ < 1 := by
      rw [show A t - 1 = (d.path (σ t) - c.path t) / c.path t by
        rw [sub_div,div_self (c.away t)],norm_div,div_lt_one (norm_pos_iff.mpr (c.away t)),
        ← dist_eq_norm,dist_comm]
      exact (hs t).trans_le (hb t)
    have hle := Complex.abs_re_le_norm (A t - 1)
    rw [Complex.sub_re,Complex.one_re] at hle
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [neg_le_abs ((A t).re - 1)]))
  have hc : Continuous A := (d.continuous.comp σ.continuous).div c.continuous (c.away)
  have hr : A 0 = A 1 := by simp only [A,h₀,h₁,c.closed,d.closed]
  refine ⟨(fun t => L t + Complex.log (A t)) ∘ σ.symm,
    (hL.add (hc.clog ha)).comp σ.symm.continuous,?_,?_⟩
  · simp only [Function.comp_apply,σ.symm_apply_eq.mpr h₀.symm,σ.symm_apply_eq.mpr h₁.symm,he,hr]
  · intro t
    rw [Function.comp_apply,Complex.exp_add,hex,Complex.exp_log (Complex.slitPlane_ne_zero (ha _))]
    simp only [A,σ.apply_symm_apply,mul_div_cancel₀ _ (c.away _)]

theorem stable_winding (c : Loop) : ∃ δ > 0, ∀ d, Near c d δ → (Winds d ↔ Winds c) := by
  obtain ⟨δ,hd,ha⟩ := gap_at_origin c.trace
  have hb (t) := ha (c.path t) (by rw [← c.image]; exact mem_range_self t)
  refine ⟨δ,hd,fun d h => not_congr ⟨h.symm.transfer ?_,h.transfer (fun t => by linarith [hb t])⟩⟩
  intro t
  obtain ⟨σ,-,-,hs⟩ := h.symm
  have hh := hs t
  rw [dist_comm,dist_eq_norm] at hh
  linarith [hb (σ t),norm_le_norm_sub_add (c.path (σ t)) (d.path t)]

end Thesis.Geometry

end
end

-- Source: Stage4/Mixed.lean
/-! # Differentiating a holomorphic flow in space and real time -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

variable {f v : ℝ → ℂ → ℂ} {t : ℝ} {D : Set ℂ}

theorem quotient_bound {u d : ℝ → ℂ} {s δ C : ℝ} (ht : s ≠ t)
    (hδ : 0 < δ) (hs : s ∈ ball t δ)
    (hd : ∀ a ∈ ball t δ, HasDerivAt u (d a) a)
    (hb : ∀ a ∈ ball t δ, dist (d a) (d t) < C) :
    dist (d t) (slope u t s) ≤ C := by
  have hh (a) (ha : a ∈ ball t δ) :
      HasDerivAt (fun x => u x - x • d t) (d a - d t) a := by
    simpa only [one_smul] using (hd a ha).fun_sub ((hasDerivAt_id' a).smul_const (d t))
  have he := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hh a ha).hasDerivWithinAt)
    (fun a ha => by rw [← dist_eq_norm]; exact (hb a ha).le)
    (mem_ball_self hδ) hs
  rw [dist_comm,dist_eq_norm,slope_def_module]
  have hn := sub_ne_zero.mpr ht
  have hi : (s-t)⁻¹ • (u s-u t) - d t =
      (s-t)⁻¹ • ((u s - s • d t) - (u t - t • d t)) := by
    rw [show u s - s • d t - (u t - t • d t) = u s - u t - (s-t) • d t by
      rw [sub_smul]; abel,smul_sub _ (u s - u t),inv_smul_smul₀ hn]
  rw [hi,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_comm]
  exact he

theorem space_time {a : ℂ} (ho : IsOpen D) (ha : a ∈ D)
    (hh : ∀ᶠ s in 𝓝 t, DifferentiableOn ℂ (f s) D ∧
      ∀ z ∈ D, HasDerivAt (fun x => f x z) (v s z) s)
    (hc : ∀ z ∈ D, ContinuousAt (fun p : ℝ × ℂ => v p.1 p.2) (t,z)) :
    HasDerivAt (fun x => deriv (f x) a) (deriv (v t) a) t := by
  let F := fun s z => slope (fun x => f x z) t s
  have ht : DifferentiableOn ℂ (f t) D := hh.self_of_nhds.1
  have hl : TendstoLocallyUniformlyOn F (v t) (𝓝[≠] t) D := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε z hz
    have hsnd : Tendsto (fun p : ℝ × ℂ => (t,p.2)) (𝓝 (t,z)) (𝓝 (t,z)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd
    have hv : ContinuousAt (fun p : ℝ × ℂ => v p.1 p.2 - v t p.2) (t,z) :=
      (hc z hz).sub (show ContinuousAt (fun p : ℝ × ℂ => v t p.2) (t,z) from
        (hc z hz).tendsto.comp hsnd)
    have hp : ∀ᶠ p : ℝ × ℂ in 𝓝 (t,z), dist (v p.1 p.2) (v t p.2) < ε/2 := by
      simpa only [dist_eq_norm,sub_self,norm_zero] using
        hv.norm.tendsto.eventually (gt_mem_nhds (by simpa using half_pos hε :
          ‖v t z - v t z‖ < ε/2))
    rw [nhds_prod_eq] at hp
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hp
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hA hh)
    refine ⟨B ∩ D,inter_mem (mem_nhdsWithin_of_mem_nhds hB) self_mem_nhdsWithin,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)]
      with s hs hst
    intro w hw
    refine lt_of_le_of_lt (quotient_bound (u := fun x => f x w) (d := fun x => v x w)
      hs hδ hst (fun x hx => (hd hx).2.2 w hw.2)
      (fun x hx => hAB (show (x,w) ∈ A ×ˢ B from ⟨(hd hx).1,hw.1⟩))) (half_lt_self hε)
  have hd (s) (hs : DifferentiableOn ℂ (f s) D) :
      DifferentiableOn ℂ (F s) D ∧ deriv (F s) a = slope (fun x => deriv (f x) a) t s := by
    have he : F s = fun z => (((s-t)⁻¹:ℝ):ℂ) * (f s z - f t z) := by
      funext z
      rw [show F s z = _ from slope_def_module (fun x => f x z) t s, Complex.real_smul]
    rw [he]
    have h := ((hs.differentiableAt (ho.mem_nhds ha)).hasDerivAt.sub
      (ht.differentiableAt (ho.mem_nhds ha)).hasDerivAt).const_mul (((s-t)⁻¹:ℝ):ℂ)
    exact ⟨(differentiableOn_const _).mul (hs.sub ht),by
      rw [slope_def_module,Complex.real_smul]; exact h.deriv⟩
  have hh' := hh.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  rw [hasDerivAt_iff_tendsto_slope]
  exact ((hl.deriv (hh'.mono fun s hs => (hd s hs.1).1) ho).tendsto_at ha).congr'
    (hh'.mono fun s hs => (hd s hs.1).2)

end Thesis.Geometry

end
end

-- Source: Stage4/Evolution.lean
/-! # From the complex Loewner equation to the marked point and its derivative -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace Thesis.Chordal
namespace Thesis.Geometry

open scoped ComplexConjugate

def velocity (g : ℝ) (b : ℝ → ℝ) (u : ℝ → ℂ → ℂ) (t : ℝ) (a : ℂ) :=
  2 / (u t a - ((g*b t : ℝ):ℂ))

/-- The forward equation on a space-time neighborhood of the marked point.
Only ordinary time differentiation of the map is required. -/
structure Evolution (g r : ℝ) (b : ℝ → ℝ) (u : ℝ → ℂ → ℂ) : Prop where
  initial : u 0 = id
  height : ∀ t, 0 ≤ t → 0 < (u t (mark r)).im
  regular : ∀ t, 0 ≤ t → deriv (u t) (mark r) ≠ 0
  tube : ∀ t, 0 < t → ∃ D : Set ℂ, IsOpen D ∧ mark r ∈ D ∧
    (∀ᶠ s in 𝓝 t, DifferentiableOn ℂ (u s) D ∧
      ∀ z ∈ D, HasDerivAt (fun x => u x z) (velocity g b u s z) s) ∧
    (∀ z ∈ D, ContinuousAt (fun p : ℝ × ℂ => velocity g b u p.1 p.2) (t,z))

def observation (r b : ℝ) (f : ℂ → ℂ) : Point :=
  (((f (mark r)).re,(f (mark r)).im,‖deriv f (mark r)‖),b)

variable {g r t : ℝ} {b : ℝ → ℝ} {u : ℝ → ℂ → ℂ}

theorem Evolution.time (h : Evolution g r b u) (ht : 0 < t) :
    HasDerivAt (fun x => u x (mark r)) (velocity g b u t (mark r)) t := by
  obtain ⟨D,-,ha,hd,-⟩ := h.tube t ht
  exact hd.self_of_nhds.2 _ ha

theorem Evolution.variation (h : Evolution g r b u) (ht : 0 < t) :
    HasDerivAt (fun x => deriv (u x) (mark r))
      (-2 * deriv (u t) (mark r) / (u t (mark r) - ((g*b t : ℝ):ℂ))^2) t := by
  obtain ⟨D,ho,ha,hd,hc⟩ := h.tube t ht
  have hv := space_time ho ha hd hc
  have hu := (hd.self_of_nhds.1.differentiableAt (ho.mem_nhds ha)).hasDerivAt
  have hn : u t (mark r) - ((g*b t : ℝ):ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    simpa [he] using h.height t ht.le
  have he : HasDerivAt (velocity g b u t)
      (-2 * deriv (u t) (mark r) / (u t (mark r) - ((g*b t : ℝ):ℂ))^2) (mark r) := by
    convert! (hasDerivAt_const (mark r) (2:ℂ)).div
      (hu.sub_const ((g*b t : ℝ):ℂ)) hn using 1
    ring
  rwa [he.deriv] at hv

theorem modulus_deriv {f : ℝ → ℂ} {Z : ℂ} (hh : f t ≠ 0)
    (hd : HasDerivAt f (-2 * f t / Z^2) t) :
    HasDerivAt (fun x => ‖f x‖)
      (-2 * ‖f t‖ * (Z.re^2 - Z.im^2) / (Z.re^2 + Z.im^2)^2) t := by
  have hp := norm_pos_iff.mpr hh
  have h := hd.norm_sq.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _),Complex.inner] at h
  rw [show -2 * f t / Z^2 * conj (f t) = (-2:ℂ) * ↑(Complex.normSq (f t)) / Z^2 by
    rw [← Complex.mul_conj]; ring, Complex.div_re,map_pow,Complex.normSq_eq_norm_sq (f t),
    Complex.normSq_apply Z] at h
  simp [pow_two Z,Complex.mul_re,Complex.mul_im,-Complex.ofReal_pow] at h
  convert! h using 1
  field_simp

theorem Evolution.orbit (h : Evolution g r b u) (hb : b 0 = 0)
    (hc : Continuous (fun s => observation r (b s) (u s))) :
    Orbit g r (fun s => observation r (b s) (u s)) := by
  refine ⟨hc,by simp [observation,h.initial,hb,mark], h.height,
    fun s hs => norm_pos_iff.mpr (h.regular s hs),?_,?_,?_⟩
  · intro s hs
    convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.time hs) using 1
    simp [vx,velocity,Complex.div_re,Complex.normSq_apply,X,H,Y,W,observation,pow_two]
  · intro s hs
    convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h.time hs) using 1
    simp [vy,velocity,Complex.div_im,Complex.normSq_apply,X,H,Y,W,observation,pow_two]
    ring
  · intro s hs
    have hh := modulus_deriv (f := fun x => deriv (u x) (mark r)) (h.regular s hs.le)
      (h.variation hs)
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hh
    exact hh

end Thesis.Geometry

end
end

-- Source: Stage4/Forward.lean
/-! # The original complex maps and Brownian driver -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory Thesis.Chordal Thesis.Sampling Thesis.Radius
namespace Thesis.Geometry

open scoped NNReal ENNReal

structure Flow (Ω : Type*) where
  B : ℝ≥0 → Ω → ℝ
  maps : ℝ → Ω → ℂ → ℂ

variable {Ω : Type*}

def Flow.chain (d : Flow Ω) (r : ℝ) : Chain Ω where
  driver := d.B
  coords t w := ((d.maps t w (mark r)).re,(d.maps t w (mark r)).im,
    ‖deriv (d.maps t w) (mark r)‖)

def Flow.normalized (d : Flow Ω) (g r : ℝ) (w : Ω) (n : ℕ) :=
  shifted g r ((d.chain r).point n w) (d.maps n w)

/-- Geometry of the actual mapping-out functions along one sample. -/
structure Cut (d : Flow Ω) (g r : ℝ) (w : Ω) (K : Trace) (Kₙ : ℕ → Trace) : Prop where
  equation : Evolution g r (fun t => raw d.B t w) (fun t => d.maps t w)
  slitMap : ∀ n, Uniformizes (Kₙ n) (d.normalized g r w n)
  included : ∀ n, hull (Kₙ n) ⊆ hull K
  complete : Tendsto Kₙ atTop (𝓝 K)
  sides : Encloses r K ∨ Exterior r K
  free : ∀ x ∈ Ioo 0 r, ∃ R > 0, ∀ n, Across (fun a => -d.normalized g r w n a) (boundary x) R
  fixed : ∀ x, x < 0 ∨ r < x → ∃ R > 0, ∀ n, Across (d.normalized g r w n) (boundary x) R

variable {g r : ℝ} {d : Flow Ω}

theorem Cut.slit {w : Ω} {K : Trace} {Kₙ : ℕ → Trace} (h : Cut d g r w K Kₙ) :
    Slit g r (fun t => (d.chain r).point t w) K Kₙ (fun n => d.maps n w) := by
  refine ⟨fun n => ⟨?_,rfl,rfl,rfl⟩,h.slitMap,h.included,h.complete,h.sides,h.free,h.fixed⟩
  exact differentiableAt_of_deriv_ne_zero (h.equation.regular n (Nat.cast_nonneg _))

variable [m : MeasurableSpace Ω] {P : Measure Ω} {K : Ω → Trace}

/-- A chordal sample with a continuous adapted marked evaluation. -/
structure Forward (P : Measure Ω) (g r : ℝ) (d : Flow Ω) (K : Ω → Trace) : Prop where
  measurable : ∀ t, Measurable (d.B t)
  driver : IsBrownianReal d.B P
  continuous : ∀ w, Continuous (fun t => (d.chain r).point t w)
  adapted : StronglyAdapted (past d.B measurable) (d.chain r).point
  trace : Measurable K
  cuts : ∀ᵐ w ∂P, ∃ Kₙ, Cut d g r w (K w) Kₙ

theorem Forward.chord (h : Forward P g r d K) : Chord P g r (d.chain r) K := by
  refine ⟨⟨h.measurable,h.driver,h.continuous,h.adapted,?_⟩,h.trace,?_⟩
  · filter_upwards [h.driver.eval_zero_ae_eq_zero,h.cuts] with w hb hw
    obtain ⟨_,he⟩ := hw
    exact he.equation.orbit (by simpa [raw] using hb) (h.continuous w)
  · filter_upwards [h.cuts] with w hw
    obtain ⟨Kₙ,he⟩ := hw
    exact ⟨Kₙ,_,he.slit⟩

theorem forward_radius [IsProbabilityMeasure P] {D : ℝ → Flow Ω} {S : ℝ → Ω → Trace}
    {μ : Measure Trace} [IsProbabilityMeasure μ]
    (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Forward P g r (D r) (S r))
    (hl : WeakTraces (conditioned P S) μ) (a : ℝ) :
    (∫⁻ K, ENNReal.ofReal ((Rad K / 2) ^ (2 * delta g a - 2)) ∂μ) =
      if g / 2 < a ∧ a < Q g + 2/g then
        ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
          Real.Gamma (8/g^2-1))
      else ∞ :=
  proposition_1_1_5 (E := fun r => (D r).chain r) hg hg' (h.mono fun _ hh => hh.chord) hl a

end Thesis.Geometry

end
end

-- Source: Stage4/Coalescence.lean
/-! # Conditioning on nonzero winding in the curve limit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory Thesis.Radius
namespace Thesis.Geometry

open scoped ENNReal
open Classical

/-- Continuity modulo endpoint-preserving changes of time on closed curves. -/
def CurveTest (f : Loop → ℝ) : Prop :=
  (∃ C : ℝ, ∀ c, ‖f c‖ ≤ C) ∧
  ∀ c, ∀ ε > 0, ∃ δ > 0, ∀ d, Near c d δ → dist (f c) (f d) < ε

def select (f : Trace → ℝ) (c : Loop) := if Winds c then f c.trace else 0

theorem select_test {f : Trace → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ K, ‖f K‖ ≤ C) :
    CurveTest (select f) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨⟨|C|,fun c => ?_⟩,?_⟩
  · unfold select
    split
    · exact (hC c.trace).trans (le_abs_self C)
    · simp
  intro c ε hε
  obtain ⟨i,hi,ha⟩ := stable_winding c
  obtain ⟨j,hj,hh⟩ := Metric.continuous_iff.mp hf c.trace ε hε
  refine ⟨min i (j/2),lt_min hi (half_pos hj),?_⟩
  intro d hd
  obtain ⟨σ,h₀,h₁,hσ⟩ := hd
  have hi' : Near c d i := ⟨σ,h₀,h₁,fun t => (hσ t).trans_le (min_le_left _ _)⟩
  have hj' : Near c d (j/2) := ⟨σ,h₀,h₁,fun t => (hσ t).trans_le (min_le_right _ _)⟩
  simp only [select,ha d hi']
  split
  · rw [dist_comm]
    exact hh d.trace ((hj'.symm.traces (half_pos hj)).trans_lt (half_lt_self hj))
  · simpa using hε

variable {Ω Ξ : Type*}

def traces (c : Ω → Loop) := fun w => (c w).trace
def winds (c : Ω → Loop) := {w | Winds (c w)}
def large (c : Ω → Loop) := {w | Large (c w)}

variable [MeasurableSpace Ω] [MeasurableSpace Ξ]

structure RandomLoop (c : Ω → Loop) : Prop where
  trace : Measurable (traces c)
  meas : MeasurableSet (winds c)
  size : MeasurableSet (large c)

/-- Weak limit input at the fixed outer cutoff 1/2 in disk coordinates.
ν is the finite bubble measure restricted to that cutoff. -/
def Coalesces (g : ℝ) (P : Measure Ω) (c : ℝ → Ω → Loop) (ν : Measure Ξ) (b : Ξ → Loop) : Prop :=
  ∀ f, CurveTest f → Tendsto
    (fun r => r ^ (-shape g) * ∫ w in large (c r), f (c r w) ∂P)
    (𝓝[>] (0:ℝ)) (𝓝 (∫ w, f (b w) ∂ν))

variable {P : Measure Ω} {ν : Measure Ξ} {c : ℝ → Ω → Loop} {b : Ξ → Loop} {g : ℝ}

theorem integral_select (P : Measure Ω) {c : Ω → Loop} (hc : RandomLoop c) (f : Trace → ℝ) :
    (∫ w, select f (c w) ∂P) = ∫ w in winds c, f (traces c w) ∂P := by
  rw [← integral_indicator hc.meas]
  exact integral_congr_ae (Eventually.of_forall fun w => by
    by_cases hw : Winds (c w) <;> simp [select,Set.indicator,winds,traces,hw])

theorem Coalesces.restrict (h : Coalesces g P c ν b) (hb : RandomLoop b)
    (hc : ∀ᶠ r in 𝓝[>] (0:ℝ), RandomLoop (c r)) {f : Trace → ℝ}
    (hf : Continuous f) (hbd : ∃ C, ∀ K, ‖f K‖ ≤ C) :
    Tendsto (fun r => r ^ (-shape g) * ∫ w in winds (c r), f (traces (c r) w) ∂P)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ w in winds b, f (traces b w) ∂ν)) := by
  have ht := h _ (select_test hf hbd)
  rw [integral_select ν hb] at ht
  apply ht.congr'
  filter_upwards [hc] with r hr
  have hs : winds (c r) ⊆ large (c r) := fun _ hw => Winds.large hw
  rw [integral_select _ hr,Measure.restrict_restrict_of_subset hs]

theorem Coalesces.mass_limit (h : Coalesces g P c ν b) (hb : RandomLoop b)
    (hc : ∀ᶠ r in 𝓝[>] (0:ℝ), RandomLoop (c r)) :
    Tendsto (fun r => r ^ (-shape g) * (P (winds (c r))).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 (ν (winds b)).toReal) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Measure.real] using
    h.restrict hb hc (f := fun _ => 1) continuous_const ⟨1,fun _ => by simp⟩

def weighted (P : Measure Ω) (c : Ω → Loop) := (ProbabilityTheory.cond P (winds c)).map (traces c)

theorem weighted_test (P : Measure Ω) {c : Ω → Loop} (hc : RandomLoop c)
    {f : Trace → ℝ} (hf : Continuous f) :
    (∫ K, f K ∂weighted P c) =
      (∫ w in winds c, f (traces c w) ∂P) / (P (winds c)).toReal := by
  rw [weighted,integral_map hc.trace.aemeasurable hf.measurable.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mul_comm,
    ← div_eq_mul_inv]

theorem Coalesces.conditional (h : Coalesces g P c ν b) (hb : RandomLoop b)
    (hc : ∀ᶠ r in 𝓝[>] (0:ℝ), RandomLoop (c r)) (hp : 0 < (ν (winds b)).toReal) :
    WeakTraces (fun r => weighted P (c r)) (weighted ν b) := by
  intro f hf hbd
  rw [weighted_test ν hb hf]
  apply ((h.restrict hb hc hf hbd).div (h.mass_limit hb hc) hp.ne').congr'
  filter_upwards [hc,self_mem_nhdsWithin] with r hr h0
  rw [Pi.div_apply,weighted_test P hr hf,mul_div_mul_left _ _ (Real.rpow_pos_of_pos h0 _).ne']

end Thesis.Geometry

end
end

-- Source: Stage4/Moving.lean
/-! # Moving the marked point without crossing the loop -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

variable {c : Loop} {a z : ℂ}

/-- Adding a periodic logarithm preserves liftability in both directions. -/
theorem lift_change {p q L : unitInterval → ℂ} (hl : Continuous L) (hc : L 0 = L 1)
    (he : ∀ t, p t * Complex.exp (L t) = q t) : Lift p ↔ Lift q := by
  constructor
  · rintro ⟨G,hg,hb,hh⟩
    exact ⟨G + L,hg.add hl,by simp [hc,hb],fun t => by
      rw [Pi.add_apply,Complex.exp_add,hh,he]⟩
  · rintro ⟨G,hg,hb,hh⟩
    exact ⟨G - L,hg.sub hl,by simp [hc,hb],fun t => by
      rw [Pi.sub_apply,Complex.exp_sub,hh,← he,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]⟩

def based (c : Loop) (z : ℂ) (t : unitInterval) := c.path t - z

theorem local_lift (c : Loop) (hz : z ∉ hull c.trace) :
    ∀ᶠ x in 𝓝 z, Lift (based c z) ↔ Lift (based c x) := by
  have hclosed : IsClosed (hull c.trace) := c.trace.1.isCompact.isClosed
  obtain ⟨δ,hd,hh⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hz)
  have hb (t) : δ ≤ ‖c.path t - z‖ := by
    by_contra! he
    exact hh (mem_ball.mpr (by rwa [dist_eq_norm])) (by rw [← c.image]; exact mem_range_self t)
  have hn (t) : c.path t - z ≠ 0 := norm_pos_iff.mp (hd.trans_le (hb t))
  filter_upwards [ball_mem_nhds z hd] with x hx
  let A := fun t => (c.path t - x) / (c.path t - z)
  have ha (t) : A t ∈ Complex.slitPlane := by
    have he : A t - 1 = (z - x)/(c.path t - z) := by
      rw [show z - x = (c.path t - x) - (c.path t - z) by abel,sub_div,div_self (hn t)]
    have h₁ : ‖A t - 1‖ < 1 := by
      rw [he,norm_div,div_lt_one (norm_pos_iff.mpr (hn t)),← dist_eq_norm,dist_comm]
      exact (mem_ball.mp hx).trans_le (hb t)
    have h₂ := Complex.abs_re_le_norm (A t - 1)
    rw [Complex.sub_re,Complex.one_re] at h₂
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [neg_le_abs ((A t).re - 1)]))
  have hc : Continuous A :=
    (c.continuous.sub continuous_const).div (c.continuous.sub continuous_const) hn
  apply lift_change (hc.clog ha) (by simp [A,c.closed])
  intro t
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (ha t))]
  exact mul_div_cancel₀ _ (hn t)

/-- Winding is constant on each holomorphic disk avoiding the trace. -/
theorem lift_disk {f : ℂ → ℂ} (hf : Admissible c.trace f) (hz : z ∈ disk) :
    Lift c.path ↔ Lift (based c (f z)) := by
  have he : based c (f 0) = c.path := by funext t; simp [based,hf.center]
  rw [← show Lift (based c (f 0)) = Lift c.path by rw [he]]
  refine (convex_ball (0:ℂ) 1).isPreconnected.induction₂
    (fun x y => Lift (based c (f x)) ↔ Lift (based c (f y))) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) center_mem hz
  exact fun x hx => (hf.hol.continuousOn x hx).eventually (local_lift c (hf.avoid x hx))

def rotated (c : Loop) (a z : ℂ) (t : unitInterval) := (c.path t - z)/a

theorem lift_rotated (c : Loop) (ha : a ≠ 0) (z : ℂ) :
    Lift (based c z) ↔ Lift (rotated c a z) := by
  apply lift_change (L := fun _ => Complex.log a⁻¹) continuous_const rfl
  intro t
  rw [Complex.exp_log (inv_ne_zero ha),← div_eq_mul_inv]
  rfl

end Thesis.Geometry

end
end

-- Source: Stage4/Crossing.lean
/-! # A single passage through a boundary arc prevents a periodic logarithm -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

variable {p : unitInterval → ℂ} {s t : unitInterval}

theorem constant_log {S : Set unitInterval} (hs : IsPreconnected S) {L : unitInterval → ℂ}
    (hc : ContinuousOn L S) {k : ℂ} (he : ∀ x ∈ S, Complex.exp (L x) = k)
    (hx : s ∈ S) (hy : t ∈ S) : L s = L t := by
  refine hs.induction₂ (fun x y => L x = L y) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
  intro x h
  have hl : Tendsto (fun y => (L x - L y).im) (𝓝[S] x) (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,Complex.zero_im] using (Complex.continuous_im.continuousAt.tendsto.comp
      ((hc x h).const_sub (L x)))
  filter_upwards [hl.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos),
    self_mem_nhdsWithin] with y hh hys
  have ho := Complex.log_exp hh.1 hh.2.le
  rw [Complex.exp_sub,he y hys,← he x h,div_self (Complex.exp_ne_zero _),
    Complex.log_one] at ho
  exact sub_eq_zero.mp ho.symm

theorem no_periodic_log (hc : Continuous p) (hb : p 0 = p 1) (hst : s ≤ t)
    (hseg : ∀ x ∈ Icc s t, p x ∈ Complex.slitPlane)
    (hout : ∀ x, x ≤ s ∨ t ≤ x → -p x ∈ Complex.slitPlane)
    (hs : (p s).im < 0) (ht : 0 < (p t).im) : ¬ Lift p := by
  rintro ⟨L,hl,hb',he⟩
  let G := fun x => L x - Complex.log (p x)
  let F := fun x => L x - Complex.log (-p x)
  have h₀ : G s = G t := by
    refine constant_log isPreconnected_Icc
      (hl.continuousOn.sub (hc.continuousOn.clog hseg)) (k := 1) ?_
      (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
    intro x hx
    have hn := Complex.slitPlane_ne_zero (hseg x hx)
    dsimp [G]
    rw [Complex.exp_sub,he,Complex.exp_log hn,div_self hn]
  have ho {S : Set unitInterval} (hS : IsPreconnected S)
      (hh : ∀ x ∈ S, x ≤ s ∨ t ≤ x) {a b : unitInterval} (ha : a ∈ S) (hb : b ∈ S) :
      F a = F b := by
    have hp : Continuous (fun x => -p x) := hc.neg
    refine constant_log hS (hl.continuousOn.sub (hp.continuousOn.clog
      (fun x hx => hout x (hh x hx)))) (k := -1) ?_ ha hb
    intro x hx
    have hn := Complex.slitPlane_ne_zero (hout x (hh x hx))
    dsimp [F]
    rw [Complex.exp_sub,he,Complex.exp_log hn,div_neg,
      div_self (neg_ne_zero.mp hn)]
  have h₁ : F s = F t := by
    calc
      F s = F 0 := ho isPreconnected_Iic (fun _ hx => Or.inl hx) le_rfl (show 0 ≤ s from bot_le)
      _ = F 1 := by simp only [F,hb,hb']
      _ = F t := ho isPreconnected_Ici (fun _ hx => Or.inr hx) (show t ≤ 1 from le_top) le_rfl
  replace h₀ := congrArg Complex.im h₀
  replace h₁ := congrArg Complex.im h₁
  simp only [G,F,Complex.sub_im,Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg hs,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos ht] at h₀ h₁
  linarith [pi_pos]

end Thesis.Geometry

end
end

-- Source: Stage4/Boundary.lean
/-! # Relating winding to access from the marked component -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace
namespace Thesis.Geometry

variable {c : Loop} {a : ℂ}

/-- Near a point a of the closing arc, the path runs on the circle from
one side of a to the other. No other part of the path visits a. -/
structure Passage (c : Loop) (a : ℂ) : Prop where
  arc : ∃ s t : unitInterval, s ≤ t ∧
    (∀ x ∈ Icc s t, ‖c.path x‖ = 1 ∧ 0 < (c.path x / a).re) ∧
    (c.path s / a).im < 0 ∧ 0 < (c.path t / a).im ∧
    ∀ x, x ≤ s ∨ t ≤ x → c.path x ≠ a

theorem boundary_unit (x : ℝ) : ‖boundary x‖ = 1 := by
  have hn : (x:ℂ) - Complex.I ≠ 0 := by
    intro he
    simpa using congrArg Complex.im he
  rw [boundary,cayley,norm_div,Complex.conj_I,sub_neg_eq_add]
  have he : ‖(x:ℂ) + Complex.I‖ = ‖(x:ℂ) - Complex.I‖ := by
    rw [← Complex.norm_conj ((x:ℂ) + Complex.I)]
    simp [sub_eq_add_neg]
  rw [he,div_self (norm_ne_zero_iff.mpr hn)]

theorem separated (ha : ‖a‖ = 1) {S : Set unitInterval} (hc : IsCompact S)
    (hn : S.Nonempty) (hh : ∀ t ∈ S, c.path t ≠ a) :
    ∀ᶠ z in 𝓝 a, ∀ t ∈ S, -rotated c a z t ∈ Complex.slitPlane := by
  have h₀ : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  obtain ⟨t,ht,hm⟩ := hc.exists_isMaxOn hn
    (show Continuous (fun x => (c.path x / a).re) from
      Complex.continuous_re.comp (c.continuous.div_const a)).continuousOn
  have hle : ‖c.path t / a‖ ≤ 1 := by
    rw [norm_div,ha,div_one]
    exact c.trace.2.2 _ (show c.path t ∈ hull c.trace by rw [← c.image]; exact mem_range_self t)
  have hlt : (c.path t / a).re < 1 := by
    apply lt_of_le_of_ne ((Complex.re_le_norm _).trans hle)
    intro he
    have hs : ‖c.path t / a‖^2 ≤ 1 := by nlinarith [norm_nonneg (c.path t / a)]
    rw [Complex.sq_norm,Complex.normSq_apply,he] at hs
    apply hh _ ht
    apply (div_eq_one_iff_eq h₀).mp
    apply Complex.ext
    · simpa using he
    · rw [Complex.one_im]
      nlinarith [sq_nonneg (c.path t / a).im]
  have hd : Continuous (fun x : ℂ => (x / a).re) := Complex.continuous_re.comp
    (continuous_id.div_const a)
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds
    (show (c.path t / a).re < (a/a).re by rwa [div_self h₀,Complex.one_re]))] with z hz
  intro u hu
  have hmax : (c.path u / a).re ≤ (c.path t / a).re := hm hu
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.neg_re,rotated,sub_div,Complex.sub_re]
  exact neg_pos.mpr (sub_neg.mpr (hmax.trans_lt hz))

theorem access_point (h : Access c.trace a) {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 a, p z) :
    ∃ z ∈ disk, p z ∧ (Lift c.path ↔ Lift (based c z)) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨f,hf,x,hx,he⟩ := h δ hδ
  exact ⟨_,hf.into hx,hh he,(lift_disk hf hx)⟩

theorem access_outside (ha : ‖a‖ = 1) (h : Access c.trace a) (hn : a ∉ hull c.trace) :
    ¬ Winds c := by
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have he := separated (c := c) ha isCompact_univ univ_nonempty (fun t _ ht =>
    hn (by rw [← c.image]; exact ⟨t,ht⟩))
  obtain ⟨z,-,hz,hz'⟩ := access_point h he
  intro hw
  apply hw
  apply hz'.mpr
  apply (lift_rotated c hne z).mpr
  have hc : Continuous (fun t => -rotated c a z t) :=
    ((c.continuous.sub continuous_const).div_const a).neg
  refine ⟨fun t => Complex.log (-rotated c a z t) + π * Complex.I,
    (hc.clog (fun t => hz t (mem_univ t))).add continuous_const,
    by simp [rotated,c.closed],?_⟩
  intro t
  rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hz t (mem_univ t))),
    Complex.exp_pi_mul_I]
  simp

theorem access_arc (ha : ‖a‖ = 1) (h : Access c.trace a) (hp : Passage c a) : Winds c := by
  obtain ⟨s,t,hst,harc,hs,ht,haway⟩ := hp.arc
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have he := separated (c := c) ha (S := Iic s ∪ Ici t)
    (isClosed_Iic.union isClosed_Ici).isCompact
    ⟨s,Or.inl le_rfl⟩ haway
  have hc : Continuous (fun z : ℂ => (z / a).im) :=
    Complex.continuous_im.comp (continuous_id.div_const a)
  have hi : ∀ᶠ z in 𝓝 a, (z / a).im ∈ Ioo (c.path s / a).im (c.path t / a).im :=
    hc.continuousAt.eventually (Ioo_mem_nhds
      (by dsimp only; rwa [div_self hne,Complex.one_im]) (by dsimp only; rwa [div_self hne,Complex.one_im]))
  obtain ⟨z,hz,⟨ho,hs',ht'⟩,hl⟩ := access_point h (he.and hi)
  intro hh
  have hm : Lift (rotated c a z) := (lift_rotated c hne z).mp (hl.mp hh)
  refine no_periodic_log (p := rotated c a z) ((c.continuous.sub continuous_const).div_const a)
    (by simp only [rotated,c.closed]) hst ?_ ho ?_ ?_ hm
  · intro x hx
    obtain ⟨h₁,h₂⟩ := harc x hx
    have hw : ‖z/a‖^2 < ‖c.path x/a‖^2 := by
      rw [norm_div,norm_div,ha,h₁,div_one,div_one]
      nlinarith [norm_nonneg z,mem_ball_zero_iff.mp hz]
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at hw
    rw [Complex.mem_slitPlane_iff,rotated,sub_div,Complex.sub_re,Complex.sub_im]
    by_cases hm' : (c.path x/a).im = (z/a).im
    · left
      rw [hm'] at hw
      nlinarith
    · exact Or.inr (sub_ne_zero.mpr hm')
  · rw [rotated,sub_div,Complex.sub_im]
    exact sub_neg.mpr hs'
  · rw [rotated,sub_div,Complex.sub_im]
    exact sub_pos.mpr ht'

/-- The closing part of a chord traverses (0,r) once in the positive
direction and the trace misses both exterior boundary rays. -/
structure ClosingArc (r : ℝ) (c : Loop) : Prop where
  free : ∀ x ∈ Ioo 0 r, Passage c (boundary x)
  fixed : ∀ x, x < 0 ∨ r < x → boundary x ∉ hull c.trace

theorem ClosingArc.winding {r : ℝ} (hc : ClosingArc r c)
    (hs : Encloses r c.trace ∨ Exterior r c.trace) :
    Winds c ↔ Encloses r c.trace := by
  constructor
  · intro hw
    apply hs.resolve_right
    rintro ⟨x,hx,ha⟩
    exact access_outside (boundary_unit x) ha (hc.fixed x hx) hw
  · rintro ⟨x,hx,ha⟩
    exact access_arc (boundary_unit x) ha (hc.free x hx)

end Thesis.Geometry

end
end

-- Source: Stage4/Proposition.lean
/-! # Revised Proposition 1.1.5 from the chordal flow and the unconditioned curve limit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory ProbabilityTheory Thesis.Chordal Thesis.Radius Thesis.Angle
namespace Thesis.Geometry

open scoped ENNReal

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {g r : ℝ} {P : Measure Ω} {ν : Measure Ξ} {D : ℝ → Flow Ω}
  {c : ℝ → Ω → Loop} {b : Ξ → Loop}

/-- A random chord together with the closing arc from 0 to r. -/
structure ChordalLoop (P : Measure Ω) (g r : ℝ) (d : Flow Ω) (c : Ω → Loop) : Prop where
  flow : Forward P g r d (traces c)
  random : RandomLoop c
  closing : ∀ᵐ w ∂P, ClosingArc r (c w)

theorem ChordalLoop.winding {d : Flow Ω} {l : Ω → Loop} (h : ChordalLoop P g r d l) :
    ∀ᵐ w ∂P, Winds (l w) ↔ Encloses r (l w).trace := by
  filter_upwards [h.flow.cuts,h.closing] with w hw hc
  obtain ⟨Kₙ,hK⟩ := hw
  exact hc.winding hK.sides

variable [IsProbabilityMeasure P]

theorem ChordalLoop.side {d : Flow Ω} {l : Ω → Loop} (h : ChordalLoop P g r d l)
    (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    winds l =ᵐ[P] left g (d.chain r) := by
  have he : winds l =ᵐ[P] event r (traces l) := h.winding
  exact he.trans (h.flow.chord.agree hg hg' hr)

theorem bubble_mass (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P g r (D r) (c r))
    (hb : RandomLoop b) (hl : Coalesces g P c ν b) :
    (ν (winds b)).toReal = massConstant (shape g) := by
  apply tendsto_nhds_unique (hl.mass_limit hb (h.mono fun _ hh => hh.random))
  apply (Chordal.side_mass hg hg' (E := fun r => (D r).chain r)
    (h.mono fun _ hh => hh.flow.chord.system)).congr'
  filter_upwards [h,self_mem_nhdsWithin] with r he hr
  rw [measure_congr (he.side hg hg' hr)]

theorem bubble_positive (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P g r (D r) (c r))
    (hb : RandomLoop b) (hl : Coalesces g P c ν b) :
    0 < (ν (winds b)).toReal := by
  rw [bubble_mass hg hg' h hb hl,massConstant]
  have hs : 0 < shape g := by linarith [shape_gt hg hg']
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))

theorem bubble_eight_thirds (hg : 0 < g) (hk : g^2 = 8/3)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P g r (D r) (c r))
    (hb : RandomLoop b) (hl : Coalesces g P c ν b) :
    (ν (winds b)).toReal = 1/4 := by
  rw [bubble_mass hg (by nlinarith) h hb hl,show shape g = 2 by
    unfold shape; rw [hk]; norm_num,Angle.special]

theorem conditional_limit (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P g r (D r) (c r))
    (hb : RandomLoop b) (hl : Coalesces g P c ν b) :
    WeakTraces (conditioned P (fun r => traces (c r))) (weighted ν b) := by
  intro f hf hf'
  apply (hl.conditional hb (h.mono fun _ hh => hh.random)
    (bubble_positive hg hg' h hb hl) f hf hf').congr'
  filter_upwards [h] with r hr
  have he : winds (c r) =ᵐ[P] event r (traces (c r)) := hr.winding
  rw [weighted,conditioned,ProbabilityTheory.cond,ProbabilityTheory.cond,
    Measure.restrict_congr_set he,measure_congr he]

/-- Measure form of the proposition. Neither convergence under conditioning
nor convergence of conformal radii is part of the input. -/
theorem bubble_radius [IsFiniteMeasure ν] (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P g r (D r) (c r))
    (hb : RandomLoop b) (hl : Coalesces g P c ν b) (a : ℝ) :
    (∫⁻ w, ENNReal.ofReal ((Rad (b w).trace / 2) ^ (2 * delta g a - 2))
        ∂(ProbabilityTheory.cond ν (winds b))) =
      if g / 2 < a ∧ a < Q g + 2/g then
        ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
          Real.Gamma (8/g^2-1))
      else ∞ := by
  have hp := bubble_positive hg hg' h hb hl
  have := cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hμ : IsProbabilityMeasure (weighted ν b) :=
    ⟨by rw [weighted,Measure.map_apply hb.trace MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have he := forward_radius hg hg' (h.mono fun _ hh => hh.flow)
    (conditional_limit hg hg' h hb hl) a
  have hm : Measurable Rad := by
    rw [show Rad = fun K => 2 * cr K from funext factor_two]
    exact measurable_const.mul cr_continuous.measurable
  rw [weighted,lintegral_map' (by fun_prop) hb.trace.aemeasurable] at he
  exact he

/-- The notation of the statement on p. 7. -/
theorem ordinary_sle_radius [IsFiniteMeasure ν] {κ : ℝ} (hk : 0 < κ) (hk' : κ < 4)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P (√κ) r (D r) (c r))
    (hb : RandomLoop b) (hl : Coalesces (√κ) P c ν b) (α : ℝ) :
    (∫⁻ w, ENNReal.ofReal ((Rad (b w).trace / 2) ^ (2 * delta (√κ) α - 2))
        ∂(ProbabilityTheory.cond ν (winds b))) =
      if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
        ENNReal.ofReal (Real.Gamma (2*α/√κ - 1) * Real.Gamma (8/κ+1-2*α/√κ) /
          Real.Gamma (8/κ-1))
      else ∞ := by
  have he := bubble_radius (Real.sqrt_pos_of_pos hk)
    (show √κ < 2 by nlinarith [Real.sq_sqrt hk.le]) h hb hl α
  rwa [Real.sq_sqrt hk.le] at he

end Thesis.Geometry

end
end

-- Source: Stage4/Chart.lean
/-! # Conformal radius of the marked component and the pinned chart, equation (1.9) -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric TopologicalSpace MeasureTheory Thesis.Radius
namespace Thesis.Geometry

open scoped ENNReal

def upper := {z : ℂ | 0 < z.im}
def region (K : Trace) := {z : ℂ | 0 < z.im ∧ cayley Complex.I z ∉ hull K}
def component (K : Trace) := connectedComponentIn (region K) Complex.I

variable {K : Trace} {u ψ v : ℂ → ℂ}

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

theorem component_open (K : Trace) : IsOpen (component K) := by
  apply IsOpen.connectedComponentIn
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨hz,ha⟩
  have hc : ContinuousAt (cayley Complex.I) z :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (lower_ne (by simp) hz)
  have hclosed : IsClosed (hull K) := K.1.isCompact.isClosed
  exact inter_mem (upper_open.mem_nhds hz)
    (hc.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds ha))

theorem Pinned.into_component (h : Pinned K u) : MapsTo u disk (component K) := by
  have hc := (convex_ball (0:ℂ) 1).isPreconnected.image u h.hol.continuousOn
  have hm : MapsTo u disk (region K) := fun z hz => ⟨h.upper z hz,h.avoid z hz⟩
  exact fun z hz => hc.subset_connectedComponentIn ⟨0,center_mem,h.center⟩
    hm.image_subset ⟨z,hz,rfl⟩

/-- A normalized half-plane chart ψ and a holomorphic left inverse v.
The domain of v is the actual connected component containing i. -/
structure Chart (K : Trace) (ψ v : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ ψ upper
  fixed : ψ Complex.I = Complex.I
  into : MapsTo ψ upper (component K)
  inverse : DifferentiableOn ℂ v (component K)
  back : MapsTo v (component K) upper
  left : ∀ z ∈ upper, v (ψ z) = z

def phi (v : ℂ → ℂ) := cayley Complex.I ∘ v

theorem Chart.disk_map (h : Chart K ψ v) :
    DifferentiableOn ℂ (phi v) (component K) ∧ MapsTo (phi v) (component K) disk := by
  have hp : 0 < Complex.I.im := by simp
  exact ⟨(h.inverse.sub (differentiableOn_const _)).div (h.inverse.sub (differentiableOn_const _))
    (fun _ hz => lower_ne hp (h.back hz)),fun _ hz => cayley_into hp (h.back hz)⟩

theorem Chart.pinned (h : Chart K ψ v) : Pinned K (ψ ∘ original) := by
  have hm : MapsTo (ψ ∘ original) disk (region K) := fun z hz =>
    connectedComponentIn_subset _ _ (h.into (original_pos hz))
  exact ⟨h.hol.comp original_hol (fun _ hz => original_pos hz),
    by rw [Function.comp_apply,at_zero,h.fixed],fun _ hz => (hm hz).1,fun _ hz => (hm hz).2⟩

/-- Equation (1.9) with the derivative of the disk map and of its inverse chart. -/
theorem Chart.radius (h : Chart K ψ v) :
    Rad K = ‖deriv (phi v) Complex.I‖⁻¹ ∧ Rad K = 2 * ‖deriv ψ Complex.I‖ := by
  have hi : Complex.I ∈ upper := by simp [upper]
  have hc : Complex.I ∈ component K := h.fixed ▸ h.into hi
  have hd := h.disk_map.1.differentiableAt ((component_open K).mem_nhds hc)
  have he : phi v ∘ (ψ ∘ original) =ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [isOpen_ball.mem_nhds center_mem] with z hz
    change cayley Complex.I (v (ψ (original z))) = z
    rw [h.left _ (original_pos hz),original_inverse hz]
  have hm : ‖deriv (phi v) Complex.I‖ * ‖deriv (ψ ∘ original) 0‖ = 1 := by
    have hd' := he.deriv_eq
    rw [deriv_comp 0 (by rw [h.pinned.center]; exact hd)
      (h.pinned.hol.differentiableAt (isOpen_ball.mem_nhds center_mem)),h.pinned.center,
      deriv_id] at hd'
    rw [← norm_mul,hd',norm_one]
  have heq : Rad K = ‖deriv (ψ ∘ original) 0‖ := by
    apply le_antisymm _ (by rw [factor_two]; exact h.pinned.bound)
    refine csSup_le ⟨_,_,h.pinned,rfl⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    have hzero : phi v Complex.I = 0 := by
      simpa [at_zero,h.fixed] using (show phi v ((ψ ∘ original) 0) = 0 from he.eq_of_nhds)
    have hle := Complex.norm_deriv_le_one_of_mapsTo_ball
      (h.disk_map.1.comp hu.hol hu.into_component)
      (by rw [Function.comp_apply,hu.center,hzero]; exact fun z hz =>
        ball_subset_closedBall (h.disk_map.2 (hu.into_component hz))) one_pos
    rw [deriv_comp 0 (by rw [hu.center]; exact hd)
      (hu.hol.differentiableAt (isOpen_ball.mem_nhds center_mem)),hu.center,norm_mul,← hm] at hle
    exact le_of_mul_le_mul_left hle (lt_of_le_of_ne (norm_nonneg _)
      (by intro hh; rw [← hh,zero_mul] at hm; exact zero_ne_one hm))
  refine ⟨heq.trans (eq_inv_of_mul_eq_one_right hm),?_⟩
  rw [heq,deriv_comp 0 (by rw [at_zero]; exact h.hol.differentiableAt (upper_open.mem_nhds hi)) original_deriv.differentiableAt,at_zero,original_deriv.deriv,norm_mul]
  simp [mul_comm]

/-- The equivalent derivative form in the notation of the pinned chart.
Chart data are only needed on the event being conditioned on. -/
theorem ordinary_sle_derivative {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ξ} [IsFiniteMeasure ν]
    {D : ℝ → Flow Ω} {c : ℝ → Ω → Loop} {b : Ξ → Loop} {κ : ℝ}
    (hk : 0 < κ) (hk' : κ < 4)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P (√κ) r (D r) (c r))
    (hb : RandomLoop b) (hl : Coalesces (√κ) P c ν b)
    {ψ v : Ξ → ℂ → ℂ} (hc : ∀ᵐ w ∂(ProbabilityTheory.cond ν (winds b)),
      Chart (b w).trace (ψ w) (v w)) (α : ℝ) :
    (∫⁻ w, ENNReal.ofReal (‖deriv (ψ w) Complex.I‖ ^ (2 * delta (√κ) α - 2))
        ∂(ProbabilityTheory.cond ν (winds b))) =
      if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
        ENNReal.ofReal (Real.Gamma (2*α/√κ - 1) * Real.Gamma (8/κ+1-2*α/√κ) /
          Real.Gamma (8/κ-1))
      else ∞ := by
  refine Eq.trans (lintegral_congr_ae ?_) (ordinary_sle_radius hk hk' h hb hl α)
  filter_upwards [hc] with w hw
  rw [hw.radius.2,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Thesis.Geometry

end
end
