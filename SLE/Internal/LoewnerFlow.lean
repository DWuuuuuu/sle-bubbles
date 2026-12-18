module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import SLE.Internal.ConformalGeometry

-- Source: Stage5/Field.lean
/-! # Lipschitz truncations of the complex Loewner vector field -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

def floorRad (n : ℕ) (z : ℂ) : ℝ := max (layer n) ‖z‖
def ballDiv (n : ℕ) (z : ℂ) : ℂ := conj z / (floorRad n z : ℂ)
def kernel (n : ℕ) (z : ℂ) : ℂ := ballDiv n z / (floorRad n z : ℂ)
def K (n : ℕ) : ℝ≥0 := ⟨6 / (layer n)^2, by positivity⟩
def L (n : ℕ) : ℝ≥0 := ⟨2 / layer n, by unfold layer; positivity⟩

theorem layer_pos (n : ℕ) : 0 < layer n := by unfold layer; positivity
theorem floor_pos (n : ℕ) (z : ℂ) : 0 < floorRad n z := (layer_pos n).trans_le (le_max_left _ _)

theorem floor_change (n : ℕ) (x y : ℂ) :
    |floorRad n x - floorRad n y| ≤ ‖x-y‖ := by
  rw [floorRad,floorRad,max_comm (layer n),max_comm (layer n)]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le x y)

theorem ballDiv_le (n : ℕ) (z : ℂ) : ‖ballDiv n z‖ ≤ 1 := by
  rw [ballDiv,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (floor_pos _ _),div_le_one (floor_pos _ _)]
  exact le_max_right _ _

theorem kernel_le (n : ℕ) (z : ℂ) : ‖kernel n z‖ ≤ 1 / layer n := by
  rw [kernel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (floor_pos _ _)]
  exact div_le_div₀ zero_le_one (ballDiv_le n z) (layer_pos n) (le_max_left _ _)

theorem division_bound {n : ℕ} {f v : ℂ → ℂ} {C D : ℝ} (hd : 0 ≤ D)
    (he : ∀ z, v z * (floorRad n z : ℂ) = f z) (hb : ∀ z, ‖v z‖ ≤ D)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * ‖x-y‖) (x y : ℂ) :
    ‖v x - v y‖ ≤ (C+D) / layer n * ‖x-y‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (layer_pos n)]
  calc
    _ ≤ ‖v x - v y‖ * floorRad n x :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
    _ = ‖(f x - f y) + v y * ((floorRad n y:ℂ) - floorRad n x)‖ := by
      rw [← he x,← he y,show v x * _ - v y * _ + v y * ((floorRad n y:ℂ) - floorRad n x)
        = (v x - v y) * floorRad n x by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (floor_pos _ _)]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,add_mul]
      exact add_le_add (hf x y) (mul_le_mul (hb y) (floor_change _ _ _) (abs_nonneg _) hd)

theorem kernel_lip (n : ℕ) : LipschitzWith (K n) (fun z => 2 * kernel n z) := by
  have h₁ := division_bound (n := n) (f := fun z => conj z) (v := ballDiv n) (C := 1)
    zero_le_one (fun z => div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (floor_pos n z).ne'))
    (ballDiv_le n) (fun x y => by rw [← map_sub,Complex.norm_conj,one_mul])
  have h₂ := division_bound (n := n) (v := kernel n) (by unfold layer; positivity : 0 ≤ 1/layer n)
    (f := ballDiv n) (fun z => div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (floor_pos n z).ne'))
    (kernel_le n) h₁
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,← mul_sub,norm_mul,dist_eq_norm]
  change ‖(2:ℂ)‖ * _ ≤ 6 / layer n ^ 2 * _
  norm_num
  refine (mul_le_mul_of_nonneg_left (h₂ x y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_of_eq (by ring)

theorem kernel_exact {n : ℕ} {z : ℂ} (hz : layer n ≤ ‖z‖) : kernel n z = z⁻¹ := by
  rw [kernel,ballDiv,floorRad,max_eq_right hz,Complex.inv_def]
  simp [Complex.normSq_eq_norm_sq,pow_two,div_eq_mul_inv,mul_assoc]

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Solve.lean
/-! # Solving each truncated equation and matching the solutions -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {n : ℕ} {b : ℝ → ℝ} {x y : ℂ} {s t T : ℝ}

def field (n : ℕ) (b : ℝ → ℝ) (t : ℝ) (z : ℂ) := 2 * kernel n (z - b t)

theorem field_lip (n : ℕ) (b : ℝ → ℝ) (t : ℝ) : LipschitzWith (K n) (field n b t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [field,dist_sub_right] using (kernel_lip n).dist_le_mul (x - b t) (y - b t)

theorem field_cont (n : ℕ) (hb : Continuous b) (z : ℂ) :
    Continuous (fun t => field n b t z) :=
  (kernel_lip n).continuous.comp (continuous_const.sub hb.ofReal)

theorem field_bound (n : ℕ) (b : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    ‖field n b t z‖ ≤ L n := by
  rw [field,norm_mul]
  change _ ≤ 2 / layer n
  norm_num
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left (kernel_le n (z - b t))
    (show (0:ℝ) ≤ 2 by norm_num)

def Solves (v : ℝ → ℂ → ℂ) (z : ℂ) (u : ℝ → ℂ) (T : ℝ) :=
  u 0 = z ∧ ∀ t : ℝ, |t| < T → HasDerivAt u (v t (u t)) t

theorem interval (n : ℕ) (hb : Continuous b) (z : ℂ) (ht : 0 < T) :
    ∃ u, Solves (field n b) z u T := by
  have hf : IsPicardLindelof (field n b)
      (⟨0,neg_nonpos.mpr ht.le,ht.le⟩ : Icc (-T) T) z
      ⟨(L n : ℝ) * T, by positivity⟩ 0 (L n) (K n) := by
    refine ⟨fun t _ => (field_lip n b t).lipschitzOnWith,
      fun x _ => (field_cont n hb x).continuousOn,fun t _ x _ => field_bound n b t x,?_⟩
    change (L n : ℝ) * max (T - 0) (0 - -T) ≤ (L n : ℝ) * T - 0
    simp
  obtain ⟨u,h₀,h⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,h₀,fun t ht => ?_⟩
  obtain ⟨hl,hr⟩ := abs_lt.mp ht
  exact (h t ⟨hl.le,hr.le⟩).hasDerivAt (Icc_mem_nhds hl hr)

theorem agree {u v : ℝ → ℂ} (hu : Solves (field n b) x u s)
    (hv : Solves (field n b) x v T) (hs : |t| < s) (ht : |t| < T) : u t = v t := by
  have hm := lt_min hs ht
  have hp := (abs_nonneg t).trans_lt hm
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
    (fun a _ => (field_lip n b a).lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-(min s T)) (min s T) from ⟨neg_lt_zero.mpr hp,hp⟩)
    (fun a ha => ⟨hu.2 a (lt_min_iff.mp (abs_lt.mpr ha)).1,mem_univ _⟩)
    (fun a ha => ⟨hv.2 a (lt_min_iff.mp (abs_lt.mpr ha)).2,mem_univ _⟩)
    (hu.1.trans hv.1.symm) (abs_lt.mp hm)

theorem global_solution (n : ℕ) (hb : Continuous b) (z : ℂ) :
    ∃ u : ℝ → ℂ, u 0 = z ∧ ∀ t, HasDerivAt u (field n b t (u t)) t := by
  choose f hf using fun t : ℝ => interval n hb z (by positivity : 0 < |t|+1)
  refine ⟨fun t => f t t,(hf 0).1,fun t => ?_⟩
  apply ((hf t).2 t (lt_add_one _)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |t|))]
    with s hs
  exact agree (hf s) (hf t) (lt_add_one _) hs

open Classical in
def sol (n : ℕ) (b : ℝ → ℝ) (z : ℂ) : ℝ → ℂ :=
  if hb : Continuous b then (global_solution n hb z).choose else fun _ => z

theorem sol_zero (n : ℕ) (b : ℝ → ℝ) (z : ℂ) : sol n b z 0 = z := by
  unfold sol
  split
  · rename_i hb; exact (global_solution n hb z).choose_spec.1
  · rfl

theorem sol_deriv (n : ℕ) (hb : Continuous b) (z : ℂ) (t : ℝ) :
    HasDerivAt (sol n b z) (field n b t (sol n b z t)) t := by
  rw [sol,dite_eq_left hb]
  exact (global_solution n hb z).choose_spec.2 _

theorem sol_cont (n : ℕ) (hb : Continuous b) (z : ℂ) : Continuous (sol n b z) :=
  continuous_iff_continuousAt.mpr fun t => (sol_deriv n hb z t).continuousAt

theorem unique (hb : Continuous b) {u : ℝ → ℂ} (h₀ : u 0 = x) (hc : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt u (field n b t (u t)) t) :
    EqOn u (sol n b x) (Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun a _ => (field_lip n b a).lipschitzOnWith) hc
    (fun a ha => (hd a ha).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (sol_cont n hb x).continuousOn (fun a _ => (sol_deriv n hb x a).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (h₀.trans (sol_zero n b x).symm)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Dependence.lean
/-! # Dependence on initial conditions and on the driver up to time t -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {b d : ℝ → ℝ} {T : ℝ}

theorem compare (n : ℕ) (hb : Continuous b) (hd : Continuous d)
    (x y : ℂ) {ε : ℝ} (he : ∀ t ∈ Icc 0 T, dist (b t) (d t) ≤ ε) (hT : 0 ≤ T) :
    dist (sol n b x T) (sol n d y T) ≤
      gronwallBound (dist x y) (K n) (K n * ε) T := by
  have ha (t : ℝ) (ht : t ∈ Ico 0 T) (z : ℂ) :
      dist (field n d t z) (field n b t z) ≤ K n * ε := by
    apply ((kernel_lip n).dist_le_mul (z - d t) (z - b t)).trans
    rw [dist_sub_left,dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (he t (Ico_subset_Icc_self ht)) (K n).coe_nonneg
  have heq : dist (sol n b x 0) (sol n d y 0) ≤ dist x y := by rw [sol_zero,sol_zero]
  have h := dist_le_of_approx_trajectories_ODE (field_lip n b)
    (sol_cont n hb x).continuousOn (fun t _ => (sol_deriv n hb x t).hasDerivWithinAt)
    (fun t _ => (dist_self _).le)
    (sol_cont n hd y).continuousOn (fun t _ => (sol_deriv n hd y t).hasDerivWithinAt)
    (fun t ht => ha t ht _) heq T ⟨hT,le_rfl⟩
  simpa only [zero_add,sub_zero] using h

theorem causal (n : ℕ) (hb : Continuous b) (hd : Continuous d) (x : ℂ)
    (h : EqOn b d (Icc 0 T)) (hT : 0 ≤ T) :
    sol n b x T = sol n d x T := by
  apply dist_le_zero.mp
  simpa only [dist_self,mul_zero,gronwallBound_ε0_δ0] using
    compare n hb hd x x (ε := 0) (fun t ht => (dist_eq_zero.mpr (h ht)).le) hT

theorem driver_continuous (n : ℕ) (x : ℂ) (hT : 0 ≤ T) :
    Continuous (fun b : C(ℝ, ℝ) => sol n b x T) := by
  rw [continuous_iff_continuousAt]
  intro d
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hc : Continuous (fun ε => gronwallBound 0 (K n) ((K n:ℝ) * ε) T) :=
    (gronwallBound_continuous_ε _ _ _).comp (continuous_const.mul continuous_id)
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), gronwallBound 0 (K n) (K n * ε) T < δ :=
    (hc.continuousAt.eventually (gt_mem_nhds (by simpa [gronwallBound_ε0_δ0] using hδ :
      gronwallBound 0 (K n) (K n * (0:ℝ)) T < δ))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,hε⟩ := (he.and (show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioi 0 from self_mem_nhdsWithin)).exists
  have ho : IsOpen {p : C(ℝ,ℝ) × ℝ | dist (p.1 p.2) (d p.2) < ε} :=
    isOpen_lt (continuous_eval.dist (d.continuous.comp continuous_snd)) continuous_const
  obtain ⟨u,v,hu,-,hd,hv,hh⟩ := generalized_tube_lemma
    (isCompact_singleton (x := d)) (isCompact_Icc (a := 0) (b := T)) ho (by
      rintro ⟨_,t⟩ ⟨(rfl : _ = d),-⟩
      simpa using (show 0 < ε from hε))
  filter_upwards [hu.mem_nhds (singleton_subset_iff.mp hd)] with b hb
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) : dist (b t) (d t) ≤ ε :=
    le_of_lt (hh (mk_mem_prod hb (hv ht)))
  exact (compare n b.continuous d.continuous x x hdiff hT).trans_lt (by rwa [dist_self])

/-- Negative times are held at the initial point. -/
def atTime (n : ℕ) (b : ℝ → ℝ) (t : ℝ) (z : ℂ) := sol n b z (max t 0)

theorem joint (n : ℕ) (hb : Continuous b) :
    Continuous (fun p : ℝ × ℂ => atTime n b p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  have hi : Continuous (fun p : ℝ × ℂ => dist p.2 x * exp (K n * max p.1 0) +
      dist (atTime n b p.1 x) (atTime n b t x)) := by
    have hc := sol_cont n hb x
    unfold atTime
    fun_prop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hi.continuousAt.eventually (gt_mem_nhds
    (show dist (t,x).2 x * exp (K n * max (t,x).1 0) +
      dist (atTime n b (t,x).1 x) (atTime n b t x) < ε by simpa using hε))] with p hp
  refine (dist_triangle _ (atTime n b p.1 x) _).trans_lt ((add_le_add_left ?_ _).trans_lt hp)
  simpa only [atTime,mul_zero,gronwallBound_ε0] using
    compare n hb hb p.2 x (ε := 0) (fun _ _ => (dist_self _).le) (le_max_right p.1 0)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Driver.lean
/-! # Causal observation in the natural Brownian filtration -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle ProbabilityTheory
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- An everywhere continuous, measurable version of the driver. -/
structure Driver (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  meas : ∀ t, Measurable (B t)
  law : IsBrownianReal B P
  paths : ∀ w, Continuous (fun t => B t w)
  starts : ∀ w, B 0 w = 0

def drive (B : ℝ≥0 → Ω → ℝ) (g : ℝ) (w : Ω) (t : ℝ) := g * raw B t w

theorem Driver.cont (h : Driver P B) (w : Ω) : Continuous (fun t => raw B t w) :=
  (h.paths w).comp continuous_real_toNNReal

theorem Driver.scaled (h : Driver P B) (g : ℝ) (w : Ω) : Continuous (drive B g w) :=
  continuous_const.mul (h.cont w)

theorem Driver.adapted (h : Driver P B) (g : ℝ) (n : ℕ) (z : ℂ) (t : ℝ) :
    Measurable[past B h.meas t] (fun w => atTime n (drive B g w) t z) := by
  let T := max t 0
  let M : Ω → C(ℝ,ℝ) := fun w => ⟨fun s => drive B g w (min s T),
    (h.scaled g w).comp (continuous_id.min continuous_const)⟩
  have hm : Measurable[past B h.meas t] M := by
    have ha (s : ℝ) : Measurable[past B h.meas t] (fun w => M w s) := by
      have hh : past B h.meas (min s T) ≤ past B h.meas t := by
        have e : T.toNNReal = t.toNNReal := by ext; simp [T,Real.coe_toNNReal']
        refine ((past B h.meas).mono (min_le_right s T)).trans ?_
        exact (Filtration.natural B (fun i => (h.meas i).stronglyMeasurable)).mono e.le
      exact measurable_const.mul (((adapted_raw h.meas (min s T)).measurable).mono hh le_rfl)
    let _ := past B h.meas t
    exact ContinuousMap.measurable_iff_eval.mpr ha
  have he (w : Ω) : atTime n (drive B g w) t z = sol n (M w) z T :=
    causal n (h.scaled g w) (M w).continuous z
      (fun s hs => by simp [M,T,min_eq_left hs.2]) (le_max_right _ _)
  simp_rw [he]
  exact (driver_continuous n z (le_max_right t 0)).measurable.comp hm

def approx (B : ℝ≥0 → Ω → ℝ) (g : ℝ) (a : ℂ) (n : ℕ) : Chain Ω where
  driver := B
  coords t w := ((atTime n (drive B g w) t a).re,
    (atTime n (drive B g w) t a).im,1)

theorem Driver.approx_cont (h : Driver P B) (g : ℝ) (a : ℂ) (n : ℕ) (w : Ω) :
    Continuous (fun t => (approx B g a n).point t w) := by
  have hc := (sol_cont n (h.scaled g w) a).comp
    (continuous_id.max (continuous_const (y := (0:ℝ))))
  exact (hc.re.prodMk (hc.im.prodMk continuous_const)).prodMk (h.cont w)

theorem Driver.approx_adapted (h : Driver P B) (g : ℝ) (a : ℂ) (n : ℕ) :
    StronglyAdapted (past B h.meas) (approx B g a n).point := by
  intro t
  have hm := h.adapted g n a t
  exact (((Complex.continuous_re.measurable.comp hm).prodMk
    ((Complex.continuous_im.measurable.comp hm).prodMk measurable_const)).prodMk
    (adapted_raw h.meas t).measurable).stronglyMeasurable

theorem Driver.initial (h : Driver P B) (g : ℝ) (a : ℂ) (n : ℕ) (w : Ω) :
    (approx B g a n).point 0 w = ((a.re,a.im,1),0) := by
  simp [Chain.point,approx,atTime,sol_zero,raw,h.starts]

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Barrier.lean
/-! # A logarithmic barrier with a bounded angular correction for κ below four -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

def weight (g : ℝ) := 8/g^2
def beta (g : ℝ) := (4-g^2)/2
def energy (g : ℝ) (p : Point) := X g p ^ 2 + Y p ^ 2
def tilt (g : ℝ) (p : Point) := arctan (X g p / Y p)
def V (g : ℝ) (p : Point) := energy g p - log (energy g p) - beta g * log (Y p)
  + weight g * (π^2 - tilt g p ^ 2)

def speed (g : ℝ) (p : Point) (b : ℝ) :=
  2 * X g (put p b) * vx g p + 2 * Y p * vy g p
def aSpeed (g : ℝ) (p : Point) (b : ℝ) :=
  (Y p * vx g p - X g (put p b) * vy g p) / energy g (put p b)
def slowV (g : ℝ) (p : Point) (b : ℝ) :=
  speed g p b - speed g p b / energy g (put p b) - beta g * (vy g p / Y p)
    - weight g * (2 * tilt g (put p b) * aSpeed g p b)
def angleD (g : ℝ) (p : Point) := -g * Y p / energy g p
def linV (g : ℝ) (p : Point) := (-2 * g * X g p) - (-2 * g * X g p) / energy g p
    - weight g * (2 * tilt g p * angleD g p)
def quadV (g : ℝ) (p : Point) :=
  g^2 - g^2 / energy g p + 2 * g^2 * X g p ^ 2 / energy g p ^ 2
    - weight g * ((angleD g p)^2 + tilt g p * (-2 * g^2 * X g p * Y p / energy g p ^ 2))

variable {g : ℝ} {p : Point}

theorem beta_pos (hg : 0 < g) (hg' : g < 2) : 0 < beta g := by
  unfold beta; nlinarith

theorem energy_pos (g : ℝ) (hy : 0 < Y p) : 0 < energy g p := by
  unfold energy; positivity

theorem tilt_sign (g : ℝ) (hy : 0 < Y p) : 0 ≤ tilt g p * X g p := by
  unfold tilt
  rcases le_total 0 (X g p) with h|h
  · exact mul_nonneg (arctan_nonneg.mpr (div_nonneg h hy.le)) h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (by simpa using arctan_le_arctan_iff.mpr (div_nonpos_of_nonpos_of_nonneg h hy.le)) h

theorem drift_formula (hg : 0 < g) (hy : 0 < Y p) :
    slowV g p (W p) + quadV g p =
      4 + g^2 - 8 * Y p ^ 2 / energy g p -
      (2 * g^2 * Y p ^ 2 + 2 * weight g * (4-g^2) * (tilt g p * X g p) * Y p) /
        energy g p ^ 2 := by
  unfold slowV quadV speed aSpeed angleD vx vy
  rw [show put p (W p) = p from rfl]
  unfold beta weight energy
  have hp : 0 < X g p ^ 2 + Y p ^ 2 := by positivity
  field_simp
  ring

theorem drift_bound (hg : 0 < g) (hg' : g < 2) (hy : 0 < Y p) :
    slowV g p (W p) + quadV g p ≤ 4 + g^2 := by
  rw [drift_formula hg hy]
  have := energy_pos g hy
  have := tilt_sign g hy
  have : 0 < weight g := by unfold weight; positivity
  have : 0 < 4 - g^2 := by nlinarith
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem V_cont (g : ℝ) (hy : 0 < Y p) : ContinuousAt (V g) p := by
  have he := energy_pos g hy
  have hc : Continuous (energy g) := by unfold energy X H Y W; fun_prop
  have ha : ContinuousAt (tilt g) p := by
    unfold tilt X Y H W
    unfold Y at hy
    fun_prop (disch := positivity)
  unfold V
  have hy' : ContinuousAt Y p := by unfold Y; fun_prop
  fun_prop (disch := positivity)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Taylor.lean
/-! # Barrier derivatives and one-sided Taylor estimate -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {g : ℝ} {p : Point} {z : ℝ → Point} {t : ℝ}

theorem d_energy (g : ℝ) (p : Point) (b : ℝ) :
    HasDerivAt (fun v => energy g (put p v)) (-2*g*X g (put p b)) b := by
  have hd := ((hasDerivAt_id' b).const_mul g).const_sub (H p)
  convert! (hd.pow 2).add_const (Y p^2) using 1
  simp [X,put,H,W]
  ring

theorem d_tilt (g : ℝ) (hy : 0 < Y p) (b : ℝ) :
    HasDerivAt (fun v => tilt g (put p v)) (angleD g (put p b)) b := by
  have hd := ((hasDerivAt_id' b).const_mul g).const_sub (H p)
  convert! (hd.div_const (Y p)).arctan using 1
  unfold angleD energy
  change -g * Y p / ((H p - g*b)^2 + Y p ^ 2) = _
  field_simp
  ring

theorem d_angleD (g : ℝ) (hy : 0 < Y p) (b : ℝ) :
    HasDerivAt (fun v => angleD g (put p v))
      (-2 * g^2 * X g (put p b) * Y p / energy g (put p b) ^ 2) b := by
  have hp := energy_pos (p := put p b) g hy
  convert! (hasDerivAt_const b (-g * Y p)).div (d_energy g p b) hp.ne' using 1
  ring

theorem noise1 (g : ℝ) (hy : 0 < Y p) (b : ℝ) :
    HasDerivAt (fun v => V g (put p v)) (linV g (put p b)) b := by
  have he := d_energy g p b
  have hp := energy_pos (p := put p b) g hy
  convert! ((he.sub (he.log hp.ne')).sub_const (beta g * log (Y p))).add
    ((((d_tilt g hy b).pow 2).const_sub (π^2)).const_mul (weight g)) using 1
  simp [linV]
  ring

theorem noise2 (g : ℝ) (hy : 0 < Y p) (b : ℝ) :
    HasDerivAt (fun v => linV g (put p v)) (2 * quadV g (put p b)) b := by
  have hp := energy_pos (p := put p b) g hy
  have hl : HasDerivAt (fun x => -2*g * X g (put p x)) (2*g^2) b := by
    convert! (((hasDerivAt_id' b).const_mul g).const_sub (H p)).const_mul (-2*g) using 1
    ring
  convert! (hl.sub (hl.div (d_energy g p b) hp.ne')).sub
    ((((d_tilt g hy b).const_mul 2).mul (d_angleD g hy b)).const_mul (weight g)) using 1
  unfold quadV
  rw [show Y (put p b) = Y p from rfl]
  field_simp
  ring

structure Segment (g : ℝ) (z : ℝ → Point) (T : ℝ) : Prop where
  cont : Continuous z
  height : ∀ t ∈ Icc 0 T, 0 < Y (z t)
  real : ∀ t ∈ Ioo 0 T, HasDerivAt (H ∘ z) (vx g (z t)) t
  imag : ∀ t ∈ Ioo 0 T, HasDerivAt (Y ∘ z) (vy g (z t)) t

variable {T s : ℝ}

theorem Segment.stationary (h : Segment g z T) (ht : t ∈ Ioo 0 T) (b : ℝ) :
    HasDerivAt (fun u => V g (put (z u) b)) (slowV g (z t) b) t := by
  have hy := h.height t (Ioo_subset_Icc_self ht)
  have hx := (h.real t ht).sub_const (g*b)
  have hd := h.imag t ht
  have he : HasDerivAt (fun u => energy g (put (z u) b)) (speed g (z t) b) t := by
    convert! (hx.pow 2).add (hd.pow 2) using 1
    simp [speed,X,put,H,Y,W]
  have ha : HasDerivAt (fun u => tilt g (put (z u) b)) (aSpeed g (z t) b) t := by
    convert! (hx.div hd hy.ne').arctan using 1
    unfold aSpeed energy
    change (Y (z t) * _ - (H (z t) - g*b) * _) /
      ((H (z t)-g*b)^2+Y (z t)^2) = _
    simp only [Function.comp_apply,Pi.div_apply]
    field_simp
    ring
  have hp := energy_pos (p := put (z t) b) g hy
  convert! ((he.sub (he.log hp.ne')).sub ((hd.log hy.ne').const_mul (beta g))).add
    (((ha.pow 2).const_sub (π^2)).const_mul (weight g)) using 1
  simp [slowV]
  ring

theorem Segment.slow_step (h : Segment g z T) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (b : ℝ) :
    ∃ v ∈ Icc s t, V g (put (z t) b) - V g (put (z s) b) = slowV g (z v) b * (t-s) := by
  rcases hst.eq_or_lt with he|he
  · subst t; exact ⟨s,⟨le_rfl,le_rfl⟩,by ring⟩
  have hc : ContinuousOn (fun u => V g (put (z u) b)) (Icc s t) := by
    intro u hu
    have hd : Continuous (fun a => put (z a) b) := h.cont.fst.prodMk continuous_const
    exact ((V_cont (p := put (z u) b) g (h.height u (Icc_subset_Icc hs ht hu))).comp
      (f := fun a => put (z a) b) (x := u) hd.continuousAt).continuousWithinAt
  obtain ⟨v,hv,hh⟩ := exists_hasDerivAt_eq_slope _ (fun u => slowV g (z u) b) he hc
    (fun u hu => h.stationary ⟨hs.trans_lt hu.1,hu.2.trans_le ht⟩ b)
  exact ⟨v,Ioo_subset_Icc_self hv, ((eq_div_iff (sub_ne_zero.mpr he.ne')).mp hh).symm⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Local.lean
/-! # Localizing the barrier on a stopped path -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {g c s t : ℝ} {z : ℝ → Point} {T : ℝ → ℝ}

def risk (g : ℝ) (p q : Point) (dt : ℝ) :=
  linV g p * (W q - W p) + quadV g p * ((W q - W p)^2 - dt)

def excess (g : ℝ) (z : ℝ → Point) (T : ℝ → ℝ) (s t : ℝ) :=
  (V g (z (T t)) - (4+g^2)*T t) - (V g (z (T s)) - (4+g^2)*T s) -
    risk g (z (T s)) (z (T t)) (T t - T s)

structure Local (g c : ℝ) (z : ℝ → Point) (T : ℝ → ℝ) : Prop where
  path : Segment g z (T 1)
  cont : ContinuousOn T unit
  mono : MonotoneOn T unit
  initial : T 0 = 0
  bound : ∀ t ∈ Icc 0 (T 1), z t ∈ region c

theorem Local.range (h : Local g c z T) (hs : s ∈ unit) : T s ∈ Icc 0 (T 1) :=
  ⟨h.initial ▸ h.mono (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩) hs hs.1,
   h.mono hs ⟨zero_le_one,le_rfl⟩ hs.2⟩

theorem Local.step (h : Local g c z T) (hg : 0 < g) (hg' : g < 2)
    (hs : s ∈ unit) (ht : t ∈ unit) (hst : s ≤ t) {ε : ℝ}
    (ha : ∀ v ∈ Icc (T s) (T t), (z v,W (z (T t))) ∈ extended c →
      |slowV g (z v) (W (z (T t))) - slowV g (z (T s)) (W (z (T s)))| ≤ ε)
    (hb : ∀ b ∈ uIcc (W (z (T s))) (W (z (T t))), put (z (T s)) b ∈ region c →
      |quadV g (put (z (T s)) b) - quadV g (z (T s))| ≤ ε) :
    excess g z T s t ≤ ε * expense z T s t := by
  have hst' := h.mono hs ht hst
  have hy := h.path.height _ (h.range hs)
  obtain ⟨v,hv,he⟩ := h.path.slow_step (h.range hs).1 hst' (h.range ht).2 (W (z (T t)))
  obtain ⟨b,hb',he'⟩ := second_order (fun b => noise1 g hy b) (fun b => noise2 g hy b)
    (W (z (T s))) (W (z (T t)))
  rw [show put (z (T t)) (W (z (T t))) = z (T t) from rfl] at he
  rw [show put (z (T s)) (W (z (T s))) = z (T s) from rfl] at he'
  have hp := h.bound _ (h.range hs)
  have hq := h.bound _ (h.range ht)
  have hv' := h.bound v (Icc_subset_Icc (h.range hs).1 (h.range ht).2 hv)
  have hle := (abs_le.mp (remainder_le (D := W (z (T t)) - W (z (T s))) (ha v hv ⟨hv',hq.2⟩)
    (hb b hb' ⟨hp.1, uIcc_subset_Icc hp.2 hq.2 hb'⟩) (sub_nonneg.mpr hst'))).2
  have hd := mul_le_mul_of_nonneg_right (drift_bound hg hg' hy) (sub_nonneg.mpr hst')
  unfold excess risk expense cost
  simp only [Function.comp_apply]
  linarith only [hd,hle,he,he']

theorem pay_continuous (g : ℝ) (hc : 0 < c) :
    ContinuousOn (V g) (region c) ∧ ContinuousOn (linV g) (region c) ∧
    ContinuousOn (quadV g) (region c) := by
  have hh (p : Point) (hp : p ∈ region c) :
      ContinuousAt (V g) p ∧ ContinuousAt (linV g) p ∧ ContinuousAt (quadV g) p := by
    have hy : 0 < Y p := hc.trans_le hp.1.2.1.1
    have he := energy_pos g hy
    refine ⟨V_cont g hy,?_⟩
    have ha : ContinuousAt (tilt g) p := by
      unfold tilt X H Y W; unfold Y at hy
      fun_prop (disch := positivity)
    have hv : Continuous (energy g) := by unfold energy X H Y W; fun_prop
    have hx : Continuous (X g) := by unfold X H W; fun_prop
    have hy' : Continuous Y := by unfold Y; fun_prop
    unfold linV quadV angleD
    constructor <;> fun_prop (disch := positivity)
  exact ⟨fun p hp => (hh p hp).1.continuousWithinAt,
    fun p hp => (hh p hp).2.1.continuousWithinAt,fun p hp => (hh p hp).2.2.continuousWithinAt⟩

theorem slow_continuous (g : ℝ) (hc : 0 < c) :
    ContinuousOn (fun u : Point × ℝ => slowV g u.1 u.2) (extended c) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  have hy : 0 < Y u.1 := hc.trans_le hu.1.1.2.1.1
  have he := energy_pos (p := put u.1 u.2) g hy
  have he' := energy_pos g hy
  unfold slowV speed aSpeed vx vy tilt
  unfold energy X Y H W at *
  simp only [put] at *
  fun_prop (disch := positivity)

theorem Local.fine (h : Local g c z T) (hg : 0 < g) (hg' : g < 2) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ unit, ∀ t ∈ unit, s ≤ t → dist s t < δ →
    excess g z T s t ≤ ε * expense z T s t := by
  obtain ⟨i,hi,ha⟩ := uniformContinuousOn_iff.mp
    ((compact_extended c).uniformContinuousOn_of_continuous (slow_continuous g hc)) ε he
  obtain ⟨j,hj,hb⟩ := uniformContinuousOn_iff.mp
    ((compact_region c).uniformContinuousOn_of_continuous (pay_continuous g hc).2.2) ε he
  obtain ⟨l,hl,hd⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (h.path.cont.continuousOn (s := Icc 0 (T 1)))) (min i j) (lt_min hi hj)
  obtain ⟨δ,hδ,hT⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cont) l hl
  refine ⟨δ,hδ,?_⟩
  intro s hs t ht hst hδ'
  have hts := hT _ hs _ ht hδ'
  have hw : dist (W (z (T s))) (W (z (T t))) < min i j :=
    (le_max_right _ _).trans_lt (show max (dist (z (T s)).1 (z (T t)).1)
      (dist (W (z (T s))) (W (z (T t)))) < _ from by
        simpa only [Prod.dist_eq,W] using hd _ (h.range hs) _ (h.range ht) hts)
  have hp := h.bound _ (h.range hs)
  apply h.step hg hg' hs ht hst
  · intro v hv hv'
    have hv₁ := dist_left_le_of_mem_uIcc (show v ∈ uIcc (T s) (T t) by
      rwa [uIcc_of_le (h.mono hs ht hst)])
    have hv₂ := hd _ (h.range hs) _ (Icc_subset_Icc (h.range hs).1 (h.range ht).2 hv)
      (hv₁.trans_lt hts)
    have ha' := ha (z v,W (z (T t))) hv' (z (T s),W (z (T s))) ⟨hp,hp.2⟩
      (by rw [dist_comm,Prod.dist_eq]; exact max_lt (lt_min_iff.mp hv₂).1 (lt_min_iff.mp hw).1)
    exact (Real.dist_eq _ _ ▸ ha'.le)
  · intro b hb' hbb
    have hd' := (dist_left_le_of_mem_uIcc hb').trans_lt (lt_min_iff.mp hw).2
    have hh : dist (put (z (T s)) b) (z (T s)) < j := by
      rw [dist_comm,Prod.dist_eq]
      exact max_lt (by simp [put,hj]) hd'
    have hb₁ := hb _ hbb _ hp hh
    rw [← Real.dist_eq]
    exact hb₁.le

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Control.lean
/-! # Accumulated positive error and an expectation inequality -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

open Finset
variable {g c C : ℝ} {z : ℝ → Point} {T : ℝ → ℝ}

def remainder (g : ℝ) (z : ℝ → Point) (T : ℝ → ℝ) (n : ℕ) :=
  ((V g (z (T 1)) - (4+g^2)*T 1) - (V g (z (T 0)) - (4+g^2)*T 0)) -
    ∑ i ∈ range (n+1), risk g (z (T (node n i))) (z (T (node n (i+1))))
      (T (node n (i+1)) - T (node n i))

theorem remainder_le_sum (n : ℕ) (he : ∀ i < n+1, excess g z T (node n i) (node n (i+1)) ≤
    C * expense z T (node n i) (node n (i+1))) :
    remainder g z T n ≤ C * mass T (W ∘ z ∘ T) n (n+1) := by
  have ht : (∑ i ∈ range (n+1), excess g z T (node n i) (node n (i+1))) =
      remainder g z T n := by
    unfold excess remainder
    rw [sum_sub_distrib, sum_range_sub (fun i => V g (z (T (node n i))) - (4+g^2)*T (node n i)),
      node_zero,node_last]
  rw [← ht,mass,mul_sum]
  exact sum_le_sum fun i hi => he i (mem_range.mp hi)

theorem partition_control (hg : 0 < g) (hg' : g < 2) (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ z T, Local g c z T →
      Controlled (fun n => max (remainder g z T n) 0) (fun n => mass T (W ∘ z ∘ T) n (n+1)) C := by
  obtain ⟨A,hA,ha⟩ := oscillation (compact_extended c) (slow_continuous g hc)
  obtain ⟨B,hB,hb⟩ := oscillation (compact_region c) (pay_continuous g hc).2.2
  refine ⟨max A B,le_max_of_le_left hA,fun z T h => ⟨?_,?_⟩⟩
  · intro n
    have hn : 0 ≤ mass T (W ∘ z ∘ T) n (n+1) := by
      apply sum_nonneg
      intro i hi
      have hi' := mem_range.mp hi
      exact add_nonneg (sub_nonneg.mpr
        (h.mono (node_mem hi'.le) (node_mem hi') (node_mono n i.le_succ))) (sq_nonneg _)
    refine ⟨hn,?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le (remainder_le_sum _ ?_) (mul_nonneg (le_max_of_le_left hA) hn)
    intro i hi
    have hp := h.bound _ (h.range (node_mem hi.le))
    refine h.step hg hg' (node_mem hi.le) (node_mem hi) (node_mono n i.le_succ) ?_ ?_
    · intro v _ hv
      exact (ha _ hv (_,W (z (T (node n i)))) ⟨hp,hp.2⟩).trans (le_max_left _ _)
    · intro b _ hbb
      exact (hb _ hbb _ hp).trans (le_max_right _ _)
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := h.fine hg hg' hc hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le (remainder_le_sum _ ?_) (mul_nonneg hε.le ?_)
    · exact fun i hi => hd _ (node_mem hi.le) _ (node_mem hi)
        (node_mono n i.le_succ) (by rwa [mesh_size])
    · apply sum_nonneg
      intro i hi
      have hi' := mem_range.mp hi
      exact add_nonneg (sub_nonneg.mpr
        (h.mono (node_mem hi'.le) (node_mem hi') (node_mono n i.le_succ))) (sq_nonneg _)


/-- A positive lower bound for the means of nonnegative controlled terms
would allow normalization to a nonzero constant mean. -/
theorem nonpos_of_controlled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R Q : ℕ → Ω → ℝ} {d U : ℝ}
    (hi : ∀ n, Integrable (R n) P) (he : ∀ n, (∫ w, R n w ∂P) = d)
    (hq : ∀ n, Integrable (Q n) P)
    (hv : ∀ n, Integrable (fun w => Q n w ^ 2) P ∧ (∫ w, Q n w ^ 2 ∂P) ≤ U)
    (hc : 0 ≤ C) (hh : ∀ᵐ w ∂P, Controlled (fun n => max (R n w) 0) (fun n => Q n w) C) :
    d ≤ 0 := by
  by_contra! hd
  let A := fun n w => max (R n w) 0
  let m := fun n => ∫ w, A n w ∂P
  have hai (n) : Integrable (A n) P := (hi n).pos_part
  have hle (n) : d ≤ m n := by
    rw [← he n]
    exact integral_mono (hi n) (hai n) (fun w => le_max_left _ _)
  have hm (n) := hd.trans_le (hle n)
  let S := fun n w => d / m n * A n w
  have hs (n) : (∫ w, S n w ∂P) = d := by
    unfold S
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ (hm n).ne'
  apply hd.ne'
  refine zero_of_controlled (fun n => (hai n).const_mul _) hs hq hv hc ?_
  filter_upwards [hh] with w hw
  have hS (n) : |S n w| ≤ |A n w| := by
    rw [show S n w = d / m n * A n w from rfl,abs_mul,abs_of_pos (div_pos hd (hm n))]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (hm n)).mpr (hle n))
  exact ⟨fun n => ⟨(hw.1 n).1,(hS n).trans (hw.1 n).2⟩,fun ε hε =>
    (hw.2 ε hε).mono fun n hn => (hS n).trans hn⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Expectation.lean
/-! # The stopped upper bound for the logarithmic barrier -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {g c A : ℝ} {z : ℝ → Ω → Point} {T : ℝ → Ω → ℝ} {s t : ℝ}

structure Stopped (P : Measure Ω) (ℱ : Filtration ℝ m) (g c A : ℝ)
    (z : ℝ → Ω → Point) (T : ℝ → Ω → ℝ) : Prop where
  compact : 0 < c
  adapted : ∀ t, Measurable[ℱ t] (observe z T t)
  paths : ∀ᵐ w ∂P, Local g c (fun t => z t w) (fun t => T t w)
  driving : Window P ℱ 0 (π/2) (π/2) A (fun _ _ => π/2) T (noise z T)

theorem Stopped.bound (h : Stopped P ℱ g c A z T) (hs : s ∈ unit)
    {f : Point → ℝ} (hc : ContinuousOn f (region c)) :
    ∃ C : ℝ, ∀ᵐ w ∂P, |f (observe z T s w)| ≤ C := by
  obtain ⟨C,hC⟩ := (compact_region c).exists_bound_of_continuousOn hc
  exact ⟨C,h.paths.mono fun w hw => by
    rw [← Real.norm_eq_abs]; exact hC _ (hw.bound _ (hw.range hs))⟩

theorem measurable_coeffs (g : ℝ) :
    Measurable (V g) ∧ Measurable (linV g) ∧ Measurable (quadV g) := by
  have hx : Measurable (X g) := by unfold X H W; fun_prop
  have hy : Measurable Y := by unfold Y; fun_prop
  have he : Measurable (energy g) := by unfold energy; fun_prop
  have ha : Measurable (tilt g) := continuous_arctan.measurable.comp (hx.div hy)
  unfold V linV quadV angleD
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

def net (g : ℝ) (z : ℝ → Ω → Point) (T : ℝ → Ω → ℝ) (s : ℝ) (w : Ω) :=
  V g (observe z T s w) - (4+g^2)*T s w

variable [IsProbabilityMeasure P]

theorem Stopped.fair (h : Stopped P ℱ g c A z T) (hs : s ∈ unit) (hst : s ≤ t) :
    Fair P (fun w => risk g (observe z T s w) (observe z T t w) (T t w - T s w)) := by
  obtain ⟨-,hl,hq⟩ := pay_continuous g h.compact
  obtain ⟨-,hm,hm'⟩ := measurable_coeffs g
  obtain ⟨M,ha⟩ := h.bound hs hl
  obtain ⟨N,hb⟩ := h.bound hs hq
  exact (fair_increment h.driving.mart hst (hm.comp (h.adapted s)) ha).add
    (h.driving.center hs hst (hm'.comp (h.adapted s)) hb)

theorem Stopped.integrable (h : Stopped P ℱ g c A z T) (hs : s ∈ unit) :
    Integrable (net g z T s) P := by
  obtain ⟨C,hC⟩ := h.bound hs (pay_continuous g h.compact).1
  have ht : Integrable (T s) P := by
    apply (integrable_const (μ := P) A).mono'
      ((h.driving.time s).mono (ℱ.le s) le_rfl).aestronglyMeasurable
    filter_upwards [h.driving.paths] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (hw.clock s hs).1]
    exact (hw.clock s hs).2
  refine Integrable.sub ?_ (ht.const_mul (4+g^2))
  apply (integrable_const (μ := P) C).mono'
    (((measurable_coeffs g).1.comp ((h.adapted s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable)
  simpa only [Real.norm_eq_abs,Function.comp_apply] using hC

theorem Stopped.expectation (h : Stopped P ℱ g c A z T) (hg : 0 < g) (hg' : g < 2) :
    (∫ w, net g z T 1 w ∂P) ≤ ∫ w, net g z T 0 w ∂P := by
  let D := fun (n : ℕ) w => remainder g (fun t => z t w) (fun t => T t w) n
  let U := net g z T
  have h1 : Integrable (U 1) P := h.integrable ⟨zero_le_one,le_rfl⟩
  have h0 : Integrable (U 0) P := h.integrable ⟨le_rfl,zero_le_one⟩
  have hd (n : ℕ) : Integrable (D n) P ∧
      (∫ w, D n w ∂P) = (∫ w, U 1 w ∂P) - ∫ w, U 0 w ∂P := by
    let G := fun (i : ℕ) w => risk g (observe z T (node n i) w)
      (observe z T (node n (i+1)) w) (T (node n (i+1)) w - T (node n i) w)
    have hh := Fair.sum (P := P) (V := G) (n := n+1) (fun i hi =>
      h.fair (node_mem (Finset.mem_range.mp hi).le) (node_mono n i.le_succ))
    refine ⟨(h1.sub h0).sub hh.int, ?_⟩
    change (∫ w, ((U 1 - U 0) w - ∑ i ∈ Finset.range (n+1), G i w) ∂P) = _
    rw [integral_sub (h1.sub h0) hh.int,hh.mean,sub_zero]
    simp only [Pi.sub_apply]
    rw [integral_sub h1 h0]
  obtain ⟨C,hC,hh⟩ := partition_control hg hg' h.compact
  apply sub_nonpos.mp
  exact nonpos_of_controlled (fun n => (hd n).1) (fun n => (hd n).2)
    (fun n => (h.driving.mean_bound n).1) h.driving.variance hC
    (h.paths.mono fun _ hw => hh _ _ hw)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Trial.lean
/-! # Sampling a truncated chain before its first exit -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle ProbabilityTheory
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {g : ℝ} {a : ℂ} {e : Chain Ω} {n : ℕ} {U : Ω → ℝ}

/-- Only the coordinates before the first stop must solve the true ODE. -/
structure Trial (P : Measure Ω) (g : ℝ) (a : ℂ) (e : Chain Ω) (n : ℕ) : Prop where
  measurable : ∀ t, Measurable (e.driver t)
  brownian : IsBrownianReal e.driver P
  cont : ∀ w, Continuous (fun t => e.point t w)
  adapted : StronglyAdapted (past e.driver measurable) e.point
  start : ∀ w, e.point 0 w = ((a.re,a.im,1),0)
  valid : ∀ w, Segment g (fun t => e.point t w) (e.stop n w) ∧
    ∀ t ∈ Icc 0 (e.stop n w), e.point t w ∈ region (layer n)

theorem Trial.stop_bound (h : Trial P g a e n) (w : Ω) :
    e.stop n w ∈ Icc 0 (n:ℝ) :=
  first_bounds (margin_cont.comp (h.cont w)) n

theorem Trial.times (h : Trial P g a e n) (t : ℝ) :
    IsStoppingTime (past e.driver h.measurable) (time (e.T n t)) := by
  have ha : StronglyAdapted (past e.driver h.measurable) (fun t w => margin (e.point t w)) :=
    fun t => (margin_cont.measurable.comp (h.adapted t).measurable).stronglyMeasurable
  have hs := (stopping_gate ha (fun w => margin_cont.comp (h.cont w)) n).min_const
    (max t 0 * (n:ℝ))
  intro s
  simpa only [time,Chain.T,Chain.stop,localTime,gate,Function.comp_def,
    atStop,min_comm,WithTop.coe_min] using hs s

theorem Trial.capped (h : Trial P g a e n) (t : ℝ) (w : Ω) :
    e.T n t w ∈ Icc 0 (n:ℝ) := by
  have hb := h.stop_bound w
  exact ⟨le_min (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) hb.1,
    (min_le_right _ _).trans hb.2⟩

theorem Trial.trunc_times (h : Trial P g a e n)
    (hv : IsStoppingTime (past e.driver h.measurable) (time U)) (t : ℝ) :
    IsStoppingTime (past e.driver h.measurable) (time (e.truncation n U t)) := by
  intro s
  simpa only [time,Chain.truncation,WithTop.coe_min] using ((h.times t).min hv) s

theorem Trial.trunc_cap (h : Trial P g a e n) (hv : ∀ w, 0 ≤ U w) (t : ℝ) (w : Ω) :
    e.truncation n U t w ∈ Icc 0 (n:ℝ) :=
  ⟨le_min (h.capped t w).1 (hv w),(min_le_left _ _).trans (h.capped t w).2⟩

theorem Trial.runs (h : Trial P g a e n) (hp : ∀ w, 0 ≤ U w) :
    ∀ᵐ w ∂P, Local g (layer n) (fun t => e.point t w) (fun t => e.truncation n U t w) := by
  filter_upwards [] with w
  have hw := h.valid w
  have hstop : e.truncation n U 1 w ≤ e.stop n w := min_le_of_left_le (min_le_right _ _)
  have h0 : e.T n 0 w = 0 := stop_zero (h.stop_bound w).1
  exact ⟨⟨h.cont w,fun t ht => hw.1.height t (Icc_subset_Icc_right hstop ht),
    fun t ht => hw.1.real t ⟨ht.1,ht.2.trans_le hstop⟩,
    fun t ht => hw.1.imag t ⟨ht.1,ht.2.trans_le hstop⟩⟩,by unfold Chain.truncation Chain.T atStop; fun_prop,
    (e.trunc_mono n U w).monotoneOn _, (congrArg (fun x => min x (U w)) h0).trans
      (min_eq_left (hp w)), fun _ ht => hw.2 _
        ⟨ht.1,ht.2.trans hstop⟩⟩

variable [IsProbabilityMeasure P]

theorem Trial.piece (h : Trial P g a e n)
    (hv : IsStoppingTime (past e.driver h.measurable) (time U)) (hp : ∀ w, 0 ≤ U w) :
    Stopped P (stoppedFiltration (h.trunc_times hv) (e.trunc_mono n U)) g (layer n)
      (n + 1 / layer n) e.point (e.truncation n U) := by
  have hc := layer_pos n
  have hb (w : Ω) : Continuous (fun t => raw e.driver t w) := (h.cont w).snd
  have ht : StronglyAdapted (past e.driver h.measurable) (fun t _ => t) :=
    fun _ => stronglyMeasurable_const
  have hm (t : ℝ) : Measurable[stoppedFiltration (h.trunc_times hv) (e.trunc_mono n U) t]
      (observe e.point (e.truncation n U) t) := by
    have hs := measurable_stoppedValue (h.adapted.isStronglyProgressive_of_continuous h.cont)
      (h.trunc_times hv t)
    unfold stoppedValue time at hs
    simp at hs
    exact hs
  refine ⟨hc,hm,
    h.runs hp,?_,by positivity,fun _ => measurable_const,
    eval_measurable (h.trunc_times hv) (e.trunc_mono n U) ht (fun _ => continuous_id),
    sampled (h.trunc_times hv) (e.trunc_mono n U) (h.trunc_cap hp)
      (noise_martingale h.brownian h.measurable) hb,?_,?_⟩
  · intro x hx
    rw [Icc_self,mem_singleton_iff] at hx
    rw [hx]
    exact ⟨by positivity,half_lt_self pi_pos⟩
  · have hh := sampled (h.trunc_times hv) (e.trunc_mono n U) (h.trunc_cap hp)
      (square_martingale h.brownian h.measurable)
      (fun w => ((hb w).pow 2).sub (NNReal.continuous_coe.comp continuous_real_toNNReal))
    convert hh using 1
    funext t w
    unfold noise W observe Chain.point
    simp only [Real.coe_toNNReal _ (h.trunc_cap hp t w).1]
  · filter_upwards [h.runs hp] with w hh
    have ht' : Continuous (fun t => e.truncation n U t w) := by unfold Chain.truncation Chain.T atStop; fun_prop
    refine ⟨fun _ _ => ⟨le_rfl,le_rfl⟩,?_,?_,continuousOn_const,ht'.continuousOn,
      ((hb w).comp ht').continuousOn,(e.trunc_mono n U w).monotoneOn _,hh.initial,?_⟩
    · intro t _
      exact ⟨(h.trunc_cap hp t w).1,(h.trunc_cap hp t w).2.trans (le_add_of_nonneg_right (by positivity))⟩
    · intro t ht'
      have hl : W (observe e.point (e.truncation n U) t w) ∈ Icc (-1/layer n) (1/layer n) :=
        (hh.bound _ (hh.range ht')).2
      rw [neg_div] at hl
      exact (abs_le.mpr hl).trans (le_add_of_nonneg_left (Nat.cast_nonneg n))
    · intro s _ t _ hst
      exact ⟨s,⟨le_rfl,hst⟩,by simp [drift,cos_pi_div_two]⟩


def finish (e : Chain Ω) (n : ℕ) (M : ℝ) (w : Ω) := min (e.stop n w) M

def scoreV (e : Chain Ω) (g : ℝ) (n : ℕ) (M : ℝ) (w : Ω) :=
  V g (e.point (finish e n M w) w) - (4+g^2)*finish e n M w

theorem Trial.estimate (h : Trial P g a e n) (hg : 0 < g) (hg' : g < 2)
    {M : ℝ} (hm : 0 ≤ M) :
    Integrable (scoreV e g n M) P ∧
      (∫ w, scoreV e g n M w ∂P) ≤ V g ((a.re,a.im,1),0) := by
  have hst : IsStoppingTime (past e.driver h.measurable) (time (fun _ => M)) :=
    isStoppingTime_const _ _
  have hpiece := h.piece hst (fun _ => hm)
  have h1 : net g e.point (e.truncation n (fun _ => M)) 1 = scoreV e g n M := by
    funext w
    unfold net observe scoreV finish Chain.truncation Chain.T
    rw [stop_one (h.stop_bound w).2]
  have h0 : net g e.point (e.truncation n (fun _ => M)) 0 =
      fun _ => V g ((a.re,a.im,1),0) := by
    funext w
    unfold net observe Chain.truncation Chain.T
    rw [stop_zero (h.stop_bound w).1,min_eq_left hm,h.start,mul_zero,sub_zero]
  have hi := hpiece.integrable (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩)
  have hd := hpiece.expectation hg hg'
  rw [h1] at hi
  rw [h1,h0,integral_const,probReal_univ,one_smul] at hd
  exact ⟨hi,hd⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Approximation.lean
/-! # Agreement with the untruncated equation up to the first stop -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g t : ℝ} {a : ℂ} {n : ℕ} {b : ℝ → ℝ} {z : ℂ}

theorem gap (a : ℝ) (z : ℂ) : z.im ≤ ‖z - a‖ := by
  simpa using (Complex.im_le_norm (z - a))

theorem field_eq (h : layer n ≤ ‖z - b t‖) :
    field n b t z = 2 / (z - b t) := by
  rw [field,kernel_exact h,div_eq_mul_inv]

theorem uncut (hb : Continuous b) (ht : 0 < t) (h : layer n ≤ (atTime n b t z).im) :
    HasDerivAt (fun s => atTime n b s z) (2 / (atTime n b t z - b t)) t := by
  rw [← field_eq (h.trans (gap (b t) _)),atTime,max_eq_left ht.le]
  apply (sol_deriv n hb z t).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact congrArg (sol n b z) (max_eq_left (le_of_lt hs))

theorem Driver.trial (h : Driver P B) (g : ℝ)
    (hn : layer n ≤ margin ((a.re,a.im,1),0)) : Trial P g a (approx B g a n) n := by
  refine ⟨h.meas,h.law,h.approx_cont g a n,h.approx_adapted g a n,h.initial g a n,?_⟩
  intro w
  let e := approx B g a n
  let Z := fun t => e.point t w
  have hc := h.approx_cont g a n w
  have hm (s : ℝ) (hs : s ∈ Icc 0 (e.stop n w)) : layer n ≤ margin (Z s) := by
    have hmin := first_interior (margin_cont.comp hc) n hs
    simpa only [Function.comp_apply,strip_margin,h.initial,min_eq_right hn] using hmin
  have hy (s : ℝ) (hs : s ∈ Icc 0 (e.stop n w)) : layer n ≤ Y (Z s) :=
    (hm s hs).trans (min_le_of_left_le (min_le_left _ _))
  have hu (s : ℝ) (hs : s ∈ Ioo 0 (e.stop n w)) :=
    uncut (n := n) (z := a) (h.scaled g w) hs.1 (hy s (Ioo_subset_Icc_self hs))
  refine ⟨⟨hc,fun s hs => (layer_pos n).trans_le (hy s hs),?_,?_⟩,
    fun s hs => margin_region (layer_pos n) (hm s hs)⟩
  · intro s hs
    convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hu s hs) using 1
    simp [vx,Complex.div_re,Complex.normSq_apply,X,H,Y,W,Chain.point,approx,drive,pow_two]
  · intro s hs
    convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hu s hs) using 1
    simp [vy,Complex.div_im,Complex.normSq_apply,X,H,Y,W,Chain.point,approx,drive,pow_two]
    ring

theorem eventually_trial (h : Driver P B) (g : ℝ) (hr : 0 < a.im) :
    ∀ᶠ n in atTop, Trial P g a (approx B g a n) n := by
  have hp : 0 < margin ((a.re,a.im,1),0) := by
    unfold margin Y J
    simp only
    positivity
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)] with n hn
  exact h.trial g hn.le

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Fatou.lean
/-! # Uniform control as the cutoff vanishes -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {g M : ℝ} {a : ℂ} {p : Point}

theorem barrier_lower (hg : 0 < g) (hg' : g < 2) (hy : 0 < Y p) :
    energy g p / 4 ≤ V g p + (beta g)^2 ∧ -beta g * log (Y p) ≤ V g p := by
  have he := energy_pos g hy
  have ht : 0 ≤ weight g * (π^2 - tilt g p ^ 2) := by
    apply mul_nonneg (by unfold weight; positivity)
    have ha : |tilt g p| ≤ π := abs_le.mpr (by
      unfold tilt
      constructor <;> linarith [neg_pi_div_two_lt_arctan (X g p / Y p),
        arctan_lt_pi_div_two (X g p / Y p),pi_pos])
    exact sub_nonneg.mpr (sq_le_sq.mpr (ha.trans (le_abs_self _)))
  have hl := log_le_sub_one_of_pos (half_pos he)
  rw [log_div he.ne' (by norm_num)] at hl
  have hle : log (energy g p) ≤ energy g p / 2 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hy) (beta_pos hg hg').le
  have h₁ : Y p ^ 2 ≤ energy g p := le_add_of_nonneg_left (sq_nonneg _)
  unfold V
  constructor
  · nlinarith [sq_nonneg (beta g - Y p/2), beta_pos hg hg']
  · linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {e : Chain Ω} {n : ℕ}

def budget (e : Chain Ω) (g : ℝ) (n : ℕ) (M : ℝ) (w : Ω) :=
  scoreV e g n M w + ((4+g^2)*M + (beta g)^2)

omit [IsProbabilityMeasure P] in
theorem Trial.controls (h : Trial P g a e n) (hg : 0 < g) (hg' : g < 2)
    (hm : 0 ≤ M) (w : Ω) :
    let p := e.point (finish e n M w) w
    0 < Y p ∧ energy g p / 4 ≤ budget e g n M w ∧ -beta g * log (Y p) ≤ budget e g n M w := by
  have hx : finish e n M w ∈ Icc 0 (e.stop n w) :=
    ⟨le_min (h.stop_bound _).1 hm,min_le_left _ _⟩
  have hy := (h.valid w).1.height _ hx
  obtain ⟨ha,hb⟩ := barrier_lower hg hg' hy
  have hd := mul_le_mul_of_nonneg_left (show finish e n M w ≤ M from min_le_right _ _)
    (show 0 ≤ 4+g^2 by positivity)
  refine ⟨hy,?_,?_⟩ <;> unfold budget scoreV <;> linarith [sq_nonneg (beta g)]

theorem Trial.uniform (h : Trial P g a e n) (hg : 0 < g) (hg' : g < 2)
    (hm : 0 ≤ M) :
    Integrable (budget e g n M) P ∧ (∀ w, 0 ≤ budget e g n M w) ∧
    (∫ w, budget e g n M w ∂P) ≤ V g ((a.re,a.im,1),0) + ((4+g^2)*M + (beta g)^2) := by
  obtain ⟨hi,hb⟩ := h.estimate hg hg' hm
  have hinc (w : Ω) := h.controls hg hg' hm w
  refine ⟨hi.add (integrable_const _),fun w =>
    (div_nonneg (energy_pos g (hinc w).1).le (by norm_num : (0:ℝ) ≤ 4)).trans (hinc w).2.1,?_⟩
  unfold budget
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact add_le_add_left hb _

omit [IsProbabilityMeasure P] in
theorem frequent_bound {f : ℕ → Ω → ℝ} {D : ℝ}
    (h : ∀ᶠ n in atTop, Integrable (f n) P ∧ (∀ w, 0 ≤ f n w) ∧ (∫ w, f n w ∂P) ≤ D) :
    ∀ᵐ w ∂P, ∃ C : ℝ, ∃ᶠ n in atTop, f n w ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let F (n : ℕ) w := ENNReal.ofReal (f (n+N) w)
  have hi (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  have hF (n) : AEMeasurable (F n) P := (hi n).1.aemeasurable.ennreal_ofReal
  have hh (n) : (∫⁻ w, F n w ∂P) ≤ ENNReal.ofReal D := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).1 (Eventually.of_forall (hi n).2.1)]
    exact ENNReal.ofReal_le_ofReal (hi n).2.2
  have hb := (lintegral_liminf_le' (u := atTop) hF).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hh).frequently)
  filter_upwards [ae_lt_top' (AEMeasurable.liminf hF)
    (ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top))] with w hw
  obtain ⟨C,-,hlt,-⟩ := ENNReal.lt_iff_exists_real_btwn.mp hw
  have hc' : 0 < C := lt_of_not_ge fun hle => by
    rw [ENNReal.ofReal_of_nonpos hle] at hlt
    exact (not_lt_of_ge bot_le) hlt
  have hfreq := frequently_lt_of_liminf_lt (h := hlt)
  exact ⟨C,(tendsto_add_atTop_nat N).frequently (hfreq.mono fun n hn =>
    ((ENNReal.ofReal_lt_ofReal_iff hc').mp hn).le)⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Survival.lean
/-! # No finite swallowing of a prescribed interior point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {g M : ℝ} {a : ℂ}

theorem margin_lower (hg : 0 < g) (hg' : g < 2) (C U : ℝ) (hu : 0 ≤ U) :
    ∃ δ > 0, ∀ p : Point, J p = 1 → |W p| ≤ U → 0 < Y p →
      energy g p / 4 ≤ C → -beta g * log (Y p) ≤ C → δ ≤ margin p := by
  let R := 4 * |C| + 2 + g*U + U
  have hr : 0 < R := by unfold R; positivity
  have hb := beta_pos hg hg'
  refine ⟨min (min (exp (-C / beta g)) 1) (1/(1+R)), by positivity,?_⟩
  intro p hj hw hy he hl
  have hY : exp (-C / beta g) ≤ Y p := by
    apply (exp_le_exp.mpr ((div_le_iff₀ hb).mpr (show -C ≤ log (Y p) * beta g by
      linarith))).trans
    rw [exp_log hy]
  have h₁ : |X g p| ≤ 4 * |C| + 1 := by
    unfold energy at he
    rw [abs_le]; constructor <;> nlinarith [le_abs_self C,sq_nonneg (Y p),sq_nonneg (X g p-1),
      sq_nonneg (X g p+1)]
  have h₂ : |Y p| ≤ 4 * |C| + 1 := by
    unfold energy at he
    rw [abs_of_pos hy]
    nlinarith [le_abs_self C,sq_nonneg (X g p),sq_nonneg (Y p-1)]
  have h₃ : |H p| ≤ 4 * |C| + 1 + g*U := by
    rw [show H p = X g p + g * W p by unfold X; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hg]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left hw hg.le)
  have hN : ‖p‖ ≤ R := by
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    change ((|H p| ≤ R ∧ |Y p| ≤ R ∧ |J p| ≤ R) ∧ |W p| ≤ R)
    rw [hj,abs_one]
    unfold R
    have := mul_nonneg hg.le hu
    have := abs_nonneg C
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩
  exact min_le_min (min_le_min hY hj.ge)
    (one_div_le_one_div_of_le (by positivity) (add_le_add_right hN _))

/-- For each compact interval one cutoff works on the entire interval. -/
def Survives (b : ℝ → ℝ) (z : ℂ) : Prop :=
  ∀ M : ℕ, ∃ n, ∀ t ∈ Icc 0 (M:ℝ), layer n < (atTime n b t z).im

variable [IsProbabilityMeasure P]

theorem Driver.clear (h : Driver P B) (hg : 0 < g) (hg' : g < 2)
    (hr : 0 < a.im) (hm : 0 ≤ M) :
    ∀ᵐ w ∂P, ∃ n, ∀ t ∈ Icc 0 M, layer n < (atTime n (drive B g w) t a).im := by
  have ha := eventually_trial h g hr
  have hb := frequent_bound (f := fun n => budget (approx B g a n) g n M)
    (ha.mono fun _ hn => hn.uniform hg hg' hm)
  filter_upwards [hb] with w hw
  obtain ⟨C,hC⟩ := hw
  obtain ⟨U,hU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h.cont w).continuousOn (s := Icc 0 M))
  have hu := (norm_nonneg _).trans (hU 0 ⟨le_rfl,hm⟩)
  obtain ⟨δ,hδ,hd⟩ := margin_lower hg hg' C U hu
  obtain ⟨n,hval,hn,hsmall,hbig⟩ := (hC.and_eventually (ha.and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop M))))).exists
  let e := approx B g a n
  have hs : M < e.stop n w := by
    by_contra! hs
    have h₀ := (hn.stop_bound w).1
    have hh := hn.controls hg hg' hm w
    rw [show finish e n M w = e.stop n w from min_eq_left hs] at hh
    have hu' : |W (e.point (e.stop n w) w)| ≤ U := by
      rw [← Real.norm_eq_abs]
      exact hU _ ⟨h₀,hs⟩
    have hl := hd (e.point (e.stop n w) w) rfl hu' hh.1
      (hh.2.1.trans hval) (hh.2.2.trans hval)
    have he : e.stop n w ∈ candidates (fun s => margin (e.point s w)) n :=
      first_mem (margin_cont.comp (hn.cont w)) n
    rcases he with he|he
    · exact hbig.not_ge (he ▸ hs)
    · have hh' : strip (margin (e.point (e.stop n w) w)) ≤ layer n := he.2
      rw [strip_margin] at hh'
      exact hsmall.not_ge (hl.trans hh')
  refine ⟨n,fun t ht => ?_⟩
  have hi : layer n < margin (e.point t w) := by
    by_contra! he
    have ha' : e.stop n w ≤ t :=
      first_le (f := fun u => margin (e.point u w)) (Or.inr
        ⟨⟨ht.1,ht.2.trans hbig.le⟩,by simpa only [mem_ofPred_eq,strip_margin] using he⟩)
    exact hs.not_ge (ha'.trans ht.2)
  exact hi.trans_le (min_le_of_left_le (min_le_left _ _))

theorem Driver.survives (h : Driver P B) (hg : 0 < g) (hg' : g < 2) (hr : 0 < a.im) :
    ∀ᵐ w ∂P, Survives (drive B g w) a :=
  ae_all_iff.mpr fun n => h.clear hg hg' hr (Nat.cast_nonneg n)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Flow.lean
/-! # The canonical Loewner map on the surviving domain -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {n m : ℕ} {b : ℝ → ℝ} {T t : ℝ} {x y : ℂ}

/-- At points not surviving to time t the total function has no prescribed value. -/
def G (b : ℝ → ℝ) (t : ℝ) (z : ℂ) := limUnder atTop (fun n => atTime n b t z)

/-- The truncation at n is inactive through time T, uniformly in time. -/
def Safe (n : ℕ) (b : ℝ → ℝ) (x : ℂ) (T : ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, layer n < ‖atTime n b s x - b s‖

def Domain (b : ℝ → ℝ) (T : ℝ) := {x | ∃ n, Safe n b x T}

theorem G_zero (b : ℝ → ℝ) : G b 0 = id := by
  funext x
  simp [G,atTime,sol_zero]
  exact tendsto_const_nhds.limUnder_eq

theorem Safe.open_set (n : ℕ) (hb : Continuous b) (T : ℝ) :
    IsOpen {x | Safe n b x T} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have ho : IsOpen {p : ℝ × ℂ | layer n < ‖atTime n b p.1 p.2 - b p.1‖} :=
    isOpen_lt continuous_const ((joint n hb).sub (hb.comp continuous_fst).ofReal).norm
  obtain ⟨U,D,-,hop,hU,hD,h⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := T)) (isCompact_singleton (x := x)) ho (by
      rintro ⟨s,_⟩ ⟨hs,(rfl : _ = x)⟩
      exact hx s hs)
  exact mem_of_superset (hop.mem_nhds (singleton_subset_iff.mp hD))
    (fun _ hy s hs => h (mk_mem_prod (hU hs) hy))

theorem open_domain (hb : Continuous b) (T : ℝ) : IsOpen (Domain b T) := by
  simp only [Domain,ofPred_exists]
  exact isOpen_iUnion fun n => Safe.open_set n hb T

theorem Safe.safe_sol (h : Safe n b x T) (ht : t ∈ Icc 0 T) :
    layer n < ‖sol n b x t - b t‖ := by
  simpa only [atTime,max_eq_left ht.1] using h t ht

theorem Safe.ode (h : Safe n b x T) (hb : Continuous b) (ht : t ∈ Icc 0 T) :
    HasDerivAt (sol n b x) (2/(sol n b x t - b t)) t := by
  rw [← field_eq (h.safe_sol ht).le]
  exact sol_deriv n hb x t

theorem Safe.matching (h : Safe n b x T) (hb : Continuous b) (hm : layer m ≤ layer n) :
    EqOn (sol n b x) (sol m b x) (Icc 0 T) := by
  apply unique hb (sol_zero n b x) (sol_cont n hb x).continuousOn
  intro s hs
  have ht := Ico_subset_Icc_self hs
  rw [field_eq (hm.trans (h.safe_sol ht).le)]
  exact h.ode hb ht

theorem Safe.finer (h : Safe n b x T) (hb : Continuous b) (hm : layer m ≤ layer n) :
    Safe m b x T := by
  intro s hs
  rw [atTime,max_eq_left hs.1,← h.matching hb hm hs]
  exact hm.trans_lt (h.safe_sol hs)

theorem Safe.stable (h : Safe n b x T) (hb : Continuous b) (ht : t ∈ Icc 0 T) :
    ∀ᶠ m in atTop, atTime m b t x = sol n b x t := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (layer_pos n))] with m hm
  rw [atTime,max_eq_left ht.1]
  exact (h.matching hb hm.le ht).symm

theorem Safe.eq_sol (h : Safe n b x T) (hb : Continuous b) (ht : t ∈ Icc 0 T) :
    G b t x = sol n b x t :=
  (tendsto_nhds_of_eventually_eq (h.stable hb ht)).limUnder_eq

theorem Safe.eq_atTime (h : Safe n b x T) (hb : Continuous b) (hT : 0 ≤ T) (ht : t ≤ T) :
    G b t x = atTime n b t x := by
  have he : G b t x = G b (max t 0) x := by simp only [G,atTime,max_assoc,max_self]
  rw [he]
  exact h.eq_sol hb ⟨le_max_right _ _,max_le ht hT⟩

theorem Safe.time (h : Safe n b x T) (hb : Continuous b) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => G b s x) (2 / (G b t x - b t)) t := by
  rw [h.eq_sol hb (Ioo_subset_Icc_self ht)]
  apply (h.ode hb (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact h.eq_sol hb hs

theorem Safe.local_eq (h : Safe n b x T) (hb : Continuous b) (hT : 0 ≤ T) (ht : t < T) :
    (fun p : ℝ × ℂ => G b p.1 p.2) =ᶠ[𝓝 (t,x)] fun p => atTime n b p.1 p.2 := by
  filter_upwards [prod_mem_nhds (gt_mem_nhds ht) ((Safe.open_set n hb T).mem_nhds h)]
    with p hp
  exact Safe.eq_atTime hp.2 hb hT (le_of_lt hp.1)

theorem Survives.represent (h : Survives b x) (t : ℝ) :
    ∃ T n, 0 < T ∧ t < T ∧ Safe n b x T ∧
      ∀ s ∈ Icc 0 T, layer n < (atTime n b s x).im := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max t 0)
  obtain ⟨n,hn⟩ := h M
  exact ⟨M,n,(max_lt_iff.mp hM).2,(max_lt_iff.mp hM).1,
    fun s hs => (hn s hs).trans_le (gap (b s) _),hn⟩

theorem Survives.height (h : Survives b x) (hb : Continuous b) (ht : 0 ≤ t) :
    0 < (G b t x).im := by
  obtain ⟨T,n,hT,hh,hn,hy⟩ := h.represent t
  rw [hn.eq_atTime hb hT.le hh.le]
  exact (layer_pos n).trans (hy t ⟨ht,hh.le⟩)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Separation.lean
/-! # The exact difference of two Loewner trajectories -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {n : ℕ} {b : ℝ → ℝ} {T t : ℝ} {x y : ℂ}

def inverseGap (n : ℕ) (b : ℝ → ℝ) (x : ℂ) (t : ℝ) :=
  kernel n (atTime n b t x - b t)

def factorRate (n : ℕ) (b : ℝ → ℝ) (x y : ℂ) (t : ℝ) :=
  (-2:ℂ) * inverseGap n b x t * inverseGap n b y t

def factor (n : ℕ) (b : ℝ → ℝ) (x y : ℂ) (t : ℝ) :=
  Complex.exp (∫ s in (0:ℝ)..t, factorRate n b x y s)

theorem kernel_cont (n : ℕ) : Continuous (kernel n) := by
  have hf : Continuous (floorRad n) := continuous_const.max continuous_norm
  have hn (z : ℂ) := Complex.ofReal_ne_zero.mpr (floor_pos n z).ne'
  exact (continuous_star.div hf.ofReal hn).div hf.ofReal hn

theorem factorRate_cont (n : ℕ) (hb : Continuous b) (x : ℂ) :
    Continuous (Function.uncurry (factorRate n b x)) := by
  have h : Continuous (fun p : ℂ × ℝ => inverseGap n b p.1 p.2) :=
    (kernel_cont n).comp (((joint n hb).comp continuous_swap).sub (hb.comp continuous_snd).ofReal)
  have hx : Continuous (fun p : ℂ × ℝ => inverseGap n b x p.2) :=
    h.comp (continuous_const.prodMk continuous_snd)
  exact (continuous_const.mul hx).mul h

theorem rate_cont (n : ℕ) (hb : Continuous b) (x y : ℂ) : Continuous (factorRate n b x y) :=
  (factorRate_cont n hb x).comp (continuous_const.prodMk continuous_id)

theorem factor_cont_space (n : ℕ) (hb : Continuous b) (x : ℂ) (t : ℝ) :
    Continuous (fun y => factor n b x y t) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (factorRate_cont n hb x) 0 t).cexp

theorem factor_deriv (n : ℕ) (hb : Continuous b) (x y : ℂ) (t : ℝ) :
    HasDerivAt (factor n b x y) (factor n b x y t * factorRate n b x y t) t := by
  have h := rate_cont n hb x y
  exact (intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 t) (h.stronglyMeasurable.stronglyMeasurableAtFilter)
    h.continuousAt).cexp

theorem Safe.gap_ne (h : Safe n b x T) (ht : t ∈ Icc 0 T) :
    sol n b x t - b t ≠ 0 := norm_pos_iff.mp ((layer_pos n).trans (h.safe_sol ht))

theorem Safe.rate_eq (hx : Safe n b x T) (hy : Safe n b y T) (ht : t ∈ Icc 0 T) :
    (2:ℂ) / (sol n b y t - b t) - 2 / (sol n b x t - b t) =
      (sol n b y t - sol n b x t) * factorRate n b x y t := by
  have h₁ := hx.gap_ne ht
  have h₂ := hy.gap_ne ht
  simp only [factorRate,inverseGap,atTime,max_eq_left ht.1,
    kernel_exact (hx.safe_sol ht).le,kernel_exact (hy.safe_sol ht).le]
  field_simp
  ring

theorem Safe.difference (hx : Safe n b x T) (hy : Safe n b y T) (hb : Continuous b)
    (ht : t ∈ Icc 0 T) :
    sol n b y t - sol n b x t = (y-x) * factor n b x y t := by
  let d := fun s => (sol n b y s - sol n b x s) / factor n b x y s
  have hn (s) : factor n b x y s ≠ 0 := Complex.exp_ne_zero _
  have h (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt d (0:ℂ) s := by
    have he := ((hy.ode hb hs).sub (hx.ode hb hs)).div (factor_deriv n hb x y s) (hn s)
    rw [hx.rate_eq hy hs,Pi.sub_apply,show
      (sol n b y s - sol n b x s) * factorRate n b x y s * factor n b x y s -
        (sol n b y s - sol n b x s) * (factor n b x y s * factorRate n b x y s) = 0 by ring,
      zero_div] at he
    exact he
  have he := (convex_Icc (𝕜 := ℝ) 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℂ)) (fun s hs => (h s hs).hasDerivWithinAt)
    (fun _ _ => (norm_zero (E := ℂ)).le) (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at he
  have h0 : d 0 = y-x := by simp [d,factor,sol_zero]
  exact (div_eq_iff (hn t)).mp (he.trans h0)

theorem Safe.derivative (hx : Safe n b x T) (hb : Continuous b) (ht : t ∈ Icc 0 T) :
    HasDerivAt (G b t) (factor n b x x t) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((factor_cont_space n hb x t).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {x}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((Safe.open_set n hb T).mem_nhds hx)] with y hy hs
  rw [slope_def_field,Safe.eq_sol hs hb ht,hx.eq_sol hb ht,hx.difference hs hb ht]
  exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr (show y ≠ x from hy))).symm

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Regularity.lean
/-! # Univalence, time continuity, and the Stage 4 complex evolution -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {b : ℝ → ℝ} {T t g r : ℝ} {x y : ℂ} {n : ℕ}

theorem Safe.separate (hx : Safe n b x T) (hy : Safe n b y T)
    (hb : Continuous b) (ht : t ∈ Icc 0 T) (he : G b t x = G b t y) : x = y := by
  rw [hx.eq_sol hb ht,hy.eq_sol hb ht] at he
  have hd := hx.difference hy hb ht
  rw [he,sub_self] at hd
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right
    (show factor n b x y t ≠ 0 from Complex.exp_ne_zero _))).symm

theorem injective (hb : Continuous b) (ht : 0 ≤ t) : InjOn (G b t) (Domain b t) := by
  rintro x ⟨n,hx⟩ y ⟨m,hy⟩ he
  rcases le_total (layer m) (layer n) with h|h
  · exact (hx.finer hb h).separate hy hb ⟨ht,le_rfl⟩ he
  · exact hx.separate (hy.finer hb h) hb ⟨ht,le_rfl⟩ he

theorem regular (hb : Continuous b) (ht : 0 ≤ t) (hx : x ∈ Domain b t) :
    deriv (G b t) x ≠ 0 := by
  obtain ⟨n,hn⟩ := hx
  rw [(hn.derivative hb ⟨ht,le_rfl⟩).deriv]
  exact Complex.exp_ne_zero _

theorem holomorphic (hb : Continuous b) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (G b t) (Domain b t) :=
  fun _ hx => (differentiableAt_of_deriv_ne_zero (regular hb ht hx)).differentiableWithinAt

theorem Safe.factor_eq (h : Safe n b x T) (hb : Continuous b) (hT : 0 ≤ T) (ht : t ≤ T) :
    deriv (G b t) x = factor n b x x (max t 0) := by
  have he : G b t = G b (max t 0) := by funext a; simp only [G,atTime,max_assoc,max_self]
  rw [he]
  exact (h.derivative hb ⟨le_max_right _ _, max_le ht hT⟩).deriv

theorem Survives.time_cont (hx : Survives b x) (hb : Continuous b) :
    Continuous (fun t => G b t x) ∧ Continuous (fun t => deriv (G b t) x) := by
  simp only [continuous_iff_continuousAt]
  constructor <;> intro t <;> obtain ⟨T,n,hT,ht,h,-⟩ := hx.represent t
  · have he := ((joint n hb).continuousAt (x := (t,x))).congr (h.local_eq hb hT.le ht).symm
    exact he.comp (f := fun s : ℝ => (s,x)) (continuous_id.prodMk continuous_const).continuousAt
  · have hc : Continuous (factor n b x x) := continuous_iff_continuousAt.mpr
      fun s => (factor_deriv n hb x x s).continuousAt
    apply (hc.comp (continuous_id.max (continuous_const (y := (0:ℝ))))).continuousAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact h.factor_eq hb hT.le (le_of_lt hs)

theorem Safe.velocity (h : Safe n b x T) (hb : Continuous b) (ht : t ∈ Ioo 0 T) :
    ContinuousAt (fun p : ℝ × ℂ => 2 / (G b p.1 p.2 - b p.1)) (t,x) := by
  have hc := ((joint n hb).continuousAt (x := (t,x))).congr
    (h.local_eq hb (ht.1.trans ht.2).le ht.2).symm
  refine continuousAt_const.div (hc.sub (hb.comp continuous_fst).ofReal.continuousAt) ?_
  change G b t x - b t ≠ 0
  rw [h.eq_sol hb (Ioo_subset_Icc_self ht)]
  exact h.gap_ne (Ioo_subset_Icc_self ht)

theorem Survives.evolution {B : ℝ → ℝ} (hb : Continuous B)
    (hx : Survives (fun t => g * B t) (Geometry.mark r)) :
    Geometry.Evolution g r B (G (fun t => g * B t)) := by
  let b := fun t => g * B t
  have hc : Continuous b := continuous_const.mul hb
  refine ⟨G_zero b,fun t ht => hx.height hc ht,?_,?_⟩
  · intro t ht
    obtain ⟨T,n,-,hh,h,-⟩ := hx.represent t
    rw [(h.derivative hc ⟨ht,hh.le⟩).deriv]
    exact Complex.exp_ne_zero _
  · intro t ht
    obtain ⟨T,n,-,hh,h,-⟩ := hx.represent t
    refine ⟨{z | Safe n b z T},Safe.open_set n hc T,h,?_,fun z hz =>
      Safe.velocity hz hc ⟨ht,hh⟩⟩
    filter_upwards [Ioo_mem_nhds ht hh] with s hs
    exact ⟨fun z hz => (Safe.derivative hz hc (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt,
      fun z hz => Safe.time hz hc hs⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Adapted.lean
/-! # Adaptedness of the untruncated flow and of its spatial derivative -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle ProbabilityTheory Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {b : ℝ → ℝ} {x : ℂ}

def stepPoint (x : ℂ) (n : ℕ) := x + (layer n : ℂ)

theorem step_limit (x : ℂ) : Tendsto (stepPoint x) atTop (𝓝[≠] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
  · have hl : Tendsto layer atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    unfold stepPoint
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).const_add x
  · simp [stepPoint,(layer_pos n).ne']

theorem Survives.limit (hx : Survives b x) (hb : Continuous b) (t : ℝ) :
    Tendsto (fun n => atTime n b t x) atTop (𝓝 (G b t x)) := by
  obtain ⟨T,n,hT,ht,h,-⟩ := hx.represent t
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (layer_pos n))] with m hm
  exact ((h.finer hb hm.le).eq_atTime hb hT.le ht.le).symm

/-- One safe open neighborhood suffices for all the late difference quotients. -/
theorem Survives.derivative_limit (hx : Survives b x) (hb : Continuous b) (t : ℝ) :
    Tendsto (fun n => (atTime n b t (stepPoint x n) - atTime n b t x) / (stepPoint x n - x))
      atTop (𝓝 (deriv (G b t) x)) := by
  obtain ⟨T,n,hT,ht,h,-⟩ := hx.represent t
  have hd : DifferentiableAt ℂ (G b t) x := by
    apply differentiableAt_of_deriv_ne_zero
    rw [h.factor_eq hb hT.le ht.le]
    exact Complex.exp_ne_zero _
  apply ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp (step_limit x)).congr'
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (layer_pos n)),((step_limit x).mono_right nhdsWithin_le_nhds).eventually
      ((Safe.open_set n hb T).mem_nhds h)] with m hm hs
  rw [Function.comp_apply,slope_def_field,
    (Safe.finer hs hb hm.le).eq_atTime hb hT.le ht.le,(h.finer hb hm.le).eq_atTime hb hT.le ht.le]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {g r : ℝ}

def flow (B : ℝ≥0 → Ω → ℝ) (g : ℝ) : Flow Ω :=
  ⟨B,fun t w => G (drive B g w) t⟩

theorem observed_limit {u : Ω → ℝ → ℝ} (hu : ∀ w, Continuous (u w))
    (hs : ∀ w, Survives (u w) x) (t : ℝ)
    (hm : ∀ n z, Measurable (fun w => atTime n (u w) t z)) :
    Measurable (fun w => G (u w) t x) ∧ Measurable (fun w => deriv (G (u w) t) x) := by
  constructor
  · exact measurable_of_tendsto_metrizable (fun n => hm n x)
      (tendsto_pi_nhds.mpr fun w => (hs w).limit (hu w) t)
  · exact measurable_of_tendsto_metrizable
      (fun n => ((hm n (stepPoint x n)).sub (hm n x)).div
        (measurable_const (a := stepPoint x n - x)))
      (tendsto_pi_nhds.mpr fun w => (hs w).derivative_limit (hu w) t)

theorem Driver.observed (h : Driver P B) (hs : ∀ w, Survives (drive B g w) x) (t : ℝ) :
    Measurable[past B h.meas t] (fun w => G (drive B g w) t x) ∧
    Measurable[past B h.meas t] (fun w => deriv (G (drive B g w) t) x) := by
  have hm := fun n z => h.adapted g n z t
  have hu := h.scaled g
  let _ := past B h.meas t
  exact observed_limit hu hs t hm

theorem Driver.system (h : Driver P B) (hs : ∀ w, Survives (drive B g w) (mark r)) :
    System P g r ((flow B g).chain r) := by
  have hc (w : Ω) : Continuous (fun t => ((flow B g).chain r).point t w) := by
    obtain ⟨hu,hd⟩ := (hs w).time_cont (h.scaled g w)
    exact (hu.re.prodMk (hu.im.prodMk hd.norm)).prodMk (h.cont w)
  refine ⟨h.meas,h.law,hc,?_,Eventually.of_forall fun w => ?_⟩
  · intro t
    obtain ⟨hu,hd⟩ := h.observed hs t
    exact (((Complex.continuous_re.measurable.comp hu).prodMk
      ((Complex.continuous_im.measurable.comp hu).prodMk (continuous_norm.measurable.comp hd))).prodMk
      (adapted_raw h.meas t).measurable).stronglyMeasurable
  · exact (Survives.evolution (g := g) (h.cont w) (hs w)).orbit
      (by simpa [raw] using h.starts w) (hc w)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Version.lean
/-! # Continuous versions and survival for the original Brownian motion -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle ProbabilityTheory Thesis.Geometry TopologicalSpace
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {B C : ℝ≥0 → Ω → ℝ} {g r : ℝ} {z : ℂ}

/-- Remove just one measurable null set for all observations at once. -/
theorem full_set {q : Ω → Prop} (hq : ∀ᵐ w ∂P, q w) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ w ∂P, w ∈ S) ∧ ∀ w ∈ S, q w := by
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hq)
  refine ⟨Nᶜ,hm.compl,ae_iff.mpr (by simpa using hn),fun w hw => ?_⟩
  exact of_not_not fun h => hw (hN h)

omit m in
theorem same_driver {w : Ω} (he : ∀ t, B t w = C t w) (g : ℝ) :
    drive B g w = drive C g w := by
  funext t
  simp only [drive,raw,he]

/-- Only the countably many coordinates in a dense set need measurable replacements. -/
theorem continuous_version (hB : IsBrownianReal B P) :
    ∃ C, Driver P C ∧ ∀ᵐ w ∂P, ∀ t, B t w = C t w := by
  classical
  let d := denseSeq ℝ≥0
  let F := fun n => (hB.aemeasurable (d n)).mk (B (d n))
  have hf : ∀ᵐ w ∂P, ∀ n, B (d n) w = F n w :=
    ae_all_iff.mpr fun n => (hB.aemeasurable (d n)).ae_eq_mk
  obtain ⟨S,hm,hs,hh⟩ := full_set (hB.cont.and (hB.eval_zero_ae_eq_zero.and hf))
  let C := fun t w => if w ∈ S then B t w else 0
  have he : ∀ᵐ w ∂P, ∀ t, B t w = C t w :=
    hs.mono fun w hw t => (ite_eq_left hw).symm
  have hc (w : Ω) : Continuous (fun t => C t w) := by
    by_cases hw : w ∈ S
    · simpa only [C,ite_eq_left hw] using (hh w hw).1
    · simp only [C,ite_eq_right hw]
      exact continuous_const
  refine ⟨C,⟨?_,⟨hB.toIsPreBrownianReal.congr (fun t => he.mono fun w hw => hw t),
    Eventually.of_forall hc⟩,hc,?_⟩,he⟩
  · have hd (s : ℝ≥0) (hs : s ∈ range d) : Measurable (C s) := by
      obtain ⟨n,rfl⟩ := hs
      have he' : C (d n) = fun w => if w ∈ S then F n w else 0 := by
        funext w
        by_cases hw : w ∈ S
        · exact (ite_eq_left hw).trans (((hh w hw).2.2 n).trans (ite_eq_left hw).symm)
        · exact (ite_eq_right hw).trans (ite_eq_right hw).symm
      rw [he']
      exact Measurable.ite hm (hB.aemeasurable _).measurable_mk measurable_const
    intro t
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp ((denseRange_denseSeq ℝ≥0) t)
    exact measurable_of_tendsto_metrizable (fun n => hd _ (hu n))
      (tendsto_pi_nhds.mpr fun w => (hc w).continuousAt.tendsto.comp ht)
  · intro w
    by_cases hw : w ∈ S
    · exact (ite_eq_left hw).trans (hh w hw).2.1
    · exact ite_eq_right hw

theorem non_swallowing (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hz : 0 < z.im) : ∀ᵐ w ∂P, Survives (drive B g w) z := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc,he⟩ := continuous_version hB
  filter_upwards [he,hc.survives hg hg' hz] with w hw hs
  rwa [same_driver hw g]

/-- A modification for the everywhere continuous marked chain of Stage 3. -/
structure Version (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g r : ℝ) (C : ℝ≥0 → Ω → ℝ) : Prop where
  driver : Driver P C
  same : ∀ᵐ w ∂P, ∀ t, B t w = C t w
  good : ∀ w, Survives (drive C g w) (mark r)

theorem exists_version (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) (hr : 0 < r) :
    ∃ C, Version P B g r C := by
  classical
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨A,ha,he⟩ := continuous_version hB
  have ht : 0 < (mark r).im := by simpa [mark] using hr
  obtain ⟨S,hm,hs,hh⟩ := full_set (ha.survives hg hg' ht)
  obtain ⟨v,hv⟩ := hs.exists
  let pick := fun w => if w ∈ S then w else v
  have hp : Measurable pick := Measurable.ite hm measurable_id measurable_const
  let C := fun t w => A t (pick w)
  have he' : ∀ᵐ w ∂P, ∀ t, A t w = C t w :=
    hs.mono fun w hw t => congrArg (A t) (ite_eq_left hw).symm
  have hc (w : Ω) : Continuous (fun t => C t w) := ha.paths (pick w)
  refine ⟨C,⟨⟨fun t => (ha.meas t).comp hp,
    ⟨ha.law.toIsPreBrownianReal.congr (fun t => he'.mono fun w hw => hw t),
      Eventually.of_forall hc⟩,hc,fun w => ha.starts (pick w)⟩,?_,?_⟩⟩
  · exact (he.and he').mono fun w hw t => (hw.1 t).trans (hw.2 t)
  · intro w
    exact hh (pick w) (by unfold pick; split <;> assumption)

theorem Version.system (h : Version P B g r C) : System P g r ((flow C g).chain r) :=
  h.driver.system h.good

theorem versions (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∃ C : ℝ → ℝ≥0 → Ω → ℝ, ∀ r > 0, Version P B g r (C r) := by
  classical
  have hh (r : ℝ) : ∃ C, 0 < r → Version P B g r C := by
    by_cases hr : 0 < r
    · obtain ⟨C,hc⟩ := exists_version hB hg hg' hr
      exact ⟨C,fun _ => hc⟩
    · exact ⟨B,fun h => (hr h).elim⟩
  exact ⟨fun r => (hh r).choose,fun r => (hh r).choose_spec⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Radius.lean
/-! # The scalar radius law directly for the given Brownian driver -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle ProbabilityTheory Thesis.Geometry Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {B C : ℝ≥0 → Ω → ℝ} {g r : ℝ}

theorem Version.points (h : Version P B g r C) :
    ∀ᵐ w ∂P, ∀ t, ((flow B g).chain r).point t w = ((flow C g).chain r).point t w := by
  filter_upwards [h.same] with w hw t
  simp only [Chain.point,Flow.chain,flow,same_driver hw,raw,hw]

theorem Version.left_eq (h : Version P B g r C) :
    left g ((flow B g).chain r) =ᵐ[P] left g ((flow C g).chain r) := by
  filter_upwards [h.points] with w hw
  simp only [left,mem_ofPred_eq,hw]

theorem Version.law_eq (h : Version P B g r C) :
    law P g r ((flow B g).chain r) = law P g r ((flow C g).chain r) := by
  rw [law,law,ProbabilityTheory.cond,ProbabilityTheory.cond,
    Measure.restrict_congr_set h.left_eq,measure_congr h.left_eq]
  apply Measure.map_congr
  apply Filter.Eventually.filter_mono
    (cond_absolutelyContinuous (s := left g ((flow C g).chain r)) (μ := P)).ae_le
  filter_upwards [h.points] with w hw
  simp only [terminal,hw]

theorem brownian_mass (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    Tendsto (fun r => r ^ (-(shape g)) * (P (left g ((flow B g).chain r))).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 (massConstant (shape g))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc⟩ := versions hB hg hg'
  apply (side_mass (P := P) (E := fun r => (flow (C r) g).chain r) hg hg'
    (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (hc r hr).system)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [measure_congr (hc r hr).left_eq]

/-- No chain, map, stopping-time assumptions or limiting law are inputs. -/
theorem brownian_radius (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2) :
    ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ Ioc (0:ℝ) 1) ∧
      Weak (family P g (flow B g).chain) ρ ∧ ∀ a : ℝ,
      (∫⁻ y, ENNReal.ofReal (y ^ (2 * delta g a - 2)) ∂ρ) =
        if g / 2 < a ∧ a < Q g + 2/g then
          ENNReal.ofReal (Real.Gamma (2*a/g - 1) * Real.Gamma (8/g^2+1-2*a/g) /
            Real.Gamma (8/g^2-1))
        else ∞ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,hc⟩ := versions hB hg hg'
  let E := fun r => (flow (C r) g).chain r
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), System P g r (E r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hc r hr).system
  have same (ρ : Measure ℝ) : Weak (family P g (flow B g).chain) ρ ↔
      Weak (family P g E) ρ := by
    have he (f : ℝ → ℝ) :
        (fun r => ∫ y, f y ∂family P g (flow B g).chain r) =ᶠ[𝓝[>] (0:ℝ)]
          fun r => ∫ y, f y ∂family P g E r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [family,E,(hc r hr).law_eq]
    exact ⟨fun h f hf => (h f hf).congr' (he f),fun h f hf => (h f hf).congr' (he f).symm⟩
  simp_rw [same]
  exact radius_from_loewner hg hg' hs

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Domain.lean
/-! # Maximality, uniqueness and the composition law on the domain of existence -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {b : ℝ → ℝ} {T t s : ℝ} {z : ℂ} {u : ℝ → ℂ}

/-- Classical solution through a finite horizon, disjoint from the pole. -/
structure Solution (b : ℝ → ℝ) (z : ℂ) (T : ℝ) (u : ℝ → ℂ) : Prop where
  start : u 0 = z
  cont : ContinuousOn u (Icc 0 T)
  avoids : ∀ s ∈ Icc 0 T, u s - b s ≠ 0
  ode : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (2 / (u s - b s)) (Ici s) s

theorem Solution.unique_on (h : Solution b z T u) (hb : Continuous b) (ht : 0 ≤ T) :
    z ∈ Domain b T ∧ EqOn u (fun s => G b s z) (Icc 0 T) := by
  obtain ⟨v,hv,hl⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ht) (h.cont.sub hb.ofReal.continuousOn).norm
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (norm_pos_iff.mpr (h.avoids v hv)))).exists
  have hgap (s) (hs : s ∈ Icc 0 T) : layer n < ‖u s - b s‖ := lt_of_lt_of_le hn (hl hs)
  have he : EqOn u (sol n b z) (Icc 0 T) := by
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun a _ => (field_lip n b a).lipschitzOnWith) h.cont _ (fun _ _ => mem_univ _)
      (sol_cont n hb z).continuousOn (fun a _ => (sol_deriv n hb z a).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (h.start.trans (sol_zero n b z).symm)
    intro s hs
    rw [field_eq (hgap s (Ico_subset_Icc_self hs)).le]
    exact h.ode s hs
  have hsafe : Safe n b z T := by
    intro s hs
    rw [atTime,max_eq_left hs.1,← he hs]
    exact hgap s hs
  exact ⟨⟨n,hsafe⟩,fun s hs => (he hs).trans (hsafe.eq_sol hb hs).symm⟩

theorem solved (hz : z ∈ Domain b T) (hb : Continuous b) :
    Solution b z T (fun s => G b s z) := by
  obtain ⟨n,h⟩ := hz
  have he : EqOn (fun s => G b s z) (sol n b z) (Icc 0 T) :=
    fun _ hs => h.eq_sol hb hs
  refine ⟨by simp [G_zero],(sol_cont n hb z).continuousOn.congr he,?_,?_⟩
  · intro s hs
    rw [h.eq_sol hb hs]
    exact h.gap_ne hs
  · intro s hs
    have h₁ := Ico_subset_Icc_self hs
    rw [h.eq_sol hb h₁]
    apply (h.ode hb h₁).hasDerivWithinAt.congr_of_eventuallyEq _ (he h₁)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2)]
      with v hv hv'
    exact he ⟨hs.1.trans hv,(le_of_lt hv')⟩

theorem domain_iff (hb : Continuous b) (ht : 0 ≤ T) :
    z ∈ Domain b T ↔ ∃ u, Solution b z T u :=
  ⟨fun hz => ⟨_,solved hz hb⟩,fun ⟨_,hu⟩ => (hu.unique_on hb ht).1⟩

theorem restart (hb : Continuous b) (hs : 0 ≤ s) (ht : 0 ≤ t) (hz : z ∈ Domain b (s+t)) :
    G b s z ∈ Domain (fun v => b (s+v)) t ∧
    G (fun v => b (s+v)) t (G b s z) = G b (s+t) z := by
  obtain ⟨n,h⟩ := hz
  have hi (v) (hv : v ∈ Icc 0 t) : s+v ∈ Icc 0 (s+t) :=
    ⟨add_nonneg hs hv.1,add_le_add_right hv.2 _⟩
  have he : Solution (fun v => b (s+v)) (G b s z) t (fun v => sol n b z (s+v)) := by
    refine ⟨by rw [add_zero,h.eq_sol hb ⟨hs,le_add_of_nonneg_right ht⟩],
      ((sol_cont n hb z).comp (continuous_const.add continuous_id)).continuousOn,
      fun v hv => h.gap_ne (hi v hv),?_⟩
    intro v hv
    have hd := (h.ode hb (hi v (Ico_subset_Icc_self hv))).scomp v ((hasDerivAt_id' v).const_add s)
    rw [one_smul] at hd
    exact hd.hasDerivWithinAt
  obtain ⟨hd,ha⟩ := he.unique_on (by fun_prop) ht
  exact ⟨hd,(ha (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)).symm.trans
    (h.eq_sol hb ⟨add_nonneg hs ht,le_rfl⟩).symm⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Onto.lean
/-! # Solving backwards from any target in the upper half-plane -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Angle Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {b : ℝ → ℝ} {T : ℝ} {z : ℂ}

/-- Along a truncated trajectory the imaginary part solves a real linear equation. -/
theorem height_formula (n : ℕ) (hb : Continuous b) (z : ℂ) :
    ∃ f : ℝ → ℝ, Antitone f ∧ f 0 = 0 ∧ ∀ t, (sol n b z t).im = z.im * exp (f t) := by
  let d := fun t => floorRad n (sol n b z t - b t)
  let a := fun t => -2 / d t / d t
  let f := fun t => ∫ s in (0:ℝ)..t, a s
  have hd (t) : 0 < d t := floor_pos n _
  have hc : Continuous d := continuous_const.max ((sol_cont n hb z).sub hb.ofReal).norm
  have ha : Continuous a := (continuous_const.div hc (fun t => (hd t).ne')).div hc
    (fun t => (hd t).ne')
  have hf (t) : HasDerivAt f (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have h0 : f 0 = 0 := by simp [f]
  have hy (t) : HasDerivAt (fun s => (sol n b z s).im) ((sol n b z t).im * a t) t := by
    convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (sol_deriv n hb z t) using 1
    simp [a,d,field,kernel,ballDiv,Complex.div_ofReal_im]
    ring
  let q := fun t => (sol n b z t).im / exp (f t)
  have hq (t) : HasDerivAt q 0 t := by
    convert! (hy t).div (hf t).exp (exp_pos _).ne' using 1
    ring
  refine ⟨f,antitone_of_hasDerivAt_nonpos hf (fun t =>
    div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (hd t).le) (hd t).le),h0,?_⟩
  intro t
  have he := is_const_of_deriv_eq_zero (fun s => (hq s).differentiableAt)
    (fun s => (hq s).deriv) t 0
  exact (div_eq_iff (exp_pos _).ne').mp (he.trans (by simp [q,h0,sol_zero]))

def surviving (b : ℝ → ℝ) (T : ℝ) := upper ∩ Domain b T

theorem surviving_open (hb : Continuous b) (T : ℝ) : IsOpen (surviving b T) :=
  upper_open.inter (open_domain hb T)

theorem forward_upper (hb : Continuous b) (ht : 0 ≤ T) :
    MapsTo (G b T) (surviving b T) upper := by
  rintro z ⟨hz,n,hn⟩
  obtain ⟨f,-,-,he⟩ := height_formula n hb z
  change 0 < (G b T z).im
  rw [hn.eq_sol hb ⟨ht,le_rfl⟩,he]
  exact mul_pos hz (exp_pos _)

theorem onto_upper (hb : Continuous b) (ht : 0 ≤ T) :
    SurjOn (G b T) (surviving b T) upper := by
  intro y hy
  let c := fun s => b (s+T)
  have hc : Continuous c := hb.comp (continuous_id.add continuous_const)
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (show 0 < y.im from hy))).exists
  let u := fun s => sol n c y (s-T)
  obtain ⟨f,hf,h0,he⟩ := height_formula n hc y
  have hh (s) (hs : s ≤ T) : layer n < (u s).im := by
    unfold u
    rw [he]
    apply lt_of_lt_of_le hn
    exact le_mul_of_one_le_right (le_of_lt hy)
      (one_le_exp_iff.mpr (h0 ▸ hf (sub_nonpos.mpr hs)))
  have hg (s) (hs : s ≤ T) : layer n < ‖u s - b s‖ :=
    (hh s hs).trans_le (gap (b s) _)
  have hu : Solution b (u 0) T u := by
    refine ⟨rfl,((sol_cont n hc y).comp (continuous_id.sub continuous_const)).continuousOn,
      fun s hs => norm_pos_iff.mp ((layer_pos n).trans (hg s hs.2)),?_⟩
    intro s hs
    have hd := (sol_deriv n hc y (s-T)).scomp s ((hasDerivAt_id' s).sub_const T)
    rw [one_smul,show field n c (s-T) (sol n c y (s-T)) = field n b s (u s) by
      simp [field,c,u],field_eq (hg s hs.2.le).le] at hd
    exact hd.hasDerivWithinAt
  obtain ⟨hd,ha⟩ := hu.unique_on hb ht
  exact ⟨u 0,⟨(layer_pos n).trans (hh 0 ht),hd⟩,
    (ha (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)).symm.trans (by simp [u,sol_zero])⟩

theorem bijective (hb : Continuous b) (ht : 0 ≤ T) :
    BijOn (G b T) (surviving b T) upper :=
  ⟨forward_upper hb ht,(injective hb ht).mono inter_subset_right,onto_upper hb ht⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Inverse.lean
/-! # Holomorphic inverses and the disk and half-plane charts -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

open Thesis.Geometry

variable {b : ℝ → ℝ} {t : ℝ} {f g : ℂ → ℂ} {U V W : Set ℂ}

structure Bihol (f g : ℂ → ℂ) (U V : Set ℂ) : Prop where
  hol : DifferentiableOn ℂ f U
  inv : DifferentiableOn ℂ g V
  into : MapsTo f U V
  back : MapsTo g V U
  left : LeftInvOn g f U
  right : LeftInvOn f g V

theorem Bihol.comp {u v : ℂ → ℂ} (h : Bihol u v V W) (k : Bihol f g U V) :
    Bihol (u ∘ f) (g ∘ v) U W := by
  refine ⟨h.hol.comp k.hol k.into,k.inv.comp h.inv h.back,h.into.comp k.into,
    k.back.comp h.back,fun x hx => ?_,fun y hy => ?_⟩
  · simp only [Function.comp_apply,h.left (k.into hx),k.left hx]
  · simp only [Function.comp_apply,k.right (h.back hy),h.right hy]

theorem Bihol.restrict (h : Bihol f g U V) (hs : W ⊆ V) :
    Bihol f g (U ∩ f ⁻¹' W) W := by
  refine ⟨h.hol.mono inter_subset_left,h.inv.mono hs,fun x hx => hx.2,?_,
    fun x hx => h.left hx.1,fun y hy => h.right (hs hy)⟩
  intro y hy
  exact ⟨h.back (hs hy),show f (g y) ∈ W by rwa [h.right (hs hy)]⟩

theorem Bihol.symm (h : Bihol f g U V) : Bihol g f V U :=
  ⟨h.inv,h.hol,h.back,h.into,h.right,h.left⟩

def inverse (b : ℝ → ℝ) (t : ℝ) := Function.invFunOn (G b t) (surviving b t)

theorem conformal (hb : Continuous b) (ht : 0 ≤ t) :
    Bihol (G b t) (inverse b t) (surviving b t) Geometry.upper := by
  have h := bijective hb ht
  have hl : LeftInvOn (inverse b t) (G b t) (surviving b t) := h.invOn_invFunOn.1
  have hd := (holomorphic hb ht).mono (show surviving b t ⊆ Domain b t from inter_subset_right)
  refine ⟨hd,?_,h.mapsTo,h.surjOn.mapsTo_invFunOn,hl,h.invOn_invFunOn.2⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.surjOn hy
  have hu := (surviving_open hb t).mem_nhds hx
  have hs := (hd.analyticAt hu).hasStrictDerivAt
  exact (hs.to_local_left_inverse (regular hb ht hx.2) (g := inverse b t)
    (Eventually.mono hu fun z hz => hl hz)).hasDerivAt.differentiableAt.differentiableWithinAt

def fromDisk (p z : ℂ) := (p.re : ℂ) + (p.im : ℂ) * original z

theorem disk_chart {p : ℂ} (hp : 0 < p.im) :
    Bihol (fromDisk p) (cayley p) disk Geometry.upper := by
  have hm : MapsTo (fromDisk p) disk Geometry.upper := by
    intro z hz
    change 0 < (fromDisk p z).im
    simpa [fromDisk] using mul_pos hp (original_pos hz)
  have he : LeftInvOn (cayley p) (fromDisk p) disk := by
    intro z hz
    have hn : 1-z ≠ 0 := by
      apply sub_ne_zero.mpr
      rintro rfl
      simpa using mem_ball_zero_iff.mp hz
    have h₁ : (p.re:ℂ) + p.im * Complex.I = p := Complex.re_add_im p
    have h₂ : (p.re:ℂ) - p.im * Complex.I = conj p := by apply Complex.ext <;> simp
    rw [cayley,div_eq_iff (lower_ne hp (hm hz)),fromDisk,original]
    field_simp
    linear_combination (1-z)*h₁ - z*(1-z)*h₂
  refine ⟨(differentiableOn_const _).add ((differentiableOn_const _).mul original_hol),
    (differentiableOn_id.sub (differentiableOn_const _)).div
      (differentiableOn_id.sub (differentiableOn_const _)) (fun _ hz => lower_ne hp hz),
    hm,fun _ hz => cayley_into hp hz,he,?_⟩
  intro y hy
  have hz := cayley_into hp hy
  have ha := (div_eq_div_iff (lower_ne hp (hm hz)) (lower_ne hp hy)).mp (he hz)
  apply mul_right_cancel₀ (lower_ne hp hp)
  linear_combination ha

theorem translate (a : ℝ) :
    Bihol (fun z : ℂ => z - a) (fun z : ℂ => z + a) Geometry.upper Geometry.upper := by
  refine ⟨by fun_prop,by fun_prop,?_,?_,fun z _ => sub_add_cancel _ _,fun z _ => add_sub_cancel_right _ _⟩
  · intro z hz
    simpa [Geometry.upper] using hz
  · intro z hz
    simpa [Geometry.upper] using hz

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Uniformization.lean
/-! # Uniformization from the identity of the surviving component -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

open Thesis.Geometry

variable {b : ℝ → ℝ} {r t : ℝ} {A : Trace} {f g : ℂ → ℂ}

def slitComponent (A : Trace) := connectedComponentIn (disk \ hull A) (0:ℂ)

theorem center_in (A : Trace) : (0:ℂ) ∈ slitComponent A :=
  mem_connectedComponentIn (show (0:ℂ) ∈ disk \ hull A from ⟨center_mem,A.2.1⟩)

theorem slit_open (A : Trace) : IsOpen (slitComponent A) :=
  (isOpen_ball.sdiff (show IsClosed (hull A) from A.1.isCompact.isClosed)).connectedComponentIn

theorem disk_image (h : Admissible A f) : MapsTo f disk (slitComponent A) := by
  have hc := (convex_ball (0:ℂ) 1).isPreconnected.image f h.hol.continuousOn
  have hm : MapsTo f disk (disk \ hull A) := fun z hz => ⟨h.into hz,h.avoid z hz⟩
  exact fun z hz => hc.subset_connectedComponentIn ⟨0,center_mem,h.center⟩
    hm.image_subset ⟨z,hz,rfl⟩

theorem Bihol.uniformizes (h : Bihol f g (slitComponent A) Geometry.upper) :
    Uniformizes A f := by
  have hp : 0 < (f 0).im := h.into (center_in A)
  refine ⟨hp,h.hol.differentiableAt ((slit_open A).mem_nhds (center_in A)),
    fun u hu => ⟨h.hol.comp hu.hol (disk_image hu),fun z hz => h.into (disk_image hu hz)⟩,?_⟩
  have he := h.symm.comp (disk_chart hp)
  have hm : MapsTo (g ∘ fromDisk (f 0)) disk (disk \ hull A) :=
    he.into.mono_right (connectedComponentIn_subset _ _)
  have h0 : fromDisk (f 0) 0 = f 0 := by
    simp [fromDisk,at_zero]
  refine ⟨_,⟨he.hol,by rw [Function.comp_apply,h0,h.left (center_in A)],
    fun _ hz => (hm hz).1,fun _ hz => (hm hz).2⟩,fun z hz => ?_⟩
  exact he.left hz

def unmove (r : ℝ) (z : ℂ) := -cayley (mark r) z

theorem movement (hr : 0 < r) : Bihol (move r) (unmove r) disk Geometry.upper := by
  have hn : MapsTo Neg.neg disk disk := fun z hz => by
    simpa [disk,mem_ball_zero_iff] using hz
  have hneg : Bihol Neg.neg Neg.neg disk disk :=
    ⟨by fun_prop,by fun_prop,hn,hn,fun z _ => neg_neg z,fun z _ => neg_neg z⟩
  have hm : 0 < (mark r).im := by simpa [mark] using hr
  have he : move r = fromDisk (mark r) ∘ Neg.neg := by
    funext z
    simp [move,mark,fromDisk,original,sub_eq_add_neg]
    ring
  rw [he]
  exact (disk_chart hm).comp hneg

def pinnedMap (b : ℝ → ℝ) (r t : ℝ) (z : ℂ) := G b t (move r z) - b t

/-- The geometric identification of a cut is solely an equality of open sets. -/
def Matches (b : ℝ → ℝ) (r t : ℝ) (A : Trace) :=
  slitComponent A = disk ∩ move r ⁻¹' surviving b t

theorem Matches.uniformizes (h : Matches b r t A) (hb : Continuous b) (hr : 0 < r)
    (ht : 0 ≤ t) : Uniformizes A (pinnedMap b r t) := by
  have hm := (movement hr).restrict
    (show surviving b t ⊆ Geometry.upper from inter_subset_left)
  rw [← h] at hm
  exact ((translate (b t)).comp ((conformal hb ht).comp hm)).uniformizes

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Reflection.lean
/-! # Boundary signs from survival on neighborhoods of the boundary arcs -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

open Thesis.Geometry

variable {b : ℝ → ℝ} {z : ℂ} {t r x σ : ℝ}

theorem stays_real (hb : Continuous b) (ht : 0 ≤ t) (hz : z ∈ Domain b t) :
    (G b t z - b t).im = 0 ↔ z.im = 0 := by
  obtain ⟨n,hn⟩ := hz
  obtain ⟨f,-,-,he⟩ := height_formula n hb z
  simp [hn.eq_sol hb ⟨ht,le_rfl⟩,he,(exp_pos (f t)).ne']

theorem side_sign (hb : Continuous b) (h0 : b 0 = 0) (ht : 0 ≤ t) (hz : z ∈ Domain b t)
    (hs : 0 < σ * z.re) : (σ:ℂ) * (G b t z - b t) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Complex.im_ofReal_mul,Complex.re_ofReal_mul]
  have hn : σ ≠ 0 := left_ne_zero_of_mul hs.ne'
  by_cases him : z.im = 0
  · left
    let u := fun s => G b s z - b s
    let d := fun s => σ * (u s).re
    have hu := solved hz hb
    have hc : ContinuousOn d (Icc 0 t) :=
      continuousOn_const.mul (hu.cont.sub hb.ofReal.continuousOn).re
    have h₀ : 0 < d 0 := by simpa [d,u,G_zero,h0] using hs
    by_contra! h
    obtain ⟨s,hst,he⟩ := intermediate_value_Icc' ht hc
      (show (0:ℝ) ∈ Icc (d t) (d 0) from ⟨h,h₀.le⟩)
    obtain ⟨n,hsafe⟩ := hz
    have hd : z ∈ Domain b s := ⟨n,fun v hv => hsafe v (Icc_subset_Icc_right hst.2 hv)⟩
    exact hu.avoids _ hst (Complex.ext ((mul_eq_zero.mp he).resolve_left hn)
      ((stays_real hb hst.1 hd).mpr him))
  · exact Or.inr (mul_ne_zero hn (mt (stays_real hb ht hz).mp him))

theorem boundary_den (hx : x ≠ 0) : 1 + boundary x ≠ 0 := by
  have hn : (x:ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  rw [boundary,cayley,Complex.conj_I,sub_neg_eq_add]
  field_simp
  simp [hx,hn]

theorem move_boundary (r : ℝ) (hx : x ≠ 0) :
    move r (boundary x) = (((x-r)/x : ℝ):ℂ) := by
  have hn : (x:ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hd := boundary_den hx
  rw [move,Complex.ofReal_div,Complex.ofReal_sub]
  field_simp
  rw [boundary,cayley,Complex.conj_I,sub_neg_eq_add]
  field_simp
  ring_nf
  simp [Complex.I_sq]

/-- Each boundary point has a neighborhood on which no finite cut hits the pole. -/
def Collar (b : ℝ → ℝ) (r x : ℝ) :=
  ∀ᶠ z in 𝓝 (boundary x), ∀ n : ℕ, move r z ∈ Domain b n

theorem Collar.across (h : Collar b r x) (hb : Continuous b) (h0 : b 0 = 0)
    (hx : x ≠ 0) (hs : 0 < σ * ((x-r)/x)) :
    ∃ R > 0, ∀ n : ℕ, Across (fun z => (σ:ℂ) * pinnedMap b r n z) (boundary x) R := by
  have hd (z : ℂ) (hz : 1 + z ≠ 0) : DifferentiableAt ℂ (move r) z := by
    unfold move
    exact (differentiableAt_const _).add ((by fun_prop : DifferentiableAt ℂ
      (fun z : ℂ => (r:ℂ) * Complex.I * (1-z)) z).div (by fun_prop) hz)
  have hc : ContinuousAt (fun z => σ * (move r z).re) (boundary x) :=
    continuousAt_const.mul (hd _ (boundary_den hx)).continuousAt.re
  have hp : 0 < σ * (move r (boundary x)).re := by rwa [move_boundary r hx,Complex.ofReal_re]
  have hm : ∀ᶠ z in 𝓝 (boundary x), 1 + z ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne (boundary_den hx)
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp (h.and (hm.and (hc.eventually (lt_mem_nhds hp))))
  refine ⟨R,hR,fun n => ?_⟩
  have ht := Nat.cast_nonneg (α := ℝ) n
  have hslit : MapsTo (fun z => (σ:ℂ) * pinnedMap b r n z) (ball (boundary x) R)
      Complex.slitPlane :=
    fun z hz => side_sign hb h0 ht ((hr hz).1 n) (hr hz).2.2
  refine ⟨?_,?_,hslit⟩
  · intro z hz
    have hu := (holomorphic hb ht).differentiableAt ((open_domain hb n).mem_nhds ((hr hz).1 n))
    exact ((differentiableAt_const _).mul
      ((hu.comp z (hd _ (hr hz).2.1)).sub (differentiableAt_const _))).differentiableWithinAt
  · have hm : ((σ:ℂ) * pinnedMap b r n (boundary x)).im = 0 := by
      rw [Complex.im_ofReal_mul,pinnedMap,(stays_real hb ht (h.self_of_nhds n)).mpr
        (by rw [move_boundary r hx,Complex.ofReal_im]),mul_zero]
    have hp := (Complex.mem_slitPlane_iff.mp (hslit (mem_ball_self hR))).resolve_right
      (not_not.mpr hm)
    exact ⟨_,hp,Complex.ext rfl hm⟩

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Brownian.lean
/-! # Well-posed Brownian Loewner evolution at each fixed interior point -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle ProbabilityTheory Thesis.Geometry
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {g κ r : ℝ} {z : ℂ} {b : ℝ → ℝ}

theorem Survives.mem (hs : Survives b z) (t : ℝ) : z ∈ Domain b t := by
  obtain ⟨T,n,-,ht,h,-⟩ := hs.represent t
  exact ⟨n,fun s hh => h s (Icc_subset_Icc_right ht.le hh)⟩

/-- The sample event may depend on z. It works simultaneously for every time. -/
theorem brownian_flow (hB : IsBrownianReal B P) (hk : 0 < κ) (hk' : κ < 4)
    (hz : 0 < z.im) :
    ∀ᵐ w ∂P, let u := drive B (√κ) w
      Continuous u ∧ G u 0 = id ∧
      Continuous (fun t => G u t z) ∧ Continuous (fun t => deriv (G u t) z) ∧
      (∀ t ≥ 0, z ∈ surviving u t ∧ 0 < (G u t z).im ∧ deriv (G u t) z ≠ 0 ∧
        Bihol (G u t) (inverse u t) (surviving u t) Geometry.upper) ∧
      ∀ t > 0, HasDerivAt (fun s => G u s z) (2 / (G u t z - u t)) t := by
  have hg := Real.sqrt_pos_of_pos hk
  have hl : √κ < 2 := by nlinarith [Real.sq_sqrt hk.le]
  filter_upwards [hB.cont,non_swallowing hB hg hl hz] with w hw hs
  have hc : Continuous (drive B (√κ) w) :=
    continuous_const.mul (hw.comp continuous_real_toNNReal)
  obtain ⟨hu,hd⟩ := hs.time_cont hc
  refine ⟨hc,G_zero _,hu,hd,fun t ht => ⟨⟨hz,hs.mem t⟩,hs.height hc ht,
    regular hc ht (hs.mem t),conformal hc ht⟩,?_⟩
  intro t ht
  obtain ⟨T,n,-,hT,h,-⟩ := hs.represent t
  exact h.time hc ⟨ht,hT⟩

theorem brownian_evolution (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hr : 0 < r) :
    ∀ᵐ w ∂P, Evolution g r (fun t => raw B t w) (G (drive B g w)) := by
  have ht : 0 < (mark r).im := by simpa [mark] using hr
  filter_upwards [hB.cont,non_swallowing hB hg hg' ht] with w hw hs
  exact Survives.evolution (hw.comp continuous_real_toNNReal) hs

theorem countable_survival {S : Set ℂ} (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (hS : S.Countable) (hu : S ⊆ Geometry.upper) :
    ∀ᵐ w ∂P, ∀ z ∈ S, Survives (drive B g w) z := by
  exact (ae_ball_iff hS).mpr fun z hz => non_swallowing hB hg hg' (hu hz)

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Proposition.lean
/-! # Revised Proposition 1.1.5 with dynamics constructed from the Brownian driver -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle ProbabilityTheory Thesis.Geometry Thesis.Radius
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {ν : Measure Ξ} {B C : ℝ≥0 → Ω → ℝ}
  {g r κ : ℝ} {l : Ω → Loop} {c : ℝ → Ω → Loop} {b : Ξ → Loop}

/-- Geometric data only. The maps, derivatives, boundary signs and inverse
charts are all obtained from the driver. -/
structure Slits (u : ℝ → ℝ) (r : ℝ) (A : Trace) (Aₙ : ℕ → Trace) : Prop where
  domains : ∀ n : ℕ, Matches u r n (Aₙ n)
  included : ∀ n, hull (Aₙ n) ⊆ hull A
  complete : Tendsto Aₙ atTop (𝓝 A)
  sides : Encloses r A ∨ Exterior r A
  neighborhoods : ∀ x, x ≠ 0 → x ≠ r → Collar u r x

structure TraceData (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (g r : ℝ) (l : Ω → Loop) : Prop where
  random : RandomLoop l
  closing : ∀ᵐ w ∂P, ClosingArc r (l w)
  slits : ∀ᵐ w ∂P, ∃ Aₙ, Slits (drive B g w) r (l w).trace Aₙ

theorem Version.cut (h : Version P B g r C) (hr : 0 < r) {w : Ω} {A : Trace} {Aₙ : ℕ → Trace}
    (hs : Slits (drive C g w) r A Aₙ) : Cut (flow C g) g r w A Aₙ := by
  have hc := h.driver.scaled g w
  have h0 : drive C g w 0 = 0 := by simp [drive,raw,h.driver.starts]
  have hz (n : ℕ) : (flow C g).normalized g r w n = pinnedMap (drive C g w) r n := rfl
  refine ⟨Survives.evolution (h.driver.cont w) (h.good w),
    fun n => (hs.domains n).uniformizes hc hr (Nat.cast_nonneg _),
    hs.included,hs.complete,hs.sides,?_,?_⟩
  · intro x hx
    have he := hs.neighborhoods x hx.1.ne' hx.2.ne
    have hp : 0 < (-1:ℝ) * ((x-r)/x) := by
      rw [neg_one_mul]
      exact neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hx.2) hx.1)
    simpa only [hz,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      he.across hc h0 hx.1.ne' hp
  · intro x hx
    have hh : x ≠ 0 ∧ x ≠ r ∧ 0 < (1:ℝ) * ((x-r)/x) := by
      rw [one_mul]
      rcases hx with hx|hx
      · exact ⟨hx.ne,(hx.trans hr).ne,div_pos_of_neg_of_neg (sub_neg.mpr (hx.trans hr)) hx⟩
      · exact ⟨(hr.trans hx).ne',hx.ne',div_pos (sub_pos.mpr hx) (hr.trans hx)⟩
    simpa only [hz,Complex.ofReal_one,one_mul] using
      (hs.neighborhoods x hh.1 hh.2.1).across hc h0 hh.1 hh.2.2

theorem TraceData.chordal (d : TraceData P B g r l) (h : Version P B g r C) (hr : 0 < r) :
    ChordalLoop P g r (flow C g) l := by
  refine ⟨⟨h.driver.meas,h.driver.law,h.system.cont,h.system.adapted,d.random.trace,?_⟩,
    d.random,d.closing⟩
  filter_upwards [h.same,d.slits] with w hw hs
  obtain ⟨Aₙ,ha⟩ := hs
  rw [same_driver hw g] at ha
  exact ⟨Aₙ,h.cut hr ha⟩

theorem chordal_loops (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), TraceData P B g r (c r)) :
    ∃ D : ℝ → Flow Ω, ∀ᶠ r in 𝓝[>] (0:ℝ), ChordalLoop P g r (D r) (c r) := by
  obtain ⟨C,hc⟩ := versions hB hg hg'
  refine ⟨fun r => flow (C r) g,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with r hd hr
  exact hd.chordal (hc r hr) hr

theorem winding_mass (hB : IsBrownianReal B P) (hg : 0 < g) (hg' : g < 2)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), TraceData P B g r (c r))
    (hb : RandomLoop b) (hl : Coalesces g P c ν b) :
    (ν (winds b)).toReal = massConstant (shape g) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨D,hd⟩ := chordal_loops hB hg hg' h
  exact bubble_mass hg hg' hd hb hl

/-- The radius formula still needs a geometric realization and the curve limit. -/
theorem proposition_1_1_5 [IsFiniteMeasure ν] (hB : IsBrownianReal B P)
    (hk : 0 < κ) (hk' : κ < 4)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), TraceData P B (√κ) r (c r))
    (hb : RandomLoop b) (hl : Coalesces (√κ) P c ν b) (α : ℝ) :
    (∫⁻ w, ENNReal.ofReal ((Rad (b w).trace / 2) ^ (2 * delta (√κ) α - 2))
        ∂(ProbabilityTheory.cond ν (winds b))) =
      if √κ / 2 < α ∧ α < Q (√κ) + 2/√κ then
        ENNReal.ofReal (Real.Gamma (2*α/√κ - 1) * Real.Gamma (8/κ+1-2*α/√κ) /
          Real.Gamma (8/κ-1))
      else ∞ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨D,hd⟩ := chordal_loops hB (Real.sqrt_pos_of_pos hk)
    (by nlinarith [Real.sq_sqrt hk.le]) h
  exact ordinary_sle_radius hk hk' hd hb hl α

end Thesis.LoewnerFlow

end
end

-- Source: Stage5/Vertical.lean
/-! # The vertical slit as an exact check of the maximal domain -/
@[expose] public section
noncomputable section
open Set Real Filter Topology Metric MeasureTheory Thesis.Chordal Thesis.Sampling Thesis.Angle
open scoped NNReal ENNReal ComplexConjugate
namespace Thesis.LoewnerFlow

def vertical (t : ℝ) : ℂ := 2 * (√(1-t) : ℂ) * Complex.I

theorem vertical_before {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    2 * Complex.I ∈ Domain (fun _ => 0) t ∧ G (fun _ => 0) t (2 * Complex.I) = vertical t := by
  have hn (s) (hs : s ≤ t) : (√(1-s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (sub_pos.mpr (hs.trans_lt ht'))).ne'
  have hv : Solution (fun _ => 0) (2 * Complex.I) t vertical := by
    refine ⟨by simp [vertical],by unfold vertical; fun_prop,?_,?_⟩
    · intro s hs
      simp [vertical,hn s hs.2,Complex.I_ne_zero]
    · intro s hs
      have hd := ((hasDerivAt_id' s).const_sub 1).sqrt (sub_pos.mpr (hs.2.trans ht')).ne'
      apply HasDerivAt.hasDerivWithinAt
      convert! (hd.ofReal_comp.const_mul 2).mul_const Complex.I using 1
      have hu := hn s hs.2.le
      simp [vertical]
      field_simp
      ring_nf
      simp [Complex.I_sq]
  obtain ⟨hd,he⟩ := hv.unique_on continuous_const ht
  exact ⟨hd,(he (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)).symm⟩

theorem vertical_collision : 2 * Complex.I ∉ Domain (fun _ => 0) 1 := by
  intro h
  have hs := solved h continuous_const
  have he : EqOn vertical (fun t => G (fun _ => 0) t (2 * Complex.I)) (Icc 0 1) := by
    have he' : EqOn vertical (fun t => G (fun _ => 0) t (2 * Complex.I)) (Ico 0 1) :=
      fun _ ht => (vertical_before ht.1 ht.2).2.symm
    have hc : Continuous vertical := by unfold vertical; fun_prop
    have hcl : closure (Ico (0:ℝ) 1) = Icc 0 1 := closure_Ico zero_ne_one
    exact he'.of_subset_closure hc.continuousOn hs.cont Ico_subset_Icc_self hcl.ge
  apply hs.avoids 1 ⟨zero_le_one,le_rfl⟩
  have hh := he (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  change vertical 1 = G _ 1 _ at hh
  rw [← hh]
  simp [vertical]

end Thesis.LoewnerFlow

end
end
