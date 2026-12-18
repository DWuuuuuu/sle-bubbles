module
public import SLE.Pause

/-!
# Recovering an actual clock from zero Fréchet distance
Use a common ultrafilter to take pointwise limits of approximate
alignments and their inverses. Two strict order limits cannot have jumps.
The result includes simple closed curves with coincident endpoints.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace SLE

/-- The path is nonconstant on every nonempty open subinterval. -/
def NoPause (p : Plane) : Prop :=
  ∀ a b : Time, a < b → ∃ u ∈ Ioo a b, ∃ v ∈ Ioo a b, p u ≠ p v

theorem noPause_of_simple {p : Plane} (hp : InjOn p (Iio 1)) : NoPause p := by
  intro a b hab
  obtain ⟨u,hu,hu'⟩ := exists_between hab
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  exact ⟨u,⟨hu,hu'⟩,v,⟨hu.trans hv,hv'⟩,fun e =>
    hv.ne (hp (hu'.trans_le b.property.2) (hv'.trans_le b.property.2) e)⟩

private theorem strict_factor {p q : Plane} {f : Time → Time} (hp : NoPause p)
    (hm : Monotone f) (he : ∀ t, p t = q (f t)) : StrictMono f := by
  intro a b hab
  obtain ⟨u,hu,v,hv,hne⟩ := hp a b hab
  by_contra! h
  have eq {t} (ht : t ∈ Ioo a b) : f t = f a :=
    le_antisymm ((hm ht.2.le).trans h) (hm ht.1.le)
  exact hne (by rw [he u,he v,eq hu,eq hv])

private theorem order_surjective {f g : Time → Time} (hg : StrictMono g)
    (lo : ∀ s t, f s < t → s ≤ g t) (hi : ∀ s t, t < f s → g t ≤ s) :
    Function.Surjective f := by
  intro t
  refine ⟨g t,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨u,hu,hu'⟩ := exists_between h
    exact (hg hu).not_ge (hi _ _ hu')
  by_contra! h
  obtain ⟨u,hu,hu'⟩ := exists_between h
  exact (hg hu').not_ge (lo _ _ hu)

/-- On paths without pauses the infimum at distance zero is attained.
Both no-pause hypotheses allow the endpoints of a loop to coincide. -/
theorem same_curve_iff_clock {p q : Plane} (hp : NoPause p) (hq : NoPause q) :
    quotientPath p = quotientPath q ↔ ∃ σ : Clock, p = q.comp σ.val.toContinuousMap := by
  constructor
  · intro he
    have hd : dist (quotientPath p) (quotientPath q) = 0 := dist_eq_zero.mpr he
    rw [curve_distance] at hd
    have hal (n : ℕ) : ∃ σ : Clock,
        dist p (q.comp σ.val.toContinuousMap) < 1/((n:ℝ)+1) :=
      exists_lt_of_ciInf_lt (hd.trans_lt (by positivity))
    choose σ hσ using hal
    let U := Ultrafilter.of (atTop : Filter ℕ)
    let L : Filter ℕ := U
    have hL : L ≤ atTop := Ultrafilter.of_le _
    have hl (a : ℕ → Time) : Tendsto a L (𝓝 (U.map a).lim) :=
      (U.map a).le_nhds_lim
    let f (t : Time) := (U.map fun n => (σ n).val t).lim
    let g (t : Time) := (U.map fun n => (σ n).val.symm t).lim
    have hf (t : Time) : Tendsto (fun n => (σ n).val t) L (𝓝 (f t)) := hl _
    have hg (t : Time) : Tendsto (fun n => (σ n).val.symm t) L (𝓝 (g t)) := hl _
    have hm (n) := (clock_order (σ n).val).mp (σ n).property
    have hf' : Monotone f := fun s t hst =>
      le_of_tendsto_of_tendsto (hf s) (hf t) (Eventually.of_forall fun n => (hm n).monotone hst)
    have hg' : Monotone g := by
      intro s t hst
      apply le_of_tendsto_of_tendsto (hg s) (hg t)
      exact Eventually.of_forall fun n => (hm n).le_iff_le.mp (by simpa using hst)
    have bound {a b : ℕ → ℂ} {x y : ℂ} (ha : Tendsto a L (𝓝 x)) (hb : Tendsto b L (𝓝 y))
        (h : ∀ n, dist (a n) (b n) ≤ dist p (q.comp (σ n).val.toContinuousMap)) : x = y := by
      apply dist_le_zero.mp
      exact le_of_tendsto_of_tendsto (ha.dist hb)
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hL)
        (Eventually.of_forall fun n => (h n).trans (hσ n).le)
    have hfg (t : Time) : p t = q (f t) := by
      apply bound tendsto_const_nhds ((q.continuous.tendsto _).comp (hf t))
      exact fun n => ContinuousMap.dist_apply_le_dist (f := p)
        (g := q.comp (σ n).val.toContinuousMap) t
    have hgf (t : Time) : q t = p (g t) := by
      symm
      apply bound ((p.continuous.tendsto _).comp (hg t)) tendsto_const_nhds
      intro n
      simpa using (ContinuousMap.dist_apply_le_dist (f := p)
        (g := q.comp (σ n).val.toContinuousMap) ((σ n).val.symm t))
    have sf := strict_factor hp hf' hfg
    have sg := strict_factor hq hg' hgf
    have onto : Function.Surjective f := by
      apply order_surjective sg
      · intro s t h
        apply ge_of_tendsto (hg t)
        filter_upwards [(hf s).eventually (gt_mem_nhds h)] with n hn
        exact (hm n).le_iff_le.mp (by rw [Homeomorph.apply_symm_apply]; exact le_of_lt hn)
      intro s t h
      apply le_of_tendsto (hg t)
      filter_upwards [(hf s).eventually (lt_mem_nhds h)] with n hn
      exact (hm n).le_iff_le.mp (by rw [Homeomorph.apply_symm_apply]; exact le_of_lt hn)
    let e := (sf.orderIsoOfSurjective f onto).toHomeomorph
    exact ⟨⟨e,(clock_order e).mpr sf⟩,ContinuousMap.ext hfg⟩
  rintro ⟨σ,rfl⟩
  exact reparametrize q σ

end SLE
