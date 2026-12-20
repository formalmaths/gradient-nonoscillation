module

public import DefinableGradient.CapSignRows

/-! # A local implicit label on an open interval of times -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Downward
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "∂s" => deriv (fun r ↦ D.F (y,r)) s
local notation "Jσ" => jacobian (fun x ↦ D.σ (x,s)) y

/-- Lemma 5.13 (nri:cap:sign, it:cap-trajectory-label).
Take a local implicit branch of F(Q(r),θ)−energy(r) through (c,s).
Restrict all the neighborhood conclusions to one open interval. -/
theorem implicit_label (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    {c : ℝ} (hc : c ∈ times D.C {y}) (he : D.C.energy c = D.F (y, s)) :
    ∃ J ⊆ times D.C D.O, IsOpen J ∧ J.OrdConnected ∧ c ∈ J ∧
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ J ∧ MapsTo θ J (Ioo 0 D.radius) ∧ θ c = s ∧
      (∀ r ∈ J, D.C.energy r = D.F (D.C.Q r, θ r)) := by
  have ho := (Square.domain D hy).1
  have hq : D.C.Q c = y := hc.2
  obtain ⟨hp,_,hpath⟩ := Comparison.path_smooth D.C
  have hQ : ContDiffOn ℝ 1 D.C.Q D.C.positiveTimes := hpath.fst
  have hO : IsOpen (times D.C D.O) :=
    hQ.continuousOn.isOpen_inter_preimage hp D.base.2.1
  have hc' : c ∈ times D.C D.O := ⟨hc.1,show D.C.Q c ∈ D.O by rwa [hq]⟩
  have hE : ContDiffOn ℝ 1 D.C.energy D.C.J :=
    D.C.flow.regular.comp D.C.flow.path D.C.flow.range
  have hE' : ContDiffAt ℝ 1 D.C.energy c :=
    (hE.mono (show D.C.positiveTimes ⊆ D.C.J from
      fun _ h ↦ D.C.time.domain D.C.visits.1 h.1)).contDiffAt (hp.mem_nhds hc.1)
  let G := fun p : ℝ × ℝ ↦ D.F (D.C.Q p.1,p.2) - D.C.energy p.1
  have hg : ContDiffAt ℝ 1 G (c,s) := by
    have hF : ContDiffAt ℝ 1 D.F (D.C.Q c,s) := by
      rw [hq]
      exact (D.regular.1.of_le (by norm_num)).contDiffAt
        ((D.base.2.1.prod isOpen_Ioo).mem_nhds ⟨ho,hs⟩)
    exact (hF.comp (c,s) (((hQ.contDiffAt (hp.mem_nhds hc.1)).comp (c,s)
      contDiffAt_fst).prodMk contDiffAt_snd)).sub (hE'.comp (c,s) contDiffAt_fst)
  have h₀ : G (c,s) = 0 := by simp [G,hq,he]
  have hj : HasFDerivAt (fun t ↦ (c,t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) s :=
    (hasFDerivAt_const c s).prodMk (hasFDerivAt_id s)
  have hv : ((fderiv ℝ G (c,s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    rw [← ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp s hj).fderiv]
    apply Levels.EnergyBands.invertible_real
    change 0 < deriv (fun t ↦ D.F (D.C.Q c,t) - D.C.energy c) s
    rw [hq,deriv_sub_const]
    exact (slope D hy hs).1
  let θ := hg.implicitFunction one_ne_zero hv
  have hθ : ContDiffAt ℝ 1 θ c := hg.contDiffAt_implicitFunction one_ne_zero hv
  have hcθ : θ c = s := hg.implicitFunction_apply_self one_ne_zero hv
  have hh : ∀ᶠ r in 𝓝 c, G (r,θ r) = G (c,s) :=
    hg.eventually_apply_implicitFunction one_ne_zero hv
  have ha : {r | r ∈ times D.C D.O ∧ ContDiffAt ℝ 1 θ r ∧
      θ r ∈ Ioo 0 D.radius ∧ G (r,θ r) = 0} ∈ 𝓝 c := by
    filter_upwards [hO.mem_nhds hc',hθ.eventually (by simp),
      hθ.continuousAt (isOpen_Ioo.mem_nhds (hcθ.symm ▸ hs : θ c ∈ Ioo 0 D.radius)),
      hh] with r hr hd ht hf
    exact ⟨hr,hd,ht,hf.trans h₀⟩
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  exact ⟨Ioo a b,fun _ h ↦ (hsub h).1,isOpen_Ioo,ordConnected_Ioo,hab,θ,
    fun _ h ↦ (hsub h).2.1.contDiffWithinAt,fun _ h ↦ (hsub h).2.2.1,hcθ,
    fun _ h ↦ (sub_eq_zero.mp (hsub h).2.2.2).symm⟩

#print axioms implicit_label

end DefinableGradient.Bands.Downward
