module

public import DefinableGradient.ReturnLegs
public import DefinableGradient.EnergyBandsImplicit
public import DefinableGradient.EnergyBandsMaps

/-! # Implicit inversion over the open energy domain -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum Levels EnergyBands Choice

variable {m : ℕ} {S : OMinimal} {P D : Set (Point m × ℝ)} {ρ : ℝ}
  {H : (Point m × ℝ) × ℝ → ℝ} {e : Point m × ℝ → ℝ} {E : Set (Point m)}

/-- Lemma 6.4 (nri:central, eq:central-domain). The domain of the root
in the three variables y, R, v. Membership of (y,v) in D already requires
the label v to belong to the open unit interval. -/
def rootDomain (P D : Set (Point m × ℝ)) (ρ : ℝ)
    (H : (Point m × ℝ) × ℝ → ℝ) (e : Point m × ℝ → ℝ) :=
  {z : (Point m × ℝ) × ℝ | z.1 ∈ P ∧ (z.1.1,z.2) ∈ D ∧
    ∃ s ∈ Ioo 0 ρ, H (z.1,s) = e (z.1.1,z.2)}

/-- Lemma 6.4 (nri:central, eq:central-root). The implicit function theorem
applied to H(y,R,s) − e(y,v) gives a local C² solution around each
root. The open conditions persist throughout a neighborhood. -/
theorem local_root (hP : IsOpen P) (hD : IsOpen D) (hs : D ⊆ E ×ˢ Ioo 0 1)
    (he : ContDiffOn ℝ 2 e (E ×ˢ Ioo 0 1))
    (hH : ContDiffOn ℝ 2 H (P ×ˢ Ioo 0 ρ))
    (hp : ∀ p ∈ P, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ H (p, t)) s)
    {z : (Point m × ℝ) × ℝ} (hz : z ∈ rootDomain P D ρ H e) :
    ∃ ψ : (Point m × ℝ) × ℝ → ℝ, ContDiffAt ℝ 2 ψ z ∧
      ∀ᶠ w in 𝓝 z, w ∈ rootDomain P D ρ H e ∧ ψ w ∈ Ioo 0 ρ ∧
        H (w.1,ψ w) = e (w.1.1,w.2) := by
  obtain ⟨hzP,hzD,s,hst,heq⟩ := hz
  let F := fun w : ((Point m × ℝ) × ℝ) × ℝ ↦ H (w.1.1,w.2) - e (w.1.1.1,w.1.2)
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hc : ContDiffAt ℝ 2 F (z,s) := by
    have h₁ := (hH.contDiffAt ((hP.prod isOpen_Ioo).mem_nhds
      (show (z.1,s) ∈ _ from ⟨hzP,hst⟩))).comp (z,s)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have h₂' := ((he.mono hs).contDiffAt (hD.mem_nhds hzD)).comp (z,s)
      (contDiffAt_fst.fst.fst.prodMk contDiffAt_fst.snd)
    exact h₁.sub h₂'
  have hj : HasFDerivAt (fun t ↦ (z,t))
      (ContinuousLinearMap.inr ℝ ((Point m × ℝ) × ℝ) ℝ) s :=
    (hasFDerivAt_const z s).prodMk (hasFDerivAt_id s)
  have hv : ((fderiv ℝ F (z,s)).comp
      (ContinuousLinearMap.inr ℝ ((Point m × ℝ) × ℝ) ℝ)).IsInvertible := by
    rw [← ((hc.differentiableAt h₂).hasFDerivAt.comp s hj).fderiv]
    apply invertible_real
    change 0 < deriv (fun t ↦ H (z.1,t) - e (z.1.1,z.2)) s
    rw [deriv_sub_const]
    exact hp _ hzP _ hst
  let ψ := hc.implicitFunction h₂ hv
  have hψ : ContDiffAt ℝ 2 ψ z := hc.contDiffAt_implicitFunction h₂ hv
  have h₀ : ψ z = s := hc.implicitFunction_apply_self h₂ hv
  have hh : ∀ᶠ w in 𝓝 z, F (w,ψ w) = F (z,s) :=
    hc.eventually_apply_implicitFunction h₂ hv
  have ht : ∀ᶠ w in 𝓝 z, ψ w ∈ Ioo 0 ρ :=
    hψ.continuousAt (isOpen_Ioo.mem_nhds (h₀.symm ▸ hst))
  have h₁ : ∀ᶠ w in 𝓝 z, w.1 ∈ P := continuousAt_fst (hP.mem_nhds hzP)
  have h₂' : ∀ᶠ w in 𝓝 z, (w.1.1,w.2) ∈ D :=
    (continuousAt_fst.fst.prodMk continuousAt_snd) (hD.mem_nhds hzD)
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hh,ht,h₁,h₂'] with w hw ht hp hd
  have he' : H (w.1,ψ w) = e (w.1.1,w.2) := sub_eq_zero.mp (hw.trans (sub_eq_zero.mpr heq))
  exact ⟨⟨hp,hd,ψ w,ht,he'⟩,ht,he'⟩

#print axioms rootDomain
#print axioms local_root

end DefinableGradient.Return.Central
