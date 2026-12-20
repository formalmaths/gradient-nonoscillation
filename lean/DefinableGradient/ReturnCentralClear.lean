module

public import DefinableGradient.ReturnCentralTests
public import DefinableGradient.ReturnCentralChoice
public import DefinableGradient.ReturnCentralPlaneBound
public import DefinableGradient.ReturnCentralGraph
public import DefinableGradient.ReturnCentralPayOriginal

/-! # Uniform control of the base derivative at the tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable (C : Anchored) {E : Set (Point C.m)}
  {O : Set (Point C.m × ℝ)} {ρ : ℝ}
  {F H : (Point C.m × ℝ) × ℝ → ℝ}
local notation "P₀" => (Set.inter (Set.prod E C.I) (Set.preimage C.ζ O))
local notation "T₀" => (Ioo (0 : ℝ) ρ)
variable {P D : Set (Point C.m × ℝ)} {γ ν τ : ℝ} {p : ℕ+}
  {χ : (Point C.m × ℝ) × ℝ → ℝ} {e μ : Point C.m × ℝ → ℝ}
  {ψ : Point C.m → Point p} {σ : Point C.m × ℝ → Point C.k}
local notation "A₀" => rootDomain P D ρ H e
local notation "G₁" => testDomain C.a μ γ (rootDomain P D ρ H e) H χ

/-- Lemma 6.4 (nri:central, eq:central-transverse through eq:central-clear).
Choose from the exceptional set and use clearance to exclude its projection.
Return both required base estimates on the same family member. -/
theorem central_clear (hK : C.K = 1)
    (hE : E ∈ C.family) (hO : IsOpen E) (hw : E ⊆ C.W)
    (hψ : ContDiffOn ℝ 2 ψ E) (hbψ : Bornology.IsBounded (ψ '' E)) (hdψ : C.S.DefMap E ψ)
    (hσ : ContDiffOn ℝ 2 σ (E ×ˢ Ioo 0 1)) (hdσ : Cap.DefGraph C.S (E ×ˢ Ioo 0 1) σ)
    (hbσ : Bornology.IsBounded (σ '' (E ×ˢ Ioo 0 1)))
    (hμ : Cap.DefGraph C.S D (singletonCoord ∘ μ))
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν) (hτ : 0 < τ)
    (hd : DefHeight C.S (P ×ˢ T₀) (singletonCoord ∘ H))
    (hdχ : DefHeight C.S A₀ (singletonCoord ∘ χ))
    (hsub : P ⊆ E ×ˢ C.I)
    (hP : IsOpen P) (hD : IsOpen D) (hs : D ⊆ E ×ˢ Ioo 0 1)
    (he : ContDiffOn ℝ 2 e (E ×ˢ Ioo 0 1))
    (hH : ContDiffOn ℝ 2 H (P ×ˢ T₀))
    (ho : IsOpen A₀) (hc : ContDiffOn ℝ 2 χ A₀) (ht : MapsTo χ A₀ T₀)
    (hr : ∀ z ∈ A₀, ∀ s ∈ T₀, H (z.1, s) = e (z.1.1, z.2) ↔ s = χ z)
    (hp : ∀ p ∈ P, ∀ s ∈ T₀, 0 < deriv (fun t ↦ H (p, t)) s)
    (hlabel : ∀ y v, (y, v) ∈ D →
      ‖deriv (fun r ↦ σ (y, r)) v‖ ≤ 2 * (C.k.val : ℝ) ∧
      0 < deriv (fun r ↦ e (y, r)) v ∧
      deriv (fun r ↦ e (y, r)) v ≤ (1 + 2 * (C.k.val : ℝ)) * C.a y * μ (y, v)) :
    ∃ B ∈ C.family, B ⊆ E ∧ (∀ y ∈ B, C.a y * ‖fderiv ℝ ψ y‖ ≤ τ) ∧
      ∀ y ∈ B, ∀ R v, ((y, R), v) ∈ G₁ →
        C.a y * max ‖fderiv ℝ (fun x ↦ σ (x, v)) y‖ ‖gradient (fun x ↦ χ ((x, R), v)) y‖ ≤ ν := by
  have hI : C.I = Ioo (-2 : ℝ) 2 := by rw [C.interval, hK]; norm_num
  obtain ⟨hf, hb⟩ := upsilon_data hs hσ hbσ hc ht
  have hdf := upsilon_def C.k.pos hs hdσ hdχ
  have hdg := testDomain_def C.positiveDim hs hE.1 C.width.2.2 hμ hP hH hd hdχ ht γ
  have hA := ho.preimage (regroup C.m).continuous
  have hGA : (regroup C.m ⁻¹' G₁) ⊆ (regroup C.m ⁻¹' A₀) := fun _ h ↦ h.1
  have hG (z) (hz : z ∈ regroup C.m ⁻¹' G₁) :
      z.1 ∈ E ∧ ‖z.2‖ ≤ 3 ∧
      ‖fderiv ℝ (fun w ↦ (upsilon σ χ ∘ regroup C.m) (z.1, w)) z.2‖ ≤
        2 + 4 * (C.k.val : ℝ) := by
    change ((z.1, z.2 0), z.2 1) ∈ G₁ at hz
    have hi := (hsub hz.1.1).2
    rw [hI] at hi
    obtain ⟨hu, hv⟩ := partial_bounds hP hD hs he hH ho hc ht hr hp hlabel hz
    exact ⟨(hs hz.1.2.1).1, plane_bound hi (hs hz.1.2.1).2,
      transverse hs hσ ho hc (z := z) hz.1 hγ (hlabel _ _ hz.1.2.1).1 hu hv⟩
  obtain ⟨B, hB, hBE, hbψ', h₀⟩ := choice_clear C hE hO hw (p := p)
    (hψ.of_le (by norm_num)) hbψ hdψ hν hτ hA hb hf hdf hGA hdg hG
  refine ⟨B, hB, hBE, hbψ', ?_⟩
  intro y hy R v hz
  have h₁ := h₀ ((regroup C.m).symm ((y, R), v)) (by
    rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact hz) hy
  have h₂ := (((hσ.mono hs).contDiffAt (hD.mem_nhds hz.1.2.1)).differentiableAt
    (by norm_num)).comp y (differentiableAt_id.prodMk (differentiableAt_const v))
  have hx : DifferentiableAt ℝ (fun x ↦ (x, R)) y :=
    differentiableAt_id.prodMk (differentiableAt_const R)
  have h₃ := ((hc.contDiffAt (ho.mem_nhds hz.1)).differentiableAt (by norm_num)).comp y
    (hx.prodMk (differentiableAt_const v))
  exact scaled (C.width.2.1 _ (hE.1 (hBE hy))) h₂ h₃ h₁

#print axioms central_clear

end DefinableGradient.Return.Central
