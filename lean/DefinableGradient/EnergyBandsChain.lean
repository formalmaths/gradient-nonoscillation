module

public import DefinableGradient.EnergyBandsProfile

/-! # The final two chain identities in the increasing coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}
variable {e : Point C.m × ℝ → ℝ}

/-- Lemma 3.25 (lem:bands, eq:band-chain), the horizontal direction
in a product differential is the derivative at fixed last variable. -/
theorem at_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {F : Point m × ℝ → E} {y : Point m} {v : ℝ}
    (hd : DifferentiableAt ℝ F (y, v)) (d : Point m) :
    fderiv ℝ F (y, v) (d, 0) = fderiv ℝ (fun x ↦ F (x, v)) y d := by
  have h := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const v y))
  exact (DFunLike.congr_fun h.fderiv d).symm

/-- Lemma 3.25 (lem:bands, eq:band-chain). Apply Lemma 3.23 again,
now along the reparametrized triple. The second coordinate direction
gives the vertical identity and every horizontal direction gives the
transpose identity for the base gradient. -/
theorem reparametrized (ho : IsOpen V) (hv : C.S.DefSet V)
    (he : ContDiffOn ℝ 2 e (V ×ˢ Ioo (0 : ℝ) 1))
    (hd : Cap.DefGraph C.S (V ×ˢ Ioo (0 : ℝ) 1) (singletonCoord ∘ e))
    (hm : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ C.E)
    (hf : ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e z)) (V ×ˢ Ioo (0 : ℝ) 1))
    (hσ : ContDiffOn ℝ 2 (fun z ↦ C.σ (z.1, e z)) (V ×ˢ Ioo (0 : ℝ) 1))
    {y : Point C.m} (hy : y ∈ V) {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1)
    (hp : 0 < deriv (fun t ↦ e (y, t)) v) :
    Chain C e (fun z ↦ C.σ (z.1, e z)) y v (e (y, v)) := by
  have hD := ho.prod (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
  have hde := (he.contDiffAt (hD.mem_nhds (show (y,v) ∈ _ from ⟨hy,h⟩))).differentiableAt
    (by norm_num)
  have hds := (hσ.contDiffAt (hD.mem_nhds (show (y,v) ∈ _ from ⟨hy,h⟩))).differentiableAt
    (by norm_num)
  have hh := product_chain C hD (unit_domain C.m.pos hv) he hd hm hf (y,v) ⟨hy,h⟩
  refine ⟨hp,?_,horizontal C ?_⟩
  · have h₀ := hh (0,1)
    rw [vertical hde,vertical hds] at h₀
    simpa only [inner_zero_right,zero_add] using h₀
  · intro d
    have h₁ := hh (d,0)
    rw [at_fixed hde,at_fixed hds] at h₁
    exact h₁

#print axioms at_fixed
#print axioms reparametrized

end DefinableGradient.Levels.EnergyBands
