module

public import DefinableGradient.ReturnCentralGraphSubst

/-! # Regroup the height variables and the joint map -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {S : OMinimal} {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E U : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)

/-- Lemma 6.4 (nri:central, eq:central-partials). The ordered coordinates
of (y,(R,v)) and ((y,R),v) are the same. -/
theorem encode_regroup (z : Point m × Point 2) :
    concatenate z.1 z.2 = (tripleSplit m).symm (regroup m z) := by
  apply (tripleSplit m).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change regroup m (unpack m 2 (concatenate z.1 z.2)) = regroup m z
  rw [unpack_cat]

/-- Lemma 6.4 (nri:central, eq:central-tests). Regrouping does not
change the packed set used in the definability test. -/
theorem regroup_set (A : Set ((Point m × ℝ) × ℝ)) :
    (fun z ↦ concatenate z.1 z.2) '' (regroup m ⁻¹' A) = (tripleSplit m).symm '' A := by
  simp_rw [encode_regroup]
  rw [← image_image,image_preimage_eq _ (regroup m).surjective]

/-- Lemma 6.4 (nri:central, eq:central-partials). The same coordinate
identification applies with the graph output appended. -/
theorem regroup_graph {A : Set ((Point m × ℝ) × ℝ)}
    {f : (Point m × ℝ) × ℝ → Point k} (hf : DefHeight S A f) :
    DefPairMap S (regroup m ⁻¹' A) (f ∘ regroup m) := by
  unfold DefPairMap
  simp_rw [encode_regroup,Function.comp_apply]
  let F := fun z ↦ concatenate ((tripleSplit m).symm z) (f z)
  change S.DefSet ((fun z ↦ F (regroup m z)) '' (regroup m ⁻¹' A))
  rw [← image_image,image_preimage_eq _ (regroup m).surjective]
  exact hf

/-- Lemma 6.4 (nri:central, eq:central-partials). The two components
of Υ are obtained from the selected profile and the implicit solution. -/
theorem upsilon_def (hk : 0 < k) (hs : D ⊆ E ×ˢ Ioo 0 1)
    (hσ : Cap.DefGraph S (E ×ˢ Ioo 0 1) σ)
    (hχ : DefHeight S A₀ (singletonCoord ∘ χ)) :
    DefPairMap S (regroup m ⁻¹' A₀) (upsilon σ χ ∘ regroup m) := by
  have hf := pull_label hχ hσ (fun _ hz ↦ hs hz.2.1)
  exact regroup_graph (height_iff.mpr (WorkOrder.binary_map (Nat.succ_pos _) hk one_pos
    (height_iff.mp hf) (height_iff.mp hχ) concatenate (fun f g ↦ f.cat g)))

#print axioms encode_regroup
#print axioms regroup_set
#print axioms regroup_graph
#print axioms upsilon_def

end DefinableGradient.Return.Central
