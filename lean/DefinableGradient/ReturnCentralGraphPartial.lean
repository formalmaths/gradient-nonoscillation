module

public import DefinableGradient.ReturnCentralGroup

/-! # Definability of the height partials -/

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

/-- Lemma 6.4 (nri:central, eq:central-partials). In the three-block
coordinates a fixed directional derivative is definable on the full
open set of differentiability. -/
theorem height_partial_def {V : Set ((Point m × ℝ) × ℝ)}
    (ho : IsOpen V) (hc : ContDiffOn ℝ 1 H V)
    (hd : DefHeight S V (singletonCoord ∘ H)) (p : (Point m × ℝ) × ℝ)
    {K : (Point m × ℝ) × ℝ → ℝ} (he : ∀ z ∈ V, K z = fderiv ℝ H z p) :
    DefHeight S V (singletonCoord ∘ K) := by
  let T := tripleSplit m
  let Q := T.symm '' V
  have hQ : IsOpen Q := T.symm.isOpenMap _ ho
  have ht : MapsTo T Q V := by
    rintro _ ⟨z,hz,rfl⟩
    simpa using hz
  have hg : S.DefScalar Q (H ∘ T) := height_iff.mp hd
  have hf := Unary.direction_def hQ hg (hc.comp T.contDiff.contDiffOn ht) (T.symm p)
  apply height_iff.mpr
  change S.DefScalar Q (K ∘ T)
  unfold DefScalar DefMap at hf ⊢
  refine Eq.mp (congrArg S.DefSet (image_congr ?_)) hf
  intro x hx
  have hh := (hc.contDiffAt (ho.mem_nhds (ht hx))).differentiableAt one_ne_zero
  have h : fderiv ℝ (H ∘ T) x (T.symm p) = K (T x) := by
    rw [(hh.hasFDerivAt.comp x T.hasFDerivAt).fderiv,he _ (ht hx)]
    exact congrArg (fderiv ℝ H (T x)) (T.apply_symm_apply p)
  exact congrArg (fun t ↦ concatenate x (singletonCoord t)) h

/-- Lemma 6.4 (nri:central, eq:central-partials). Read the two indicated
partials of the height function as the derivatives along the unit
coordinate directions for R and s. -/
theorem height_partials (hP : IsOpen P) (hH : ContDiffOn ℝ 2 H (P ×ˢ T₀))
    (hd : DefHeight S (P ×ˢ T₀) (singletonCoord ∘ H)) :
    DefHeight S (P ×ˢ T₀)
      (singletonCoord ∘ (fun z ↦ deriv (fun r ↦ H ((z.1.1,r),z.2)) z.1.2)) ∧
    DefHeight S (P ×ˢ T₀)
      (singletonCoord ∘ (fun z ↦ deriv (fun t ↦ H (z.1,t)) z.2)) := by
  have ho : IsOpen (P ×ˢ T₀) := hP.prod isOpen_Ioo
  have hf := hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hh (z) (hz : z ∈ P ×ˢ T₀) :=
    ((hf.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  constructor
  · apply height_partial_def ho hf hd ((0,1),0)
    intro z hz
    exact ((hh z hz).comp_hasDerivAt z.1.2
      (((hasDerivAt_const z.1.2 z.1.1).prodMk (hasDerivAt_id' z.1.2)).prodMk
        (hasDerivAt_const z.1.2 z.2))).deriv
  · apply height_partial_def ho hf hd (0,1)
    intro z hz
    exact ((hh z hz).comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

#print axioms height_partial_def
#print axioms height_partials

end DefinableGradient.Return.Central
