module

public import DefinableGradient.AngularCostExclusion
public import DefinableGradient.AngularParameters

/-! # Parameter and radius cutoffs in Lemma 2.56 -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open OMinimal Formula
variable {S : OMinimal} {k : ℕ+} {H V : Set (Point 1)} {A R : ℝ} {G : Point k → ℝ}

/-- Lemma 2.56 (nri:s2:angular), the lower bound on the derivative of the
definable unit curve excludes bad parameters from an initial interval. -/
theorem angular_cutoff {h : Point 1 → Point k} (hH : S.DefSet H) (hV : S.DefSet V)
    (hd : dimension (H \ V) < 1) (hf : S.DefMap V h) (hy : ∀ x ∈ V, ‖h x‖ = 1)
    (lower : ∀ x ∈ V, 1 ≤ x 0 * Real.sqrt A * ‖deriv (fun t ↦ h (singletonCoord t)) (x 0)‖) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Ioo 0 κ, singletonCoord a ∉ H := by
  apply angular_parameter_cutoff hH hV hd
  exact fun _ hη hsub ↦ no_initial_angular_interval hf hy (fun a ha ↦ lower (singletonCoord a) ha)
    hη hsub

/-- Lemma 2.56 (nri:s2:angular), unpack H and E for a good parameter.
After shrinking its radius all violation fibers are empty. The remaining
weak inequality gives the original squared projected-gradient estimate. -/
theorem angular_radius {a : ℝ} (hR : 0 < R) (hA : 0 < A) (ha : a ∈ Ioo 0 1)
    (hgood : singletonCoord a ∉ badParameters R (badRadii R A G)) :
    ∃ δ ∈ Ioo 0 R, ∀ r ∈ Ioo 0 δ, ∀ ω : Point k, ‖ω‖ = 1 → G (r • ω) = -r ^ 2 / a →
      let v := gradient G (r • ω)
      A * a ^ (-2 : ℤ) ≤ ‖r⁻¹ • (v - ⟪ω, v⟫ • ω)‖ ^ 2 := by
  let Y := fun r ω ↦ ω ∈ violations R A G (concatenate (singletonCoord a) (singletonCoord r))
  have h : (0 : ℝ) ∉ closure {r ∈ Ioo 0 R | ∃ ω, Y r ω} := fun h₀ ↦ hgood ⟨ha,h₀⟩
  obtain ⟨δ,hδ,hh⟩ := angular_radius_cutoff hR h
  refine ⟨δ,hδ,?_⟩
  intro r hr ω hω hlevel v
  apply angular_square _ ha.1 hr.1 hA (le_of_not_gt ?_)
  intro hlt
  apply hh r hr ω
  change ω ∈ violations R A G (concatenate (singletonCoord a) (singletonCoord r))
  simpa only [violations,mem_ofPred_eq,fstCoord_concat,last_concat,singletonCoord,
    WithLp.ofLp_toLp] using And.intro ha ⟨⟨hr.1,hr.2.trans hδ.2⟩,hω,hlevel,hlt⟩

#print axioms angular_cutoff
#print axioms angular_radius
end DefinableGradient.Barrier
