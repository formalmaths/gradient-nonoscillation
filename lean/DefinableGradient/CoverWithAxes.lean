module

public import DefinableGradient.CoverCombine
public import DefinableGradient.CoverAxes

/-! # Returning smooth graph pieces to the original coordinates -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), conditional reduction from smooth graphs to
sets with a common local secant estimate. Undo each coordinate swap
after applying the supplied local-to-global implication. -/
theorem graph_with_axes {S : OMinimal} {m : ℕ} {V : Set (Point m)} (hv : IsOpen V)
    {f : Point m → ℝ} (hf : S.DefScalar V f) (hc : ContDiffOn ℝ 1 f V)
    (hl : ∀ (A : Set (Point (m + 1))) (K : ℝ), 0 ≤ K → S.DefSet A →
      (∀ z ∈ A, LocalVertical A K z) → ProjectionPieces S (Nat.lt_succ_self m) A) :
    ProjectionPieces S (Nat.lt_succ_self m)
      ((fun x ↦ concatenate x (singletonCoord (f x))) '' V) := by
  obtain ⟨A,K,hK,ha,hg⟩ := local_axes hv hf hc
  have hi (i : Fin (m + 1)) := (hl (A i) K hK (ha i).1 (ha i).2).rotate (axisSwap i).symm
  apply (projections_iUnion hi).mono
  intro z hz
  obtain ⟨i,hz'⟩ := hg z hz
  exact mem_iUnion.mpr ⟨i,_,hz',(axisSwap i).symm_apply_apply z⟩

#print axioms graph_with_axes

end DefinableGradient.Cover
