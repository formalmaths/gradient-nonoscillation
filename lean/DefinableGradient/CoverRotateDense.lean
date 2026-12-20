module

public import DefinableGradient.CoverRotate
public import DefinableGradient.CoverBands

/-! # Rotation of dense covers and boundary pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover). An orthogonal transformation sends a
finite dense family of definable pieces with uniform local-to-global
estimates to another such family. -/
theorem rotate_dense {n : ℕ} {S : OMinimal} {U : Set (Point n)}
    (h : DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) U)
    (R : Point n ≃ₗᵢ[ℝ] Point n) :
    DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) (R '' U) := by
  obtain ⟨T, hT, hp, hc⟩ := h
  refine ⟨(fun W ↦ R '' W) '' T, hT.image _, ?_, ?_⟩
  · rintro _ ⟨W, hW, rfl⟩
    obtain ⟨hs, hd, hw⟩ := hp W hW
    exact ⟨image_mono hs, rotate_defSet hd R, hw.rotate R⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hR : R x ∈ closure (R '' ⋃₀ T) :=
      mem_closure_image R.continuous.continuousAt (hc hx)
    refine closure_mono ?_ hR
    rintro _ ⟨y, ⟨W, hW, hy⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hW, mem_image_of_mem _ hy⟩

/-- Lemma 2.37 (pre:cover). Rotate the entire open set and all the
boundary pieces by a single orthogonal transformation. -/
theorem rotate_directed {m : ℕ} {S : OMinimal} {U : Set (Point (m + 1))}
    {v : Point (m + 1)} (hv : Directed S U v) :
    ∃ (R : Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1)) (P : Set (Set (Point (m + 1)))),
      P.Finite ∧ frontier (R '' U) ⊆ ⋃₀ P ∧
      ∀ A ∈ P, S.DefSet A ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ A, LocalVertical A K z := by
  obtain ⟨R, hr⟩ := rotate_axis v
  obtain ⟨hv, P, hp, hsub, h⟩ := hv
  refine ⟨R, (fun A ↦ R '' A) '' P, hp.image _, ?_, ?_⟩
  · have he : R '' frontier U = frontier (R '' U) := R.toHomeomorph.image_frontier U
    rw [← he]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hxA⟩ := hsub hx
    exact ⟨_, mem_image_of_mem _ hA, mem_image_of_mem _ hxA⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨hd, K, hk, ht⟩ := h A hA
    exact ⟨rotate_defSet hd R, 1 + K * ‖v‖, add_nonneg zero_le_one
      (mul_nonneg hk.le (norm_nonneg _)), rotate_transverse hv hr ht⟩

#print axioms rotate_dense
#print axioms rotate_directed
end DefinableGradient.Cover
