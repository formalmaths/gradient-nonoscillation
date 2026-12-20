module

public import DefinableGradient.ReturnExclusionHessTests

/-! # Positive boundary sections on one band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Hess
variable (D : Band)
local notation "m₀" => D.C.m + 1

/-- Proposition 6.8 (prop:return, eq:return-boundaries).
Use part (iii) of Lemma 5.16 on the given band. The number of
coordinates can be zero when the frontier misses the open interval. -/
theorem one {Y : ℝ} (hY : 0 < Y) :
    ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ D.O ∧
    ∃ H : Set (Point m₀ → ℝ), H.Finite ∧
      (∀ α ∈ H, ContDiffOn ℝ 2 α W ∧ MapsTo α W (Ioo 0 D.radius) ∧ D.C.S.DefScalar W α) ∧
      ∀ y ∈ W, frontier (signSet D Y 1 y) ∩ Ioo 0 D.radius ⊆ (fun α ↦ α y) '' H := by
  obtain ⟨_, _, W, hW, ho, hs, r, α, hd, hc, h⟩ :=
    Cap.cap_hessian_original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sign_data D hY)
  let f := fun (i : Fin r) y ↦ α y i
  refine ⟨W, hW, ho, hs, range f, finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hc, fun y hy ↦ (h y hy).1 i,
      RankAux.coord_def (Nat.succ_pos _) (Nat.zero_lt_of_lt i.isLt) hd i⟩
  · intro y hy s hmem
    rw [(h y hy).2.1] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact ⟨f i, mem_range_self _, hi⟩

#print axioms one

end Hess

end DefinableGradient.Polar.Exclusion
