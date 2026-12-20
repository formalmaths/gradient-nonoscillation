module

public import DefinableGradient.ReturnExclusionAtlasData
public import DefinableGradient.Recover

/-! # The three projections of the endpoint extension -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.End
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable {m k l n : ℕ}
local notation "δ" => (1 + (k + (m + k)))

/-- Proposition 6.8 (prop:return, eq:return-trace-components).
The first, scalar component of the joint trace. -/
def energy (m k : ℕ) : Point (1 + (k + (m + k))) →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0 : Point 1 →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (unpack 1 (k + (m + k))).toContinuousLinearMap)

/-- Proposition 6.8 (prop:return, eq:return-trace-components).
The second, spherical component. -/
def position (m k : ℕ) : Point (1 + (k + (m + k))) →L[ℝ] Point k :=
  let A := ((ContinuousLinearMap.snd ℝ _ _).comp (unpack 1 (k + (m + k))).toContinuousLinearMap)
  (ContinuousLinearMap.fst ℝ _ _).comp ((unpack k (m + k)).toContinuousLinearMap.comp A)

/-- Proposition 6.8 (prop:return, eq:return-trace-components).
The compactified pair of vectors in the last block. -/
def vectors (m k : ℕ) : Point (1 + (k + (m + k))) →L[ℝ] Point (m + k) :=
  let A := ((ContinuousLinearMap.snd ℝ _ _).comp (unpack 1 (k + (m + k))).toContinuousLinearMap)
  (ContinuousLinearMap.snd ℝ _ _).comp ((unpack k (m + k)).toContinuousLinearMap.comp A)

/-- Proposition 6.8 (prop:return, eq:return-trace-components).
The projections recover precisely the original components. -/
theorem components (F : ℝ) (σ : Point k) (h : Point (m + k)) :
    let G := concatenate (singletonCoord F) (concatenate σ h)
    energy m k G = F ∧ position m k G = σ ∧ vectors m k G = h := by
  intro G
  change (fstCoord 1 _ G 0) = _ ∧ fstCoord k (m + k) (last 1 _ G) = _ ∧
    last k (m + k) (last 1 _ G) = _
  simp [G,fstCoord_concat,last_concat,singletonCoord]

/-- Proposition 6.8 (prop:return, eq:return-trace-components).
All three projections preserve C² regularity and definability of the
limiting function. -/
theorem regular {S : OMinimal} {O : Set (Point m)} {L : Point m → Point δ}
    (hm : 0 < m) (ho : S.DefSet O) (hd : S.DefMap O L) (hc : ContDiffOn ℝ 2 L O) :
    ContDiffOn ℝ 2 (energy m k ∘ L) O ∧ S.DefScalar O (energy m k ∘ L) ∧
    ContDiffOn ℝ 2 (position m k ∘ L) O ∧ S.DefMap O (position m k ∘ L) ∧
    ContDiffOn ℝ 2 (vectors m k ∘ L) O ∧ S.DefMap O (vectors m k ∘ L) := by
  have hn : 0 < δ := Nat.add_pos_left one_pos _
  refine ⟨(energy m k).contDiff.comp_contDiffOn hc,?_,
    (position m k).contDiff.comp_contDiffOn hc,Levels.BandCells.array_def hm ho ?_,
    (vectors m k).contDiff.comp_contDiffOn hc,Levels.BandCells.array_def hm ho ?_⟩
  · exact RankAux.coord_def hm hn hd ((0 : Fin 1).castAdd (k + (m + k)))
  · exact fun i ↦ RankAux.coord_def hm hn hd ((i.castAdd (m + k)).natAdd 1)
  · exact fun i ↦ RankAux.coord_def hm hn hd ((i.natAdd k).natAdd 1)

#print axioms energy
#print axioms position
#print axioms vectors
#print axioms components
#print axioms regular

end DefinableGradient.Polar.Exclusion.End
