module

public import DefinableGradient.ReturnExclusionRowTest
public import DefinableGradient.ReturnExclusionRowSmooth

/-! # The row graph with all parameters free -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "m₀" => D.C.m
local notation "ℓ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
local notation "d₀" => ((κ + 1 + 1) + (m₀ + ℓ))
open Return

/-- Proposition 6.8 (prop:return, eq:return-row-graph). Read the
parameters ν, h, ξ, z in order. The final covector has ℓ entries. -/
def rowParameters (t : Point d₀) : (Point D.C.k × ℝ) × ℝ × Point m₀ × Point ℓ :=
  let y := readPair (fstCoord (κ+1+1) (m₀+ℓ) t)
  let v := Formula.last (κ+1+1) (m₀+ℓ) t
  (readPair y.1, y.2, fstCoord m₀ ℓ v, Formula.last m₀ ℓ v)

#print axioms rowParameters

/-- Proposition 6.8 (prop:return, eq:return-row-graph). Every tuple
is available as a parameter of the joint definable family. -/
theorem rowParameters_surjective :
    Function.Surjective (rowParameters D) := by
  rintro ⟨ν, h, x, z⟩
  refine ⟨concatenate (Cap.pair (Cap.pair ν, h)) (concatenate x z), ?_⟩
  simp only [rowParameters, fstCoord_concat, last_concat, read_pair]

#print axioms rowParameters_surjective

/-- Proposition 6.8 (prop:return, eq:return-row-graph). All projections
are polynomial terms in the free variables. -/
theorem row_terms {n : ℕ} {u : Point n → Point (D.C.k.val + 1 + 1 + (D.C.m + (D.C.m + 1)))}
    (hu : Tuple u) :
    let p := rowParameters D ∘ u
    Tuple (fun t ↦ (p t).1.1) ∧ Term (fun t ↦ (p t).1.2) ∧ Term (fun t ↦ (p t).2.1) ∧
      Tuple (fun t ↦ (p t).2.2.1) ∧ Tuple (fun t ↦ (p t).2.2.2) :=
  ⟨fun i ↦ hu (((i.castAdd 1).castAdd 1).castAdd (m₀+ℓ)),
    hu ((((0 : Fin 1).natAdd κ).castAdd 1).castAdd (m₀+ℓ)),
    hu (((0 : Fin 1).natAdd (κ+1)).castAdd (m₀+ℓ)),
    fun i ↦ hu ((i.castAdd ℓ).natAdd (κ+1+1)),
    fun i ↦ hu ((i.natAdd m₀).natAdd (κ+1+1))⟩

#print axioms row_terms

/-- Proposition 6.8 (prop:return, eq:return-row-graph). The full set Y
with the two real variables and output following the parameters. -/
def rowGraph (S : AtlasInput D → ℝ) := {t : Point (d₀+2+1) |
  let p := rowParameters D (fstCoord d₀ 2 (fstCoord (d₀+2) 1 t))
  let q := Formula.last d₀ 2 (fstCoord (d₀+2) 1 t)
  p.1 ∈ D.parameters ∧ 0 < p.2.1 ∧ p.2.2.1 ∈ D.C.U ∧
    (q 0, q 1) ∈ rowDomain D S p.1 p.2.1 p.2.2.1 ∧
    rowValue D S p.1 p.2.1 p.2.2.1 p.2.2.2 (q 0, q 1) = Formula.last (d₀+2) 1 t 0}

#print axioms rowGraph

/-- Proposition 6.8 (prop:return, eq:return-row-graph). The graph is
definable simultaneously in every parameter. -/
theorem rowGraph_def (hS : AtlasGraph D (singletonCoord ∘ S)) :
    D.C.S.DefSet (rowGraph D S) := by
  obtain ⟨hw, hb, hh, hx, hz⟩ := row_terms D ((first d₀ 2).lift 1)
  exact row_test D hS (Nat.succ_pos _) hw hb hh hx hz
    ((second d₀ 2 0).lift 1) ((second d₀ 2 1).lift 1) (second _ 1 0)

#print axioms rowGraph_def

end DefinableGradient.Polar.Exclusion
