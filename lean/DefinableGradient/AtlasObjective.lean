module

public import DefinableGradient.AtlasClosure

/-! # The quadratic objective on the joint cap graph -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}

local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "δ" => (κ + (μ + κ))

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-transform). Forget the parameter
in the graph of admissible quadruples before evaluating the objective. -/
def forget (x : Point (ρ + δ)) : Point (μ+1+δ) :=
  concatenate (Formula.last (κ+1) (μ+1) (fstCoord ρ δ x)) (Formula.last ρ δ x)

/-- Lemma 5.4 (lem:cap-atlas). The closure for a cap is contained in
the sphere closure at the very same base and energy. -/
theorem feasible_sub : MapsTo (forget D) (feasible D) (L (ambient D)) := by
  intro x hx
  let z := read D (fstCoord ρ δ x)
  let p := coordinates μ κ (Formula.last ρ δ x)
  have hz : z ∈ D.attained := hx.1
  have he : forget D x = concatenate (Cap.pair z.2) (triple p) := by
    simp only [forget,z,p,read,pair_read,triple_read]
  rw [he]
  apply (Levels.Choice.decode (ambient D) z.2 p).1.mpr
  constructor
  · obtain ⟨_,hy,u,hu,hr⟩ := hz
    exact ⟨hy,u,⟨hu.1.1,hu.2.1,hy,hu.1.1⟩,hr⟩
  · have hh : p ∈ D.level z.1 z.2.1 z.2.2 := hx.2
    apply closure_mono _ hh
    rintro _ ⟨u,⟨hu,hr⟩,rfl⟩
    exact ⟨hu.1.1,u,⟨hu.1.1,hu.2.1,hz.2.1,hu.1.1⟩,hr,rfl⟩

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-transform). Definability of the
objective on all the cap closures at once. -/
theorem objective_def : D.C.S.DefScalar (feasible D) (cost (ambient D) ∘ forget D) := by
  have hn : 0 < ρ + δ := Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _
  have ht : Tuple (forget D) := ((second (κ+1) (μ+1)).lift δ).cat (second ρ δ)
  apply scalar_of_test
  apply iff_test (((first (ρ + δ) 1).mem (Nat.succ_pos _) hn (feasible_def D)).conj
    (cost_test (ambient D) (Nat.succ_pos _) (ht.lift 1) (second _ _ 0)))
  exact fun _ ↦ and_congr_right fun hx ↦ and_iff_right (feasible_sub D hx)

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-lex). Decode the joint graph at
a particular triple with no assumption on the input. -/
theorem at_triple (z : AtlasInput D) (p : AtlasTriple D) :
    (concatenate (input D z) (triple p) ∈ feasible D ↔
      z ∈ D.attained ∧ p ∈ D.level z.1 z.2.1 z.2.2) ∧
    cost (ambient D) (forget D (concatenate (input D z) (triple p))) = (ambient D).F z.2.1 p := by
  constructor
  · simp only [feasible,mem_ofPred_eq,fstCoord_concat,last_concat,read_input,read_triple]
  · simp only [forget,fstCoord_concat,last_concat,input]
    exact (Levels.Choice.decode (ambient D) z.2 p).2

#print axioms forget
#print axioms feasible_sub
#print axioms objective_def
#print axioms at_triple

end DefinableGradient.Bands.Atlas
