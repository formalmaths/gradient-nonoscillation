module

public import DefinableGradient.AtlasLists

/-! # Simultaneous decomposition for every cap -/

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

local notation "P₀" => (Subtype.mk (κ + 1) (Nat.succ_pos _) : ℕ+)
local notation "M₀" => (Subtype.mk (μ) (Nat.succ_pos _) : ℕ+)
local notation "B₀" => (Point (κ + 1) × Point μ)
local notation "X₀" => (Point (κ + 1) × Point μ × ℝ)

open Levels.BandCells
variable {W : Set B₀} {t : Point (κ + 1)}

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-intervals to eq:cap-cells-ends).
Apply the parameterized band theorem once to all caps. The exceptional
set has small dimension separately at each parameter. -/
theorem decomposition :
    ∃ F : Set (Set B₀), F.Finite ∧ F.Pairwise Disjoint ∧
      (∀ t, readPair t ∈ D.parameters →
        dimension (smallDomain D.C \ ⋃ W ∈ F, base D W t) < ((μ : ℕ) : EReal)) ∧
      ∀ W ∈ F, ∃ A, Listed D W A := by
  let n : ℕ+ := ⟨δ,Nat.add_pos_left D.C.k.pos _⟩
  let T := {t : Point (κ + 1) | readPair t ∈ D.parameters}
  let U := smallDomain D.C
  let f := fun z ↦ triple (selector D (unpacked D z))
  let b := fun z ↦ (selector D (unpacked D z)).1
  have hk : κ ≤ n.val := Nat.le_add_right _ _
  have hi : ∀ z ∈ restricted D, ∀ i, b z i = f z (Fin.castLE hk i) :=
    fun _ _ i ↦ (Fin.append_left _ _ i).symm
  have hs : restricted D ⊆ T ×ˢ U ×ˢ (univ : Set ℝ) :=
    fun _ h ↦ ⟨h.1.1,h.2,mem_univ _⟩
  obtain ⟨F,hF,hsep,hsmall,h⟩ := band_cells_original D.C.S P₀ M₀ D.C.k n hk T U
    (parameters_def D) (small D.C).2 (small D.C).1.2.1 (restricted D) hs
    (restricted_def D) f b (restricted_graph D) hi (angular_bound D)
    (fun _ ht _ hy ↦ (restricted_range D ht hy).2)
  refine ⟨F,hF,hsep,hsmall,fun W hW ↦ ?_⟩
  obtain ⟨hs,hd,j,l,ε,α,β,g,low,high,hε,ha,hb,hg,hl,hh,hsec⟩ := h W hW
  let A : Lists D := ⟨j,l,ε,α,β,g,low,high⟩
  refine ⟨A,hs,hd,hε,ha,hb,hg,hl,hh,fun t ht ↦ ?_⟩
  obtain ⟨ho,hα,hβ,hg',hl',hh',hp,_,hi'⟩ := hsec t ht
  refine ⟨ho,hα,hβ,hg',hl',hh',?_,fun i ↦ ?_⟩
  · intro y hy
    rw [← (restricted_range D ht hy.1).1]
    exact hp y hy
  obtain ⟨⟨B,_,hB,hdef,rfl,hf⟩,hend⟩ := hi' i
  refine ⟨hB,hdef,?_,hend⟩
  exact ((coordinates μ κ).contDiff.comp_contDiffOn hf).congr
    (fun _ _ ↦ (read_triple _).symm)

#print axioms decomposition

end DefinableGradient.Bands.Atlas
