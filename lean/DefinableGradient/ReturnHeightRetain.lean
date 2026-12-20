module

public import DefinableGradient.ReturnHeightExclude
public import DefinableGradient.ReturnHeightGraphProjected

/-! # One open base for all rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp NormalChart.Rows
variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
local notation "T₀" => (Central.tripleSplit C.m)
local notation "P₀" => failures C W b τ l ρ φ i
local notation "A₀" => retained C W b τ l ρ φ i
local notation "R₀" => regular C W τ l ρ φ i
local notation "D₀" => (Set.prod (Set.prod W radialRange) (Ioo (0 : ℝ) ρ))
local notation "F₀" => (fun z : (Point C.m × ℝ) × ℝ ↦ row C φ i
  (Prod.fst (Prod.fst z)) (Prod.snd (Prod.fst z)) (Prod.snd z))

/-- Lemma 6.6 (nri:height, eq:height-projection).
Keep a single open member on which every projected failure is excluded. -/
theorem common_open (hb : b ∈ Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hl : 0 < l)
    (hρ : 0 < ρ) (hH : 1 ≤ H)
    (hg : ∀ x ∈ W, ‖(C.g x)⁻¹‖ ≤ H)
    (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hy : MapsTo (physical C) (W ×ˢ radialRange) O)
    (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ))
    (hq : 0 < q) (hW : W ∈ C.family) (hd : DefHeight C.S (O ×ˢ Ioo 0 ρ) φ) :
    ∃ U ∈ C.family, IsOpen U ∧ U ⊆ W ∧
      ∀ x ∈ U, ∀ j, x ∉ failures C W b τ l ρ φ j := by
  have h (j : Fin q) :=
    height_graphs C (b := b) (τ := τ) (l := l) (i := j) hq hW ho hy hφ hd
  apply all_rows (P := failures C W b τ l ρ φ) hW (fun _ _ hx ↦ hx.1) (fun j ↦ (h j).2.2.2.2)
  intro j
  obtain ⟨hf, _, _, hx, hp⟩ := h j
  exact exclude hb hτ hl hρ hH hg hO ho hy hφ hW hf hx hp

#print axioms common_open

end DefinableGradient.Return.Height
