module

public import DefinableGradient.ReturnHeightClear
public import DefinableGradient.ReturnHeightMetricOriginal

/-! # Eliminate the projection of each failed test -/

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
The selected pair would be regular by the metric estimate and
clearance. This discharges one projected failure set. -/
theorem exclude (hb : b ∈ Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hl : 0 < l)
    (hρ : 0 < ρ) (hH : 1 ≤ H)
    (hg : ∀ x ∈ W, ‖(C.g x)⁻¹‖ ≤ H)
    (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hy : MapsTo (physical C) (W ×ˢ radialRange) O)
    (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ))
    (hW : W ∈ C.family)
    (hF : DefHeight C.S D₀ (singletonCoord ∘ F₀))
    (hX : C.S.DefSet ((T₀).symm '' (A₀ \ R₀))) (hP : C.S.DefSet P₀) :
    ∃ V ∈ C.family, V ⊆ W \ P₀ := by
  obtain ⟨G, hG, hopen, hGW, f, hd, hb', hc, hsel⟩ := smooth_selection hb hρ hW hF hX hP
  obtain ⟨ε, hε, hδ⟩ := threshold hτ hl hH
  obtain ⟨V, hV, hVG, hs⟩ := small_derivatives hG hopen hd hb' hc hε
  refine ⟨V, hV, ?_⟩
  intro x hx
  refine ⟨hGW (hVG hx), ?_⟩
  intro hp
  obtain ⟨⟨hz, hn⟩, he⟩ := hsel x ⟨hp, hVG hx⟩
  obtain ⟨ha, hd'⟩ := hs x hx
  have hu := hd' 0
  have ht := hd' 1
  have hv := hd' 2
  have h := metric hτ hl hH hg hO ho hy hφ hz hu.1 ht.1 hv.1 he
  have h' := h.trans (hδ _ _ _ _ _ ha ht.2 hv.2 hu.2)
  have hrow := hz.2.2.2.2.1
  exact hn ⟨hz.1, hz.2.1, hz.2.2.1, hrow, (div_le_iff₀ (hl.trans_le hrow)).mp h'⟩

#print axioms exclude

end DefinableGradient.Return.Height
