module

public import DefinableGradient.CapEndChoice

/-! # Choice of endpoint tolerances -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}
open Levels.Choice
variable {Δ τ : Point j → ℝ}


/-- Lemma 5.3 (lem:cap-extension, following eq:cap-oscillation).
Definable choice of a positive tolerance on the entire original base. -/
theorem tolerance (hb : 0 < b) (hd : S.DefSet O) (hg : DefGraph S (O ×ˢ Ioo 0 b) G)
    (ha : S.DefMap O A) (hΔ : S.DefScalar O Δ)
    (hl : ∀ y ∈ O, Tendsto (fun s ↦ G (y, s)) (𝓝[Ioo 0 b] w) (𝓝 (A y))) :
    ∃ τ : Point j → ℝ, S.DefScalar O τ ∧ (∀ u ∈ O, τ u ∈ Ioo 0 b) ∧
      ∀ z ∈ O ×ˢ Ioo 0 b, 0 < Δ z.1 → |z.2 - w| < τ z.1 →
        2 * ‖G z - A z.1‖ < Δ z.1 := by
  obtain ⟨f,hf,h⟩ := Cover.Fibers.choice (radii_def hd hg ha hΔ w) j.pos one_pos hd
    (fun u hu ↦ let ⟨r,hr⟩ := radii_nonempty hb (hl u hu) Δ; ⟨r,hu,hr⟩)
  exact ⟨fun u ↦ f u 0, RankAux.coord_def j.pos one_pos hf 0,
    fun u hu ↦ (h u hu).2.1, fun z hz hp ↦ (h _ hz.1).2.2 hp _ hz.2⟩

#print axioms tolerance

end DefinableGradient.Cap.Endpoint
