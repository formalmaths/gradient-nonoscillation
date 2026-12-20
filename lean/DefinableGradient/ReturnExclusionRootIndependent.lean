module

public import DefinableGradient.ReturnExclusionRootIndependentGraph
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), one radial inverse independent of the direction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Return Levels.Choice Levels.EnergyBands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (A : Anchored)
    {W₆ W₇ W₈ : Set (Point A.m)} {g : Point A.m × ℝ → Point A.m × ℝ}

/-- Proposition 6.8 (prop:return), eq:return-independent. Restrict
to a retained open base. The definable inverse is independent of
the tolerance, by injectivity, and of the unit direction, by the
slice identity. The estimate is uniform in v throughout the closed
inner annulus. -/
theorem independent (hk : A.K = 1)
    (ha : ∀ y ∈ A.W, ∀ z ∈ A.D, A.b (y, z) = A.b (y, ‖z‖ • A.e))
    (h₆ : W₆ ∈ A.family) (h₇ : W₇ ∈ A.family) :
    ∃ W₈ ∈ A.family, IsOpen W₈ ∧ W₈ ⊆ W₇ ∧ ∃ g : Point A.m × ℝ → Point A.m × ℝ,
      MapsTo g (W₈ ×ˢ 𝕍) (W₆ ×ˢ 𝔸) ∧ Cap.DefGraph A.S (W₈ ×ˢ 𝕍) (Cap.pair ∘ g) ∧
      Cap.DefGraph A.S (W₈ ×ˢ 𝕍) (Prod.fst ∘ g) ∧
      Cap.DefGraph A.S (W₈ ×ˢ 𝕍) (singletonCoord ∘ Prod.snd ∘ g) ∧
      (∀ ε : ℝ, 0 < ε → ∃ V ∈ A.family, ∀ x ∈ W₈, ∀ v ∈ 𝕍, x ∈ V → |(g (x,v)).2 - v| ≤ ε) ∧
      ∀ x ∈ W₈, ∀ v ∈ 𝕍, A.ζ (g (x,v)) = (x,v * A.a x) ∧
        ∀ z : Point A.k, ‖z‖ = 1 → A.θ ((g (x,v)).1,(g (x,v)).2 • z) = (x,(v * A.a x) • z) := by
  classical
  obtain ⟨O,hO,ht⟩ := independent_local A ha h₆ one_pos
  let W₈ := interior (O ∩ W₇)
  have h₈ : W₈ ∈ A.family := A.complete_family.interior_mem (A.complete_family.inter_mem hO h₇)
  have h (p : Point A.m × ℝ) (hp : p ∈ W₈ ×ˢ 𝕍) :
      ∃ z ∈ (A.W ∩ W₆) ×ˢ 𝔸, A.ζ z = (p.1,p.2 * A.a p.1) := by
    obtain ⟨z,hz,he,_⟩ := ht p.1 (interior_subset hp.1).1 p.2 hp.2
    exact ⟨z,hz,he⟩
  choose! g hm hg using h
  have hd := independent_graph A hk h₈ (g := g)
    (fun _ hp ↦ ⟨(hm _ hp).1.1,(hm _ hp).2⟩) hg
  obtain ⟨hbase,hrad⟩ := independent_parts A hd
  refine ⟨W₈,h₈,isOpen_interior,interior_subset.trans inter_subset_right,g,
    fun _ hp ↦ ⟨(hm _ hp).1.2,(hm _ hp).2⟩,hd,hbase,hrad,?_,?_⟩
  · intro ε hε
    obtain ⟨V,hV,hv⟩ := independent_local A ha h₆ hε
    refine ⟨V,hV,?_⟩
    intro x hx v h' hxV
    obtain ⟨z,hz,he,hclose⟩ := hv x hxV v h'
    have hsub : (A.W ∩ W₆) ×ˢ 𝔸 ⊆ A.W ×ˢ A.I := by
      rw [A.interval,hk]
      exact Set.prod_mono inter_subset_left (Icc_subset_Ioo (by norm_num) (by norm_num))
    have hp : (x,v) ∈ W₈ ×ˢ 𝕍 := ⟨hx,h'⟩
    have heq := radial_inj A (hsub (hm _ hp)) (hsub hz) ((hg _ hp).trans he.symm)
    rw [heq]
    exact hclose
  · intro x hx v hv
    have hp : (x,v) ∈ W₈ ×ˢ 𝕍 := ⟨hx,hv⟩
    exact ⟨hg _ hp,independent_axis A ha (hm _ hp).1.1 (hm _ hp).2 (hg _ hp)⟩

#print axioms independent

end DefinableGradient.Polar.Exclusion
