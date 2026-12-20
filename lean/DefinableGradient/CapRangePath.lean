module

public import DefinableGradient.CapRangeGaps

/-! # The intermediate value argument for the component index -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels.BandCells ScalarCounts WithLp
variable (D : CapData) {O : Set (Point (D.C.m + 1))} {y : Point (D.C.m + 1)}
    {q l : ℕ} {h : Fin q → Point (D.C.m + 1) → ℝ}
    {s t : Fin l → Fin q} {σ τ : Fin l → Bool}

/-- Lemma 5.2 (lem:cap-components, it:cap-index). Continuity on the actual
interval and pointwise membership in the attained range. -/
theorem interval_data {J : Set ℝ} (hs : J ⊆ times D.C O) (hw : MapsTo D.C.ω J D.cap) :
    ContinuousOn D.C.Q J ∧ ContinuousOn D.C.energy J ∧
      ∀ u ∈ J, D.C.energy u ∈ D.energies D.cap (D.C.Q u) := by
  have hc := (Polar.Comparison.path_smooth D.C).2.2.continuousOn.mono
    (hs.trans inter_subset_left)
  have h (u) (hu : u ∈ J) := Polar.Comparison.path_values D.C D.L (hs hu).1
  refine ⟨hc.fst,?_,fun u hu ↦ ⟨_,⟨hw hu,(h u hu).1⟩,(h u hu).2.symm⟩⟩
  exact (((Polar.Comparison.potential D.C D.L).1.continuousOn.comp hc
    (fun u hu ↦ (h u hu).1.1))).congr (fun u hu ↦ (h u hu).2)

/-- Lemma 5.2 (lem:cap-components, it:cap-index). Two attained energies
in differently indexed intervals would force a missing midpoint by IVT. -/
theorem single_run (I : Fin l → Point (D.C.m + 1) → Set ℝ)
    (hu : ∀ x ∈ O, D.energies D.cap x = ⋃ i, I i x)
    (hsep : ∀ i j : Fin l, j.val = i.val + 1 →
      ∃ γ : Point (D.C.m + 1) → ℝ, ContinuousOn γ O ∧
      ∀ x ∈ O, γ x ∉ D.energies D.cap x ∧
        ∀ k r, r ∈ I k x → (k ≤ i → r < γ x) ∧ (i < k → γ x < r))
    (J : Set ℝ) (hJ : Convex ℝ J) (hs : J ⊆ times D.C O)
    (hn : J.Nonempty) (hw : MapsTo D.C.ω J D.cap) :
    ∃ i, ∀ u ∈ J, D.C.energy u ∈ I i (D.C.Q u) := by
  obtain ⟨hQ,hE,he⟩ := interval_data D hs hw
  have hq : MapsTo D.C.Q J O := fun _ h ↦ (hs h).2
  have hidx (u) (h : u ∈ J) : ∃ i, D.C.energy u ∈ I i (D.C.Q u) := by
    rw [← mem_iUnion,← hu _ (hq h)]
    exact he u h
  have hle (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (i k : Fin l)
      (hi : D.C.energy x ∈ I i (D.C.Q x)) (hk : D.C.energy y ∈ I k (D.C.Q y)) :
      ¬i < k := by
    intro hlt
    let j : Fin l := ⟨i.val+1,by omega⟩
    obtain ⟨γ,hc,hγ⟩ := hsep i j rfl
    have h₁ := ((hγ _ (hq hx)).2 _ _ hi).1 le_rfl
    have h₂ := ((hγ _ (hq hy)).2 _ _ hk).2 hlt
    let F := fun u ↦ D.C.energy u - γ (D.C.Q u)
    have hf : ContinuousOn F J := hE.sub (hc.comp hQ hq)
    have hz : (0 : ℝ) ∈ Icc (F x) (F y) :=
      ⟨sub_nonpos.mpr h₁.le,sub_nonneg.mpr h₂.le⟩
    obtain ⟨u,hu,heq⟩ := hJ.isPreconnected.intermediate_value hx hy hf hz
    exact (hγ _ (hq hu)).1 ((sub_eq_zero.mp heq) ▸ he u hu)
  obtain ⟨v,hv⟩ := hn
  obtain ⟨i,hi⟩ := hidx v hv
  refine ⟨i,?_⟩
  intro u hu'
  obtain ⟨k,hk⟩ := hidx u hu'
  have hki := le_antisymm (le_of_not_gt (hle v u hv hu' i k hi hk))
    (le_of_not_gt (hle u v hu' hv k i hk hi))
  exact hki ▸ hk

#print axioms interval_data
#print axioms single_run

end DefinableGradient.Bands.Components
