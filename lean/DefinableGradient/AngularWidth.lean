module

public import DefinableGradient.FiberDifferentiation
public import DefinableGradient.QuadraticSecondSelection

/-! # Definable choice of the width of a surviving angular parameter fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Generic Cover

/-- Lemma 2.56 (nri:s2:angular). Choose a radius below R
on each vertical strip, then restrict the choice to its open regular locus. -/
theorem angular_width {S : OMinimal} {A : Set (Point 1)} {O : Set (Point 2)} {R : ℝ}
    (hR : 0 < R) (ha : IsOpen A) (hd : S.DefSet A) (hdO : S.DefSet O)
    (hstrip : ∀ x ∈ A, ∃ b > (0 : ℝ), ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ O) :
    ∃ V, Good S A V ∧ ∃ width : Point 1 → ℝ, S.DefScalar V width ∧ ContinuousOn width V ∧
      ∀ x ∈ V, width x ∈ Ioo 0 R ∧ ∀ s ∈ Ioo 0 (width x), concatenate x (singletonCoord s) ∈ O := by
  let P := fun x : Point 1 ↦ {w : Point 1 | w 0 ∈ Ioo 0 R ∧
    ∀ s ∈ Ioo (0 : ℝ) (w 0), concatenate x (singletonCoord s) ∈ O}
  have hP : Fibers S P := by
    let r := second 1 1 0
    let s := second 2 1 0
    let x := first 1 1
    refine Test.conj (((Formula.const 0).lt r S).conj (r.lt (Formula.const R) S)) ?_
    apply all_reals (by decide : 0 < 2)
    exact both (((Formula.const 0).lt s S).conj (s.lt (r.lift 1) S))
      (((x.lift 1).cat s.single).mem (by decide) (by decide) hdO)
  obtain ⟨f,hf,hsel⟩ := hP.choice one_pos one_pos hd (fun x hx ↦ by
    obtain ⟨b,hb,hs⟩ := hstrip x hx
    let c := min (R / 2) b
    have hc : c ∈ Ioo 0 R := ⟨lt_min (half_pos hR) hb,(min_le_left _ _).trans_lt (half_lt_self hR)⟩
    exact ⟨singletonCoord c,hc,fun s ht ↦ hs s ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩⟩)
  obtain ⟨V,hV,hc⟩ := Unary.regular_base_map one_pos ha hd hf
  have hfv := S.defMap_subset one_pos one_pos hf hV.defSet hV.sub
  exact ⟨V,hV,fun x ↦ f x 0,NormalChart.RankAux.coord_def one_pos one_pos hfv 0,
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn hc.continuousOn,
    fun x hx ↦ hsel x (hV.sub hx)⟩

/-- Lemma 2.56 (nri:s2:angular), identification of the ordinary base
derivative with the derivative in the Euclidean point coordinate. -/
theorem unary_base_deriv {k : ℕ} {f : Point 1 → Point k} {x : Point 1}
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t ↦ f (singletonCoord t)) (x 0) = fderiv ℝ f x (singletonCoord 1) := by
  have hx : singletonCoord (x 0) = x := by ext i; rw [Fin.fin_one_eq_zero i]; rfl
  have hv : HasDerivAt singletonCoord (singletonCoord 1) (x 0) :=
    scalarIsometry.toContinuousLinearMap.hasFDerivAt.hasDerivAt
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (x 0) hv hx.symm).deriv

#print axioms angular_width
#print axioms unary_base_deriv
end DefinableGradient.Barrier
