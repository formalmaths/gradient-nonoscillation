module

public import DefinableGradient.KPAxes
public import DefinableGradient.CoverLocal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Uniform Lipschitz sections of immersed patches -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace DefinableGradient.KP
open Cover

/-- Lemma 2.37 (pre:cover), external decomposition. An immersed piece
admits a local graph over some coordinate projection with uniformly
bounded slope. Invert the coordinate minor locally, then use the strict
derivative of the lift to obtain a two-point estimate. -/
theorem patch_bound {m n : ℕ} (hmn : m ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : Set (Point n), Patch E m →
      ∃ (i : Fin m ↪ Fin n) (U : Set (Point m)) (g : Point m → Point n),
        U.Nonempty ∧ IsOpen U ∧ MapsTo g U E ∧ (∀ x ∈ U, select i (g x) = x) ∧
        (∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ K * ‖x - y‖) := by
  obtain ⟨C,hC,h⟩ := axes_bound hmn
  refine ⟨C + 1,add_pos hC zero_lt_one,?_⟩
  rintro E ⟨V,f,ho,⟨z,hz⟩,hf,hm,hi⟩
  let L := fderiv ℝ f z
  have hL : Function.Injective L := hi z hz
  obtain ⟨i,hbound⟩ := h L hL
  have hinj : Function.Injective ((select i).comp L) := by
    intro x y hxy
    apply hL
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← map_sub]
    apply le_antisymm _ (norm_nonneg _)
    refine (hbound _).trans ?_
    change select i (L x) = select i (L y) at hxy
    rw [map_sub, map_sub, hxy, sub_self, norm_zero, mul_zero]
  let e := (LinearEquiv.ofInjectiveOfFinrankEq
    ((select i).comp L).toLinearMap hinj rfl).toContinuousLinearEquiv
  let F := select i ∘ f
  have hdf : HasStrictFDerivAt f L z :=
    (hf.contDiffAt (ho.mem_nhds hz)).hasStrictFDerivAt_fderiv one_ne_zero
  have hd : HasStrictFDerivAt F e.toContinuousLinearMap z :=
    (select i).hasStrictFDerivAt.comp z hdf
  let ψ := hd.localInverse F e z
  let g := f ∘ ψ
  let A := L.comp e.symm.toContinuousLinearMap
  have hder : HasStrictFDerivAt g A (F z) := by
    have ht : HasStrictFDerivAt f L (ψ (F z)) := by
      rw [show ψ (F z) = z from hd.localInverse_apply_image]
      exact hdf
    exact ht.comp (F z) hd.to_localInverse
  have hb : ‖A‖ ≤ C := by
    apply A.opNorm_le_bound hC.le
    intro v
    have hv : select i (L (e.symm v)) = v := e.apply_symm_apply v
    exact (hbound (e.symm v)).trans (by rw [hv])
  let K : ℝ≥0 := ⟨C + 1, (add_pos hC zero_lt_one).le⟩
  obtain ⟨W,hw,hwg⟩ := hder.exists_lipschitzOnWith_of_nnNorm_lt K
    (show ‖A‖ < C + 1 from hb.trans_lt (lt_add_one _))
  have ht : ∀ᶠ x in 𝓝 (F z), x ∈ W ∧ ψ x ∈ V ∧ F (ψ x) = x :=
    by
      filter_upwards [hw,hd.localInverse_tendsto (ho.mem_nhds hz),hd.eventually_right_inverse]
        with x hx hx' he
      exact ⟨hx,hx',he⟩
  obtain ⟨U,hu,hou,hzu⟩ := mem_nhds_iff.mp ht
  refine ⟨i,U,g,⟨_,hzu⟩,hou,fun _ hx ↦ hm (hu hx).2.1,fun _ hx ↦ (hu hx).2.2,?_⟩
  intro x hx y hy
  exact lipschitzOnWith_iff_norm_sub_le.mp hwg (hu hx).1 (hu hy).1

#check @patch_bound
#print axioms patch_bound

end DefinableGradient.KP
