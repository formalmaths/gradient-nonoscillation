module

public import DefinableGradient.GraphStatements
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Coordinate dimension from an immersed piece -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology Module
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), projection to selected coordinates as a linear map. -/
def select {n m : ℕ} (i : Fin m ↪ Fin n) : Point n →L[ℝ] Point m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ toLp 2 (fun a ↦ x (i a))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

#print axioms select

/-- Lemma 2.37 (pre:cover), a full column rank map has an invertible square
coordinate minor. Restrict the coordinate forms and extract a dual basis. -/
theorem coordinate_minor {n m : ℕ} (L : Point m →L[ℝ] Point n) (hi : Function.Injective L) :
    ∃ i : Fin m ↪ Fin n, Function.Bijective ((select i).comp L) := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let rows := L.toLinearMap.dualMap ∘ e.dualBasis
  have hspan : Submodule.span ℝ (range rows) = ⊤ := by
    have hsurj := LinearMap.dualMap_surjective_of_injective (f := L.toLinearMap) hi
    unfold rows
    rw [range_comp, ← Submodule.map_span,
      e.dualBasis.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact hsurj
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ rows
  let := Fintype.ofInjective a ha
  let b := Basis.mk hli (hsp.trans hspan).ge
  have hcard : Fintype.card κ = m := by
    rw [← finrank_eq_card_basis b,
      finrank_eq_card_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.dualBasis,
      Fintype.card_fin]
  let p := Fintype.equivFinOfCardEq hcard
  let i : Fin m ↪ Fin n := ⟨a ∘ p.symm, ha.comp p.symm.injective⟩
  have hinj : Function.Injective ((select i).comp L) := by
    intro x y hxy
    have he : Dual.eval ℝ (Point m) x = Dual.eval ℝ (Point m) y := by
      apply b.ext
      intro t
      have ht : b t = rows (a t) := Basis.mk_apply _ _ _
      rw [ht]
      change L.toLinearMap.dualMap (e.dualBasis (a t)) x =
        L.toLinearMap.dualMap (e.dualBasis (a t)) y
      rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply, Basis.dualBasis_apply,
        Basis.dualBasis_apply]
      have he' : L x (a (p.symm (p t))) = L y (a (p.symm (p t))) :=
        congrArg (fun v : Point m ↦ v (p t)) hxy
      rw [p.symm_apply_apply] at he'
      exact he'
    ext u
    exact congrArg (fun v : Dual ℝ (Dual ℝ (Point m)) ↦ v (EuclideanSpace.projₗ u)) he
  exact ⟨i, hinj, LinearMap.surjective_of_injective (f := ((select i).comp L).toLinearMap) hinj⟩

#print axioms coordinate_minor

/-- Lemma 2.37 (pre:cover), an immersion supplies an open subset of
a coordinate projection. A single full-rank differential suffices. -/
theorem projected_neighborhood {n m : ℕ} {E : Set (Point n)} {V : Set (Point m)}
    {x : Point m} (hx : V ∈ 𝓝 x) {f : Point m → Point n} (hf : ContDiffAt ℝ 1 f x)
    (ht : MapsTo f V E) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ i : Fin m ↪ Fin n, select i '' E ∈ 𝓝 (select i (f x)) := by
  obtain ⟨i, hminor⟩ := coordinate_minor _ hi
  have hdf := hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hminor' := (select i).hasStrictFDerivAt.comp x hdf
  have hmap := hminor'.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hminor.2)
  refine ⟨i, ?_⟩
  rw [← hmap]
  apply mem_of_superset (image_mem_map hx)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨f y, ht hy, rfl⟩

#print axioms projected_neighborhood

/-- Lemma 2.37 (pre:cover), the dimension estimate at eq:graph-pieces.
A nonempty immersed open m-dimensional parameter domain forces the
coordinate-projection dimension of its ambient set to be at least m. -/
theorem parametrized_dimension {n m : ℕ} {E : Set (Point n)} {V : Set (Point m)}
    (ho : IsOpen V) (hv : V.Nonempty) {f : Point m → Point n}
    (hf : ContDiffOn ℝ 1 f V) (ht : MapsTo f V E)
    (hi : ∀ x ∈ V, Function.Injective (fderiv ℝ f x)) : (m : EReal) ≤ dimension E := by
  obtain ⟨x, hx⟩ := hv
  have hV := ho.mem_nhds hx
  obtain ⟨i, h⟩ := projected_neighborhood hV (hf.contDiffAt hV) ht (hi x hx)
  exact le_sSup ⟨m, i, rfl, select i (f x), mem_interior_iff_mem_nhds.mpr h⟩

#print axioms parametrized_dimension

end DefinableGradient.Cover

