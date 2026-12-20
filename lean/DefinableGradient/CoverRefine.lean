module

public import DefinableGradient.CoverProjection
public import DefinableGradient.CoverSectionRotation
public import DefinableGradient.GraphLift

/-! # Refining a cover using a second rotated projection -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

variable {S : OMinimal} {n m j : ℕ} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), a coordinate projection cannot increase
dimension. Compose the witnessing finite index embeddings. -/
theorem dimension_select (i : Fin m ↪ Fin n) :
    dimension (select i '' E) ≤ dimension E := by
  apply sSup_le
  rintro _ ⟨k, a, rfl, h⟩
  rw [image_image] at h
  exact le_sSup ⟨k, a.trans i, rfl, h⟩

/-- Lemma 2.37 (pre:cover), lower-dimensional definable sets have
empty interior in every larger projected dimension, also after rotation. -/
theorem projected_empty (hd : S.DefSet E) (R : Point n ≃ₗᵢ[ℝ] Point n)
    (i : Fin m ↪ Fin n) (hj : j < m) (he : dimension E ≤ (j : EReal)) :
    interior (select i '' (R '' E)) = ∅ := by
  apply Boundary.small_interior
  exact ((dimension_select i).trans ((dimension_rotate hd R).le.trans he)).trans_lt
    (by exact_mod_cast hj)

/-- Lemma 2.37 (pre:cover), extend a rotation on the initial m coordinates by
the identity on the remaining block, without changing the ambient index type. -/
theorem lift_rotation (hm : m ≤ n) (U : Point m ≃ₗᵢ[ℝ] Point m) :
    ∃ V : Point n ≃ₗᵢ[ℝ] Point n, ∀ (x : Point n) (i : Fin m),
      V x (i.castLE hm) = U (toLp 2 (fun k : Fin m ↦ x (k.castLE hm))) i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨GraphLift.base_rotation U k, fun x i ↦
    Fin.append_left (U (fstCoord m k x)).ofLp (last m k x).ofLp i⟩

#print axioms dimension_select
#print axioms projected_empty
#print axioms lift_rotation

/-- Lemma 2.37 (pre:cover), an alternative descent in ambient dimension.
Refine a piece controlled by m rotated coordinates by a finite family of
j-coordinate pieces in its projection. The two inverse bounds multiply. -/
theorem refine_projection {S : OMinimal} {n m j : ℕ} (hj : j < m) (hm : m < n)
    {E : Set (Point n)} (hd : S.DefSet E) {R : Point n ≃ₗᵢ[ℝ] Point n} {C : ℝ}
    (hC : 0 ≤ C) (hl : ∀ x ∈ E, ∀ y ∈ E,
      ‖x - y‖ ≤ C * ‖toLp 2 (fun i : Fin m ↦ (R (x - y)) (i.castLE hm.le))‖)
    (he : dimension E ≤ (j : EReal))
    (hsmall : ∀ T : Set (Point m), S.DefSet T → dimension T ≤ (j : EReal) →
      ProjectionPieces S hj T) : ProjectionPieces S (hj.trans hm) E := by
  let i : Fin m ↪ Fin n := ⟨Fin.castLE hm.le, Fin.castLE_injective hm.le⟩
  let π := select i ∘ R
  have hE : π '' E = select i '' (R '' E) := by rw [image_image]; rfl
  have hd' : S.DefSet (π '' E) := by
    rw [hE]
    exact Boundary.coord_def S (rotate_defSet hd R) i
  have he' : dimension (π '' E) ≤ (j : EReal) := by
    rw [hE]
    exact (dimension_select i).trans ((dimension_rotate hd R).le.trans he)
  obtain ⟨P, hp, hc, hw⟩ := hsmall _ hd' he'
  let A := fun W ↦ E ∩ π ⁻¹' W
  refine ⟨A '' P, hp.image A, ?_, ?_⟩
  · intro t ht
    obtain ⟨W, hW, htw⟩ := hc _ (mem_image_of_mem π ht)
    exact ⟨A W, mem_image_of_mem A hW, ht, htw⟩
  rintro _ ⟨W, hW, rfl⟩
  obtain ⟨hW', U, L, hL, hW''⟩ := hw W hW
  obtain ⟨V, hV⟩ := lift_rotation hm.le U
  have hπ : Tuple π := fun a ↦ ((Formula.identity n).rotate R) (i a)
  have h₁ : 0 < m := Nat.zero_lt_of_lt hj
  have h₂ : 0 < n := h₁.trans hm
  refine ⟨(show Test S (fun z ↦ z ∈ E) from hd).conj (hπ.mem h₂ h₁ hW'),
    R.trans V, C * L, mul_nonneg hC hL, ?_⟩
  intro x hx y hy
  have heq : π x - π y = select i (R (x - y)) := by
    rw [map_sub, map_sub]
    rfl
  have heq' : (fun a : Fin j ↦ U (π x - π y) (a.castLE hj.le)) =
      (fun a : Fin j ↦ (R.trans V) (x - y) (a.castLE (hj.trans hm).le)) := by
    funext a
    rw [heq]
    exact (hV (R (x - y)) (a.castLE hj.le)).symm
  have hs := hW'' (π x) hx.2 (π y) hy.2
  rw [heq', heq] at hs
  rw [mul_assoc]
  exact (hl x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_left hs hC)

#print axioms refine_projection

end DefinableGradient.Cover

