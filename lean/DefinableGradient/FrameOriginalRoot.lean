module

public import DefinableGradient.FrameOriginalCone

/-! # The positive square root via the symmetric Sylvester isomorphism -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open scoped ContDiff
/-- Lemma 2.46 (nri:s2:frame). Apply the inverse function theorem
to the symmetric matrix square. Openness of the cone ensures that
the local inverse is positive and hence is the unique positive root. -/
theorem positive_sqrt_original (a : ℕ) :
    ContDiffOn ℝ ∞ (fun A : Mat a ↦ CFC.sqrt A) {A | A.PosDef} := by
  let H := selfAdjoint.submodule ℝ (Mat a)
  let e := H.subtypeL
  obtain ⟨T,hT⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  let R := T.toContinuousLinearMap
  have hR (X : H) : R (e X) = X := LinearMap.congr_fun hT X
  have he {X : Mat a} (hX : X.IsHermitian) : e (R X) = X :=
    congrArg e (hR ⟨X,hX⟩)
  let F : H → H := fun X ↦ R (e X * e X)
  have hs (X : H) : e (F X) = e X * e X := by
    have hx : star (e X) = e X := X.property
    apply he
    change star (e X * e X) = e X * e X
    rw [star_mul,hx]
  intro A hA
  change A.PosDef at hA
  let B : H := ⟨CFC.sqrt A,(root_positive hA).1⟩
  have hb : (e B).PosDef := root_positive hA
  let L := symmetricSylvesterEquiv (e B) hb
  have hd : HasFDerivAt F (L : H →L[ℝ] H) B := by
    refine (R.hasFDerivAt.comp B ((square_hasFDerivAt (e B) hb).comp B
      e.hasFDerivAt)).congr_fderiv ?_
    exact ContinuousLinearMap.ext (fun Z ↦ hR (L Z))
  have hf : ContDiffAt ℝ ∞ F B := by
    have hx : ContDiffAt ℝ ∞ e B := e.contDiff.contDiffAt
    exact R.contDiff.contDiffAt.comp B (hx.mul hx)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hf.localInverse hd hn
  have hfB : F B = R A := congrArg R (CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg)
  have hg : ContDiffAt ℝ ∞ g (R A) := hfB ▸ hf.to_localInverse hd hn
  have hgi : ∀ᶠ X in 𝓝 (R A), F (g X) = X := by
    rw [← hfB]
    exact (hf.hasStrictFDerivAt hd hn).eventually_right_inverse
  have hgA : g (R A) = B := by
    rw [← hfB]
    exact (hf.hasStrictFDerivAt hd hn).eventually_left_inverse.self_of_nhds
  have hop := symmetric_cone_open e e.continuous fun X ↦ X.property
  have hpg : ∀ᶠ X in 𝓝 (R A), (e (g X)).PosDef :=
    hg.continuousAt.eventually (hop.eventually_mem (by rw [hgA]; exact hb))
  have hc := e.contDiff.contDiffAt.comp A (hg.comp A R.contDiff.contDiffAt)
  apply hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hA
  filter_upwards [R.continuous.continuousWithinAt.eventually (hgi.and hpg),
    self_mem_nhdsWithin] with X hX hx
  apply CFC.sqrt_unique _ hX.2.posSemidef.nonneg
  rw [← hs,hX.1,he (show X.PosDef from hx).1]

#print axioms positive_sqrt_original

/-- Lemma 2.46 (nri:s2:frame). Invert the positive root to obtain K. -/
theorem inverse_sqrt_original (a : ℕ) :
    ContDiffOn ℝ ∞ (fun A : Mat a ↦ CFC.sqrt A⁻¹) {A | A.PosDef} := by
  have hi := (inverse_matrix_smooth a).comp (positive_sqrt_original a)
    (fun A hA ↦ root_positive (show A.PosDef from hA))
  exact hi.congr fun A hA ↦ (show A.PosDef from hA).posSemidef.inv_sqrt.symm

#print axioms inverse_sqrt_original

end DefinableGradient.NormalChart
