module

public import DefinableGradient.FrameRootSmooth
public import DefinableGradient.FrameUniform

/-! # Openness on the real symmetric subspace -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

/-- Lemma 2.46 (nri:s2:frame). Joint continuity of the
quadratic form whose strict positivity defines the cone. -/
theorem quadratic_continuous (a : ℕ) :
    Continuous (fun w : Mat a × Point a ↦ ⟪w.2, toEuclideanLin w.1 w.2⟫) := by
  have hlin : Continuous (fun w : Mat a × Point a ↦ toEuclideanLin w.1 w.2) := by
    simp_rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.continuous_uncurry_toEuclideanCLM (𝕜 := ℝ) (n := Fin a)
  exact continuous_snd.inner hlin

#print axioms quadratic_continuous

/-- Lemma 2.46 (nri:s2:frame). The positive definite cone is open
in the real symmetric subspace. Use compactness of the unit sphere
and test the resulting inequalities on an orthonormal eigenbasis. -/
theorem symmetric_cone_open {a : ℕ} {H : Type} [TopologicalSpace H] (M : H → Mat a)
    (hM : Continuous M) (hH : ∀ A, (M A).IsHermitian) :
    IsOpen {A | (M A).PosDef} := by
  let Q : H × Point a → ℝ := (fun w : Mat a × Point a ↦ ⟪w.2, toEuclideanLin w.1 w.2⟫) ∘
    fun w ↦ (M w.1,w.2)
  have hp : Continuous (fun w : H × Point a ↦ ((M w.1),w.2)) :=
      (hM.comp continuous_fst).prodMk continuous_snd
  have hQ := (quadratic_continuous a).comp hp
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro A ha
  change (M A).PosDef at ha
  have hp : {A} ×ˢ Metric.sphere (0 : Point a) 1 ⊆ Q ⁻¹' Ioi 0 := by
    rintro ⟨B,v⟩ ⟨he,hv⟩
    change B = A at he
    subst A
    have hn : ‖v‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
    have hne : v.ofLp ≠ 0 := by
      intro h
      have heq : v = 0 := congrArg (WithLp.toLp 2) h
      simp [heq] at hn
    simp only [mem_preimage,mem_Ioi,Q,Function.comp_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact ha.dotProduct_mulVec_pos hne
  obtain ⟨U,V,hu,_,hA,hV,hpos⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_Ioi.preimage hQ) hp
  refine ⟨U,?_,hu,hA (mem_singleton _)⟩
  intro B hb
  have hsym : (M B).IsHermitian := hH B
  apply hsym.posDef_iff_eigenvalues_pos.mpr
  intro i
  let v := hsym.eigenvectorBasis i
  have hn : ‖v‖ = 1 := hsym.eigenvectorBasis.orthonormal.1 i
  have hv : v ∈ V := hV (by simpa only [Metric.mem_sphere,dist_zero_right] using hn)
  have he : toEuclideanLin (M B) v = hsym.eigenvalues i • v :=
    congrArg (WithLp.toLp 2) (hsym.mulVec_eigenvectorBasis i)
  have h := hpos (mk_mem_prod hb hv)
  simp only [mem_preimage,mem_Ioi,Function.comp_apply] at h
  rwa [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at h

#print axioms symmetric_cone_open

end DefinableGradient.NormalChart
