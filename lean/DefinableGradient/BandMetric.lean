module

public import DefinableGradient.Bands
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Continuity of the metric and the finite cost on a band

Lemma 5.6 (lem:cap-limits). We derive the continuity needed from Settings
2.50 and 4.6 directly, using the graph expression for the base chart.
-/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient
namespace Bands
open NormalChart Polar

/-- Lemma 5.6 (lem:cap-limits). Passing to the Jacobian in Euclidean coordinates
is continuous, including when the base has dimension zero. -/
theorem jacobian_continuous {m k : ℕ} :
    Continuous (fun A : Point m →L[ℝ] Point k ↦
      (Matrix.toEuclideanLin.symm A.toLinearMap : Matrix (Fin k) (Fin m) ℝ)) := by
  let f : (Point m →L[ℝ] Point k) →ₗ[ℝ] Matrix (Fin k) (Fin m) ℝ :=
    Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  exact f.continuous_of_finiteDimensional

/-- Lemma 5.6 (lem:cap-limits). The action of a rectangular matrix on a vector
is jointly continuous. -/
theorem matrix_action_continuous {m k : ℕ} :
    Continuous (fun z : Matrix (Fin k) (Fin m) ℝ × Point m ↦
      Matrix.toEuclideanLin z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
  exact continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-- Lemma 5.6 (lem:cap-limits). Continuity of the base metric in Setting 2.50. -/
theorem graph_metric_continuous (C : Normal) : ContinuousOn C.g C.U := by
  have hP : ContDiffOn ℝ 2 C.P C.U := by
    refine ContDiffOn.congr (f := fun x ↦ concatenate x (C.h x)) ?_
      (fun x hx ↦ C.position.2 x hx)
    apply (contDiffOn_piLp 2).mpr
    intro i
    cases i using Fin.addCases with
    | left j =>
      simp only [concatenate, ofLp_toLp, Fin.append_left]
      exact contDiffOn_piLp_apply 2
    | right j =>
      simp only [concatenate, ofLp_toLp, Fin.append_right]
      exact (contDiffOn_piLp 2).mp C.graph.1 j
  have hJ : ContinuousOn (jacobian C.P) C.U :=
    jacobian_continuous.comp_continuousOn
      (hP.continuousOn_fderiv_of_isOpen C.base.1 (by norm_num))
  have hM := C.flow.continuousM.comp hP.continuousOn C.position.1
  refine ContinuousOn.congr (f := fun x ↦
    (jacobian C.P x).transpose * C.M (C.P x) * jacobian C.P x) ?_
    (fun x hx ↦ C.metric x hx)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (hJ.domRestrict.matrix_transpose.matrix_mul hM.domRestrict).matrix_mul hJ.domRestrict

#print axioms jacobian_continuous
#print axioms matrix_action_continuous
#print axioms graph_metric_continuous


/-- Lemma 5.6 (lem:cap-limits). The polar metric is continuous in the band
base and the radial coordinate is continuous and strictly positive there. -/
theorem band_metric (B : Band) :
    ContinuousOn B.L.gbar B.O ∧ ContinuousOn B.L.a B.O ∧ (∀ y ∈ B.O, 0 < B.L.a y) := by
  have hO : B.O ⊆ B.C.polarDomain := B.base.1.1
  refine ⟨?_, ?_, ?_⟩
  · have hpr : Continuous (OMinimal.fstCoord B.C.m 1) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin B.C.m ↦ ℝ)).comp
      exact continuous_pi (fun i ↦ PiLp.continuous_apply _ _ (i.castAdd 1))
    have hg : Continuous (fun y : B.O ↦ B.C.g (OMinimal.fstCoord B.C.m 1 y)) :=
      ((graph_metric_continuous B.C.toNormal).comp hpr.continuousOn
        (fun _ hy ↦ (hO hy).1)).domRestrict
    have hact (v : Point (B.C.m + 1)) :
        Continuous (fun y : B.O ↦ Matrix.toEuclideanLin (B.L.gbar y) v) := by
      let w := OMinimal.fstCoord B.C.m 1 v
      let s := v (Fin.last B.C.m)
      have hv : concatenate w (singletonCoord s) = v := by
        ext i
        cases i using Fin.addCases with
        | left j => exact Fin.append_left _ _ j
        | right j =>
          rw [Fin.fin_one_eq_zero j]
          exact Fin.append_right _ _ _
      have eqv : (fun y : B.O ↦ Matrix.toEuclideanLin (B.L.gbar y) v) =
          (fun y : B.O ↦ concatenate
            (Matrix.toEuclideanLin (B.C.g (OMinimal.fstCoord B.C.m 1 y)) w)
            (singletonCoord s)) := by
        funext y
        exact hv ▸ B.L.metric y (hO y.property) w s
      rw [eqv]
      have hw : Continuous (fun y : B.O ↦
          Matrix.toEuclideanLin (B.C.g (OMinimal.fstCoord B.C.m 1 y)) w) :=
        matrix_action_continuous.comp (hg.prodMk continuous_const)
      apply (PiLp.continuous_toLp 2 (fun _ : Fin (B.C.m + 1) ↦ ℝ)).comp
      apply continuous_pi
      intro i
      cases i using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact (PiLp.continuous_apply _ _ j).comp hw
      | right j =>
        simp only [Fin.append_right]
        exact continuous_const
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_matrix
    intro i j
    have hc := (PiLp.continuous_apply _ _ i).comp (hact (toLp 2 (Pi.single j 1)))
    change Continuous (fun y : B.O ↦ (B.L.gbar y).mulVec (Pi.single j 1) i) at hc
    simp only [Matrix.mulVec_single_one] at hc
    exact hc
  · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last B.C.m)).continuousOn.congr
      (fun y hy ↦ B.L.radius y (hO hy))
  · intro y hy
    rw [B.L.radius y (hO hy)]
    exact (hO hy).2

#print axioms band_metric


/-- Lemma 5.6(iii) (lem:cap-limits, eq:cap-finite). For finite limits of V and P,
the selected cost converges by the formula of Setting 5.1. -/
theorem band_cost (B : Band) {y} (hy : y ∈ B.O) {r : ℝ} {v : Point (B.C.m + 1)}
    {p : Point B.C.k}
    (hv : Tendsto B.V (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) (𝓝 v))
    (hp : Tendsto B.P (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) (𝓝 p)) :
    Tendsto B.M (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) (𝓝 (B.cost y v p)) := by
  obtain ⟨hg, ha, hpos⟩ := band_metric B
  have hfst : Tendsto Prod.fst (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) (𝓝 y) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgt := (hg.continuousAt (B.base.2.1.mem_nhds hy)).tendsto.comp hfst
  have hat := (ha.continuousAt (B.base.2.1.mem_nhds hy)).tendsto.comp hfst
  have hv' := matrix_action_continuous.continuousAt.tendsto.comp (hgt.prodMk_nhds hv)
  have ht := (hv.inner (𝕜 := ℝ) hv').add
    ((hat.zpow₀ (-2) (Or.inl (hpos y hy).ne')).mul (hp.norm.pow 2))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (B.selected t ht).2.1.symm

#print axioms band_cost

end Bands
end DefinableGradient
