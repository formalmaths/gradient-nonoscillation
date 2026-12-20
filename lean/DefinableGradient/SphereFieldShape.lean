module

public import DefinableGradient.SphereFieldPull
public import DefinableGradient.SphereFieldProjection

/-! # Freezing at the polar displacement -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-shape). Apply the
freezing estimate of Lemma 3.11 to the inverse velocity, with
normal displacement sz and projected velocity sZ. -/
theorem shape :
    ∃ θ : ℝ, 1 ≤ θ ∧ ∀ p ∈ sphere C,
      let b := fstCoord C.m 1 p.1
      let s := p.1 (Fin.last C.m)
      ‖C.P b‖ ≤ C.ε / 2 → alpha C p.1 ≤ 1 → (0 < C.m → θ * s ≤ ‖b‖) →
      ‖drift C L p‖ ≤ θ*s*(‖fderiv ℝ C.N b (L.b p)‖ + s*‖fderiv ℝ C.N b‖*‖L.Z p‖) +
        θ*s*‖p.1‖ ^ ((C.β : ℝ)-1) * (‖L.b p‖ + ‖L.v p‖) := by
  classical
  let π := fun v : Point C.k ↦ if v = 0 then (0 : Mat C.k)
    else 1 - ‖v‖ ^ (-2 : ℝ) • vecMulVec v.ofLp v.ofLp
  obtain ⟨θ,hθ,h⟩ := (freezing_original C.toNormal (C.smoothM.of_le (by norm_num))
    (point_position C) π (by simp [π]) (fun _ hn ↦ ite_eq_right hn)).2.2
  refine ⟨θ,hθ,?_⟩
  intro p hp b s hP hα hm
  have hs : 0 < s := hp.1.1.2
  have he : ‖s • p.2‖ = s := by rw [norm_smul,hp.2,mul_one,Real.norm_of_nonneg hs.le]
  have hn := norm_pos_iff.mp (hs.trans_eq he.symm)
  have hsmall : s * ‖fderiv ℝ C.N b‖ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg p.1) ((C.β : ℝ)-1))) hs.le).trans hα
  have hB : (b,s • p.2) ∈ C.T ∩ C.Φ ⁻¹' Metric.ball 0 C.ε :=
    ⟨hp.1.2.1,C.flow.domain hp.1.2.2⟩
  have hπ : toEuclideanLin (π (s • p.2)) (L.v p) = s • L.Z p := by
    unfold π
    rw [ite_eq_right hn,at_scaled hp.2 hs,← (L.polar _ hp).2,L.radius _ hp.1.1]
  have hy : concatenate b (singletonCoord s) = p.1 := (splitHomeo C.m).apply_symm_apply _
  have hh := h b _ hB (L.b p) (L.v p) hP
    (by rw [he]; positivity) (by rw [he]; exact hsmall) (by rw [he]; exact hm)
  rw [he,hπ,hy,norm_smul,Real.norm_of_nonneg hs.le] at hh
  refine hh.trans_eq ?_
  ring

#print axioms shape

end DefinableGradient.Polar.Comparison
