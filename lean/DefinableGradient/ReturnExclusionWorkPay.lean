module

public import DefinableGradient.ReturnExclusionWorkGradient

/-! # The packed observation estimate on the product cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

variable (D : DiskVisits) {W : Set (Point D.m)} {q : ℕ+} {Z : Point D.m → Point q}
    {O : Set (Point (D.m + 1))} {L : Point (D.m + 1) → Mat (D.m + 1)} {κ : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-pay). Transfer the lift
estimate to the exact cylinder and scalar product used in Lemma 6.5. -/
theorem work_pay (hW : W ∈ D.family) (hO : O ⊆ Lift.cylinder W (Ioi 0))
    (ho : IsOpen O)
    (hpay :
      let u := Lift.Annulus.quotient D.a
      ∀ y ∈ O ∩ u ⁻¹' Icc (3 / 5) (9 / 10), ∀ v : Point (D.m + 1),
        ‖toEuclideanLin (L y) v‖ ≤ κ * Lift.last y *
          (‖fderiv ℝ Z (Lift.base y) (Lift.base v)‖ + |fderiv ℝ u y v|)) :
    let u := fun x : Point D.m × ℝ ↦ (D.a x.1)⁻¹ * x.2
    ∀ y ∈ (@Cap.pair D.m ⁻¹' O) ∩ u ⁻¹' Icc (3 / 5) (9 / 10),
      ∀ v : Point D.m × ℝ, ‖toEuclideanLin ((L ∘ Cap.pair) y) (Cap.pair v)‖ ≤
        κ * y.2 * (‖fderiv ℝ Z y.1 v.1‖ + |fderiv ℝ u y v|) := by
  let r := Lift.Annulus.quotient D.a
  have hs : MapsTo Lift.base O D.U := fun _ hy ↦ hW.1 (hO hy).1
  have hc : ContDiffOn ℝ 1 (D.a ∘ Lift.base) O :=
    (D.width.1.of_le (by norm_num)).comp (unpack D.m 1).contDiff.fst.contDiffOn hs
  have hr : ContDiffOn ℝ 1 r O :=
    (hc.inv (fun _ hy ↦ (D.width.2.1 _ (hs hy)).ne')).mul
      (EuclideanSpace.proj (Fin.last D.m) : Point (D.m + 1) →L[ℝ] ℝ).contDiff.contDiffOn
  intro u
  have hpr (z : Point D.m × ℝ) :
      Lift.base (Cap.pair z) = z.1 ∧ Lift.last (Cap.pair z) = z.2 :=
    Lift.Annulus.projections _ _
  have he : u = r ∘ Cap.pair := by
    ext z
    simp only [u,r,Function.comp_apply,Lift.Annulus.quotient,(hpr z).1,(hpr z).2]
  intro y hy v
  have hd : DifferentiableAt ℝ r (Cap.pair y) :=
    (hr.contDiffAt (ho.mem_nhds hy.1)).differentiableAt one_ne_zero
  have h := hpay (Cap.pair y) ⟨hy.1,show r (Cap.pair y) ∈ Icc (3 / 5) (9 / 10) from
    by change (r ∘ Cap.pair) y ∈ _; rw [← he]; exact hy.2⟩ (Cap.pair v)
  rw [(hpr y).2,(hpr y).1,(hpr v).1] at h
  rw [he,work_fderiv hd]
  exact h

#print axioms work_pay


end DefinableGradient.Polar.Exclusion
