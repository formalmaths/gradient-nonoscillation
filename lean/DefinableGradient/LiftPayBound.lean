module

public import DefinableGradient.LiftPayIdentity

/-! # The full norm bound for the sampled lift -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {π : Fin (C.m + 1) → Fin C.q} {υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)}
    {w : Point C.m → Point (C.m + 1)}
open Bands
open Rows

/-- Lemma 4.11 (nri:pk:lift, eq:lift-paid). The exact norm of the lifted
matrix on v, followed by the sharp packet estimate and the bound with κ. -/
theorem paid (hU : U ∈ C.family) (ho : IsOpen U)
    (hw : ∀ j, C.S.DefMap U (υ j) ∧ ContDiffOn ℝ 1 (υ j) U ∧ MapsTo (υ j) U C.O)
    (hy : y ∈ C.annulus) (hb : base y ∈ U)
    (hr : ∀ j, toLp 2 (Y j) = weighted C (base y) (π j) (υ j (base y)))
    {A : Mat (C.m + 1)} (hg : Aᵀ * A = Yᵀ * Y) (v : Point (C.m + 1)) :
    let M := ‖fderiv ℝ (packet C π υ) (base y) (base v)‖ + |fderiv ℝ C.u y v|
    ‖toEuclideanLin (A * C.proj y) v‖ = ‖toEuclideanLin Y (toEuclideanLin (C.proj y) v)‖ ∧
    ‖toEuclideanLin (A * C.proj y) v‖ ≤ 2 * Real.sqrt (C.m + 1 : ℝ) * Lift.last y * M ∧
    ‖toEuclideanLin (A * C.proj y) v‖ ≤ C.κ * Lift.last y * M := by
  intro M
  have hs : 0 < Lift.last y := (annular C hy).2.1.2
  have hp : 0 ≤ M := by unfold M; positivity
  rw [Rotation.act_mul,gram_norm hg]
  have h : ‖toEuclideanLin Y (toEuclideanLin (C.proj y) v)‖ ≤
      2 * Real.sqrt (C.m + 1 : ℝ) * Lift.last y * M := by
    rw [show 2 * Real.sqrt (C.m + 1 : ℝ) * Lift.last y * M =
      Real.sqrt (↑(C.m + 1 : ℕ)) * (2 * Lift.last y * M) by push_cast; ring]
    apply FrameWeighted.column_bound _ (by positivity)
    intro j
    have hn := ho.mem_nhds hb
    have hd := ((packet_contDiff C hU hw π).contDiffAt hn).differentiableAt one_ne_zero
    have he := packet_controls C hd (base v) j
    obtain ⟨_,ht,hz⟩ := packet_smooth C hU (hw j).2.1 (hw j).2.2 (π j)
    have hrow := pay_row C hy (((hw j).2.1.contDiffAt hn).differentiableAt one_ne_zero)
      ((hw j).2.2 hb) ((ht.contDiffAt hn).differentiableAt one_ne_zero) hz v (π j) he.1 he.2
    rw [← hr j] at hrow
    simp only [PiLp.inner_apply,Real.inner_apply] at hrow
    exact hrow
  refine ⟨rfl,h,h.trans ?_⟩
  unfold DataLift.κ
  gcongr
  norm_num

#print axioms paid

end DefinableGradient.Lift.Sample
