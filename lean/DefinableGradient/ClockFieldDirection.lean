module

public import DefinableGradient.AmbientMetric
public import DefinableGradient.ClockFieldChart

/-! # Corollary 8.2 (nri:clocks), the normalized direction on each punctured chart -/

@[expose] public section
noncomputable section
open Set Matrix Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Formula Minimum OMinimal NormalChart FrameCalc

variable (C : Clock) {z : ℝ}
local notation "W" => chartDomain C.n (C.v z)
local notation "V" => chartV C.U (C.p z) (C.v z) (C.ε z)
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)
local notation "φ" => phi (C.v z)
local notation "Q" => chartQ (C.v z)
local notation "j" => (fun w : Point C.n ↦ C.p z + phi (C.v z) w)

/-- Corollary 8.2 (nri:clocks), eq:obs-direction. Inverting the
trace normalization multiplies the inverse by the positive trace. -/
theorem normalized_inv {n : ℕ} (A : Mat n) (hp : A.PosDef) (ht : 0 < A.trace) :
    (A.trace⁻¹ • A)⁻¹ = A.trace • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')]

#print axioms normalized_inv

/-- Corollary 8.2(iii) (nri:clocks), eq:obs-direction.
Invert eq:obs-metric, conjugate by Q, and act on the gradient. -/
theorem field_identity (hz : z ∈ C.Z) {w : Point C.n} (hw : w ∈ V \ {0}) :
    C.Y (j w) = -(C.N z w).trace •
      Matrix.toEuclideanLin (Q w * (C.N z w)⁻¹ * Q w) (gradient C.F (j w)) := by
  let G := C.M (j w)
  let N := C.N z w
  let A := Q w
  have hG : G.PosDef := (C.hM.2 _ hw.1.2).2
  have hN : N.PosDef := ((C.charts z hz).2.2.1 _ hw.1.1.2).2
  have hs : A * A = 1 := ((field_chart C hz).2.2.2 _ hw.1.1.1).2.2
  have hi : A⁻¹ = A := Matrix.inv_eq_right_inv hs
  have h : (N.trace⁻¹ • N)⁻¹ = (A * (G.trace⁻¹ • G) * A)⁻¹ :=
    congrArg Inv.inv (C.normalize z hz w hw)
  rw [normalized_inv N hN hN.trace_pos, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hi,
    normalized_inv G hG hG.trace_pos, ← Matrix.mul_assoc] at h
  have heq : G.trace • G⁻¹ = N.trace • (A * N⁻¹ * A) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hs, one_mul, Matrix.mul_assoc, hs, mul_one]
  have hact := congrArg (fun B : Mat C.n ↦ Matrix.toEuclideanLin B (gradient C.F (j w))) heq
  simp only [map_smul, LinearMap.smul_apply] at hact
  rw [(C.fields.2.2 _ hw.1.2).2, (C.fields.2.2 _ hw.1.2).1, metricGradient, smul_neg, neg_smul]
  exact congrArg Neg.neg hact

#print axioms field_identity

/-- Corollary 8.2(iii) (nri:clocks). The factor
multiplying ∇F in eq:obs-direction is definable throughout V. -/
theorem field_matrix (hz : z ∈ C.Z) :
    MDef C.S V (fun w ↦ -(C.N z w).trace • (Q w * (C.N z w)⁻¹ * Q w)) := by
  have hV := (field_domain C hz).2.1
  have hn := C.n.pos
  have hsq := Nat.mul_pos hn hn
  have hN : MDef C.S V (C.N z) :=
    C.S.defMap_subset hn hsq (C.charts z hz).2.1 hV (fun _ h ↦ h.1.2)
  have hQ : MDef C.S V Q :=
    C.S.defMap_subset hn hsq (field_chart C hz).2.1 hV (fun _ h ↦ h.1.1)
  have hI := hN.inv hn hn (fun w hw ↦ ((C.charts z hz).2.2.1 _ hw.1.2).2.det_pos.ne')
  have hA := ((hQ.mul hI hn hn hn hn).mul hQ hn hn hn hn)
  apply hN.combine hA hn hsq hsq (fun A B ↦ -A.trace • B)
  intro k X Y hx hy i l
  have ht : Term (fun t ↦ (X t).trace) :=
    Term.sum (p := fun i t ↦ X t i i) (fun i ↦ hx i i)
  simpa only [zero_sub, Matrix.smul_apply, smul_eq_mul] using
    ((Formula.const 0).sub ht).mul (hy i l)

#print axioms field_matrix

end DefinableGradient.Observations.Clock
