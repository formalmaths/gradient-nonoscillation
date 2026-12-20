module

public import DefinableGradient.NoReturnChart
public import DefinableGradient.NoReturnRadius
public import DefinableGradient.RestrictedField
public import DefinableGradient.BandMetric
public import Mathlib.Topology.Instances.Matrix

/-! # The transformed vector field on the disk -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

open Matrix
variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn), the square derivative in ambient coordinates. -/
def derMatrix (z : Point (dim C.m C.k)) : Mat (dim C.m C.k) := jacobian (chartMap C) z

/-- Lemma 2.59 (nri:s2:noreturn), the chart field in nri:s2:field. -/
def field (z : Point (dim C.m C.k)) :=
  toEuclideanLin (derMatrix C z)⁻¹ (C.X (chartMap C z))

/-- Lemma 2.59 (nri:s2:noreturn), the normal row preceding nri:s2:field. -/
def row (b : Point C.m) (y : Point C.k) :=
  (C.N b)ᵀ * C.M (chartMap C (concatenate b y)) * derMatrix C (concatenate b y)

/-- Lemma 2.59 (nri:s2:noreturn). Solving the invertible chart equation
characterizes the transformed field on D. -/
theorem field_iff (z) (hz : z ∈ disk C) (w : Point (dim C.m C.k)) :
    toEuclideanLin (derMatrix C z) w = C.X (chartMap C z) ↔ w = field C z := by
  have hu : IsUnit (derMatrix C z).det := isUnit_iff_ne_zero.mpr (chart_det C z hz)
  unfold field
  constructor
  · intro h
    rw [← h,← Rotation.act_mul,nonsing_inv_mul _ hu,Rotation.act_one]
  · rintro rfl
    rw [← Rotation.act_mul,mul_nonsing_inv _ hu,Rotation.act_one]

/-- Lemma 2.59 (nri:s2:noreturn). The derivative matrix is continuous
and definable on the actual disk. -/
theorem matrix_data :
    ContinuousOn (derMatrix C) (disk C) ∧
    C.S.DefMap (disk C) (flatten ∘ derMatrix C) := by
  have h := (domain C).2.2
  have hd := (dim C.m C.k).pos
  exact ⟨Bands.jacobian_continuous.comp_continuousOn
    ((regular C).continuousOn_fderiv_of_isOpen h.1 le_rfl),
    RankAux.jacobian_def hd h.1 (restrict hd (chart C).2 h.2.1 (fun _ hz ↦ hz.1.1)) (regular C)⟩

/-- Lemma 2.59 (nri:s2:noreturn). Continuity of inverse matrices
on the locus of nonzero determinant. -/
theorem inv_cont {n d : ℕ} {D : Set (Point n)} {M : Point n → Mat d}
    (hc : ContinuousOn M D) (hd : ∀ x ∈ D, (M x).det ≠ 0) :
    ContinuousOn (fun z ↦ (M z)⁻¹) D := by
  intro z hz
  have hi : ContinuousAt Ring.inverse (M z).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hd z hz)
  exact (continuousAt_matrix_inv _ hi).comp_continuousWithinAt (hc z hz)

/-- Lemma 2.59 (nri:s2:noreturn), continuity and definability of the
transformed field. The graph tests the unique solution of the chart equation. -/
theorem field_data : ContinuousOn (field C) (disk C) ∧ C.S.DefMap (disk C) (field C) := by
  let d := (dim C.m C.k).val
  have hd : 0 < d := (dim C.m C.k).pos
  have f := C.flow
  have hΦ : MapsTo (chartMap C) (disk C) C.Ω := fun _ hz ↦ hz.2
  obtain ⟨hc,hj⟩ := matrix_data C
  constructor
  · have hi := inv_cont (f.continuousM.mono f.domain)
      (fun z hz ↦ (f.metric _ (f.domain hz)).2.det_pos.ne')
    have hg : ContinuousOn (gradient C.F) C.Ω :=
      (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp_continuousOn
        (f.regular.continuousOn_fderiv_of_isOpen f.openDomain le_rfl)
    have hx : ContinuousOn C.X C.Ω :=
      ((chartAction.continuous.comp_continuousOn hi).clm_apply hg).neg.congr f.field
    exact (chartAction.continuous.comp_continuousOn (inv_cont hc (chart_det C))).clm_apply
      (hx.comp (regular C).continuousOn hΦ)
  have hX := metric_field_def (d := dim C.m C.k) f.domain f.openDomain f.regular f.definableF
    f.metric f.definableM f.field
  have hg := RankAux.compose_def hd
    (restrict hd (chart C).2 (domain C).2.2.2.1 (fun _ hz ↦ hz.1.1)) hX hΦ
  let x := first d d
  let w := second d d
  have ht := Nat.add_pos_left (Nat.add_pos_left hd d) (d*d)
  have h := exists_point (Nat.add_pos_left hd d) (Nat.mul_pos hd hd)
    (P := fun z v ↦ (fstCoord d d z ∈ disk C ∧
      v = flatten (derMatrix C (fstCoord d d z))) ∧
      fstCoord d d z ∈ disk C ∧ toEuclideanLin (unflat d d v) (last d d z) =
        C.X (chartMap C (fstCoord d d z)))
    ((graph hj ht hd (x.lift _) (second _ _)).conj
      (graph hg ht hd (x.lift _) (action_terms (a := d) (b := d) (second _ _) (w.lift _))))
  apply map_of_test
  apply iff_test h
  intro z
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,_,he⟩
    rw [unflat_flatten] at he
    exact ⟨hz,(field_iff C _ hz _).mp he⟩
  · rintro ⟨hz,he⟩
    exact ⟨_,⟨hz,rfl⟩,hz,by rw [unflat_flatten]; exact (field_iff C _ hz _).mpr he⟩

#print axioms field
#print axioms row
#print axioms field_iff
#print axioms matrix_data
#print axioms inv_cont
#print axioms field_data

end DefinableGradient.Barrier.NoReturn
