module

public import DefinableGradient.LiftPayPacket

/-! # The norm and differential of the packet -/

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

/-- Lemma 4.11 (nri:pk:lift). Boundedness follows from that of f and ‖ζ‖ < 1. -/
theorem packet_bounded
    (hw : ∀ j, C.S.DefMap U (υ j) ∧ ContDiffOn ℝ 1 (υ j) U ∧ MapsTo (υ j) U C.O)
    (π : Fin (C.m + 1) → Fin C.q) : Bornology.IsBounded (packet C π υ '' U) := by
  obtain ⟨M,hM⟩ := C.obs.2.1.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (↑((C.m + 1) * (C.m + 1 + 1) : ℕ)) * max M 1,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  apply FrameWeighted.column_bound _ (le_max_of_le_right zero_le_one)
  intro k
  obtain ⟨⟨j,l⟩,rfl⟩ :=
    (finProdFinEquiv (m := C.m + 1) (n := C.m + 1 + 1)).surjective k
  change |block (packet C π υ b) j l| ≤ _
  rw [← Real.norm_eq_abs]
  cases l using Fin.cases with
  | zero =>
    rw [(read_packet C π υ b j).1]
    exact le_max_of_le_left ((PiLp.norm_apply_le (C.f (υ j b)) (π j)).trans
      (hM _ (mem_image_of_mem _ ((hw j).2.2 hb))))
  | succ t =>
    rw [(read_packet C π υ b j).2 t]
    exact le_max_of_le_right ((PiLp.norm_apply_le _ _).trans (compact_lt _).le)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-paid). Linear projection onto ζ(τⱼ). -/
def read_tail {p : ℕ} (j : Fin p) : Point (p * (p + 1)) →L[ℝ] Point p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toLp 2 (fun k ↦ block v j k.succ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Lemma 4.11 (nri:pk:lift, eq:lift-paid). Discarding the other rows and the scalar
cannot increase the Euclidean norm. -/
theorem tail_bound {p : ℕ} (j : Fin p) (v : Point (p * (p + 1))) :
    ‖read_tail j v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),blocks_sq]
  refine le_trans (b := ‖block v j‖^2) ?_
    (Finset.single_le_sum (f := fun i : Fin p ↦ ‖block v i‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-paid). The derivative of either entry
in the j-th pair is bounded by that of the whole observation. -/
theorem packet_controls (hd : DifferentiableAt ℝ (packet C π υ) b)
    (c : Point C.m) (j : Fin (C.m + 1)) :
    |fderiv ℝ (phi C (π j) (υ j)) b c| ≤ ‖fderiv ℝ (packet C π υ) b c‖ ∧
    ‖fderiv ℝ (compactify ∘ tau C (υ j)) b c‖ ≤ ‖fderiv ℝ (packet C π υ) b c‖ := by
  let k := finProdFinEquiv (j,(0 : Fin (C.m + 1 + 1)))
  let L : Point ((C.m + 1) * (C.m + 1 + 1)) →L[ℝ] ℝ := EuclideanSpace.proj k
  have he : phi C (π j) (υ j) = L ∘ packet C π υ :=
    funext fun x ↦ (read_packet C π υ x j).1.symm
  have ht : compactify ∘ tau C (υ j) = read_tail j ∘ packet C π υ := by
    ext x t
    exact ((read_packet C π υ x j).2 t).symm
  rw [he,ht,(L.hasFDerivAt.comp b hd.hasFDerivAt).fderiv,
    ((read_tail j).hasFDerivAt.comp b hd.hasFDerivAt).fderiv,← Real.norm_eq_abs]
  exact ⟨PiLp.norm_apply_le _ k,tail_bound j _⟩

#print axioms packet_bounded
#print axioms read_tail
#print axioms tail_bound
#print axioms packet_controls

end DefinableGradient.Lift.Sample
