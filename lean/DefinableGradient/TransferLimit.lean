module

public import DefinableGradient.ChartInverse
public import DefinableGradient.ObservationLimit
import DefinableGradient.SliceLimit
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-! # Limits of the normal block in operator norm -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

open Time WithLp
variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}
variable {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {w n : ℝ → Point k}
  {x : ℝ → Point (m + k.val)}

/-- Lemma 2.47 (nri:s2:chart). Use the vector-valued version of 2.32
on all entries at once. Unflattening is a continuous linear map. -/
theorem matrix_limit (ht : IsTimeFilter J 𝓓) (hu : 𝓢.DefSet U)
    (hU : J ∩ b ⁻¹' U ∈ 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (L : Point m → Mat k) (hL : 𝓢.DefMap U (fun u ↦ flatten (L u)))
    (hbound : ∀ u ∈ U, ‖L u‖ ≤ H) :
    ∃ A : Mat k, HasLimit 𝓓 (J ∩ b ⁻¹' U) (L ∘ b) A := by
  let T : Mat k →L[ℝ] Point (k.val * k.val) :=
    LinearMap.toContinuousLinearMap {
      toFun := flatten, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let R : Point (k.val * k.val) →L[ℝ] Mat k :=
    LinearMap.toContinuousLinearMap {
      toFun := unflat k.val k.val, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hbd : Bornology.IsBounded ((fun u ↦ flatten (L u)) '' U) := by
    apply (Metric.isBounded_closedBall (x := 0) (r := ‖T‖ * H)).subset
    rintro _ ⟨u,hu',rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (T.le_opNorm (L u)).trans (mul_le_mul_of_nonneg_left (hbound u hu') (norm_nonneg _))
  obtain ⟨v,hv⟩ := observation_limit 𝓢 m ⟨_,Nat.mul_pos k.pos k.pos⟩ J 𝓓 ht b hb U hu hU _
    hbd hL
  refine ⟨R v,?_⟩
  have h := R.continuous.continuousAt.tendsto.comp (SliceLimit.limit ht hv)
  intro ε hε
  obtain ⟨D,hD,hsub⟩ := show ∃ D ∈ 𝓓, ∀ t ∈ D,
      dist (R (flatten (L (b t)))) (R v) < ε from by
    have he := Metric.tendsto_nhds.mp h ε hε
    exact ⟨J ∩ _,he,fun t ht ↦ ht.2⟩
  refine ht.upward (ht.inter hU hD) ?_ (fun _ h ↦ h.1.1)
  rintro t ⟨ht',h'⟩
  refine ⟨ht',?_⟩
  have he := hsub t h'
  change dist (unflat _ _ (flatten (L (b t)))) (R v) < ε at he
  rwa [unflat_flatten,dist_eq_norm] at he

/-- Lemma 2.47 (nri:s2:chart), the lower singular-value bound passes to
the limit. A nonzero vector in the kernel would contradict this bound. -/
theorem limit_det (ht : IsTimeFilter J 𝓓) {D : Set ℝ} {L : ℝ → Mat k} {A : Mat k}
    (h : HasLimit 𝓓 D L A)
    (hl : ∀ t ∈ D, ∀ v, ‖v‖ ≤ 2 * H ^ 2 * ‖Matrix.toEuclideanLin (L t) v‖) :
    A.det ≠ 0 := by
  have hn : (SliceLimit.along ht).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have he : (∅ : Set ℝ) ∈ SliceLimit.along ht := by rw [hbot]; simp
    change J ∩ ∅ ∈ 𝓓 at he
    exact ht.proper (by simpa using he)
  intro hz
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let y : Point k := toLp 2 v
  have hy : chartAction A y = 0 := ofLp_injective _ hv0
  have hall : Continuous (fun B : Mat k ↦ 2 * H ^ 2 * ‖chartAction B y‖) :=
    continuous_const.mul ((chartAction.continuous.clm_apply continuous_const).norm)
  have hi : ‖y‖ ≤ 2 * H ^ 2 * ‖chartAction A y‖ := by
    apply ge_of_tendsto (hall.continuousAt.tendsto.comp (SliceLimit.limit ht h))
    filter_upwards [SliceLimit.late ht (h 1 one_pos)] with t hh using hl t hh.1 y
  rw [hy,norm_zero,mul_zero] at hi
  exact hv (congrArg ofLp (norm_le_zero_iff.mp hi))

#print axioms matrix_limit
#print axioms limit_det
end DefinableGradient.NormalChart
