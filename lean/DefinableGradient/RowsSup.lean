module

public import DefinableGradient.RowsStratum
public import DefinableGradient.RowsReplacement
public import Mathlib.Topology.Instances.Matrix

/-! # Taking half the supremum of the row volumes -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp
variable {m r : ℕ} {L : Set (Point m)}

/-- Lemma 3.10 (lem:rows, eq:row-volume), boundedness of all volumes
via the compact product of the row closures. Only the supremum on L is used. -/
theorem bounded_volumes (hb : Bornology.IsBounded L) (r : ℕ) :
    BddAbove (volume '' tuples L r) := by
  let A (v : Fin r → Point m) := Matrix.of (fun i j ↦ v i j)
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (EuclideanSpace.proj j : Point m →L[ℝ] ℝ).continuous.comp (continuous_apply i)
  have hc : Continuous (volume ∘ A) :=
    (ha.matrix_mul ha.matrix_transpose).matrix_det.sqrt
  have hk : IsCompact (Set.pi univ (fun _ : Fin r ↦ closure L)) :=
    isCompact_univ_pi (fun _ ↦ hb.isCompact_closure)
  apply (hk.image hc).bddAbove.mono
  rintro _ ⟨B,hB,rfl⟩
  exact ⟨fun i ↦ toLp 2 (B i),fun i _ ↦ subset_closure (hB i),rfl⟩

/-- Lemma 3.10 (lem:rows, eq:row-volume), existence of a tuple attaining
at least half the positive supremum for the true rank, also for r = 0. -/
theorem half_volume (hb : Bornology.IsBounded L)
    (hr : Module.finrank ℝ (Submodule.span ℝ L) = r) :
    ∃ A ∈ tuples L r, 0 < sSup (volume '' tuples L r) ∧
      sSup (volume '' tuples L r) ≤ 2 * volume A := by
  obtain ⟨A,ha,hp⟩ := (rank_iff L r).mp hr.ge
  have hmem := mem_image_of_mem volume ha
  have hpos := hp.trans_le (le_csSup (bounded_volumes hb r) hmem)
  obtain ⟨_,⟨B,hB,rfl⟩,h⟩ := exists_lt_of_lt_csSup ⟨_,hmem⟩ (half_lt_self hpos)
  exact ⟨B,hB,hpos,by linarith⟩

/-- Lemma 3.10 (lem:rows, eq:row-volume), convert the supremum comparison
to the universal formula used by definable choice. -/
theorem half_iff (hb : Bornology.IsBounded L) {A : Matrix (Fin r) (Fin m) ℝ}
    (ha : A ∈ tuples L r) :
    (0 < sSup (volume '' tuples L r) ∧ sSup (volume '' tuples L r) ≤ 2 * volume A) ↔
      0 < volume A ∧ ∀ B ∈ tuples L r, volume B ≤ 2 * volume A := by
  have h (B) (hB : B ∈ tuples L r) :=
    le_csSup (bounded_volumes hb r) (mem_image_of_mem volume hB)
  constructor
  · rintro ⟨hp,hm⟩
    exact ⟨by linarith,fun B hB ↦ (h B hB).trans hm⟩
  · rintro ⟨hp,hm⟩
    exact ⟨hp.trans_le (h A ha),csSup_le ⟨_,mem_image_of_mem volume ha⟩
      (by rintro _ ⟨B,hB,rfl⟩; exact hm B hB)⟩

#print axioms bounded_volumes
#print axioms half_volume
#print axioms half_iff

end DefinableGradient.NormalChart.Rows
