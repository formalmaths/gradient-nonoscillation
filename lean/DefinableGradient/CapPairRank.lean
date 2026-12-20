module

public import DefinableGradient.CapPairRows

/-! # Constant row rank and the two zero cases -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

open FrameCalc
variable {r n : ℕ}

/-- Lemma 5.8 (lem:cap-controls, after eq:cap-pair-rows).
One rank on a retained set. The bound on the row set is pointwise. -/
theorem rank_member :
    ∃ r ≤ (μ), ∃ V ∈ B.C.polarFamily, V ⊆ B.O \ exceptional B ∧
      ∀ y ∈ V, Bornology.IsBounded (rows B y) ∧
        Module.finrank ℝ (Submodule.span ℝ (rows B y)) = r := by
  obtain ⟨he,hb⟩ := bounded_base B
  have hT := (polar_tests_original B.C).1
  let rank (y) := Module.finrank ℝ (Submodule.span ℝ (rows B y))
  let A (i : Fin (μ + 1)) := {y ∈ B.O \ exceptional B | rank y = i.val}
  have hs (i) : A i ⊆ B.C.polarDomain := fun _ h ↦ (hT.members _ he).1 h.1
  have hd (i) : B.C.S.DefSet (A i) := by
    have h : Test B.C.S (fun y ↦ y ∈ B.O \ exceptional B) := (hT.members _ he).2
    apply iff_test (h.conj ((rank_test B i.val).conj (rank_test B (i.val+1)).neg))
    intro y
    apply and_congr_right
    intro _
    change (i.val ≤ rank y ∧ ¬i.val + 1 ≤ rank y) ↔ rank y = i.val
    omega
  have hc (y) (hy : y ∈ B.O \ exceptional B) : ∃ i, y ∈ A i := by
    have hl : rank y ≤ (μ) := (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    exact ⟨⟨rank y,Nat.lt_succ_of_le hl⟩,hy,rfl⟩
  obtain ⟨i,hi⟩ := Rows.finite_case hT he hs hd hc
  refine ⟨i.val,Nat.le_of_lt_succ i.isLt,A i,hi,fun _ h ↦ h.1,fun y hy ↦ ⟨?_,hy.2⟩⟩
  obtain ⟨b,_,hh⟩ := hb y hy.1
  refine isBounded_iff_forall_norm_le.mpr ⟨b,?_⟩
  rintro v ⟨x,hp,hm,hv⟩
  have h := hh x hp
  rw [← hv,norm_smul,Real.norm_of_nonneg hm.le,mul_comm b] at h
  exact (mul_le_mul_iff_right₀ hm).mp h

/-- Lemma 5.8 (lem:cap-controls, eq:cap-zero-rows). Normalization when the mass is positive. -/
theorem normalized {y x} (hp : pairs B y x) (hm : 0 < mass B y x) :
    (mass B y x)⁻¹ • delta B y x ∈ rows B y :=
  ⟨x,hp,hm,smul_inv_smul₀ hm.ne' _⟩

/-- Lemma 5.8 (lem:cap-controls, eq:cap-zero-rows). Both sources of zero differences. -/
theorem zero_rows {y x} (hy : y ∈ B.O \ exceptional B) (hp : pairs B y x)
    (hr : Module.finrank ℝ (Submodule.span ℝ (rows B y)) = r)
    (h : mass B y x = 0 ∨ r = 0) : delta B y x = 0 := by
  rcases (show 0 ≤ mass B y x from add_nonneg (norm_nonneg _) (norm_nonneg _)).eq_or_lt with he|hm
  · obtain ⟨b,_,hh⟩ := (bounded_base B).2 y hy
    exact norm_le_zero_iff.mp (by simpa only [← he,mul_zero] using hh x hp)
  have he := Submodule.finrank_eq_zero.mp (hr.trans (h.resolve_left hm.ne'))
  have hv : (mass B y x)⁻¹ • delta B y x ∈ Submodule.span ℝ (rows B y) :=
    Submodule.subset_span (normalized B hp hm)
  rw [he,Submodule.mem_bot] at hv
  exact (smul_eq_zero.mp hv).resolve_left (inv_ne_zero hm.ne')

#print axioms rank_member
#print axioms normalized
#print axioms zero_rows

end DefinableGradient.Bands.Control
