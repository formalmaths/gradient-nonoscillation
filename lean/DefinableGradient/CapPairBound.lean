module

public import DefinableGradient.CapPairChain
public import DefinableGradient.CapPairLimit
public import DefinableGradient.WorkPrimitiveRows

/-! # Eliminating the exceptional bases -/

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

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-contradiction). Evaluate the chain bound
on Δ itself to recover the Euclidean operator norm. -/
theorem contradiction {y : Point μ} {t : ℝ} (ht : 0 < t)
    {φ : Point μ → Point (κ + κ)} (hd : DifferentiableAt ℝ φ y)
    (hp : ∀ᶠ b in 𝓝 y, pairs B b (φ b))
    (hc : mass B y (φ y) < t * ‖delta B y (φ y)‖) :
    mass B y (φ y) < t * ‖delta B y (φ y)‖ ∧
      t * ‖delta B y (φ y)‖ ≤ t * mass B y (φ y) * ‖fderiv ℝ φ y‖ := by
  let d := delta B y (φ y)
  have hm : 0 ≤ mass B y (φ y) := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpos : 0 < ‖d‖ := pos_of_mul_pos_right (hm.trans_lt hc) ht.le
  have h := pair_chain B hd hp d
  change |⟪d,d⟫| ≤ _ at h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left ((fderiv ℝ φ y).le_opNorm d) hm)
  rw [← mul_assoc] at hu
  refine ⟨hc,?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hu hpos) ht.le

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-bounded). The regular set is empty. Remove
the exceptional bases by the dimension theorem, then invert the
parameter witnessing failure of the defining condition. -/
theorem bounded_base :
    B.O \ exceptional B ∈ B.C.polarFamily ∧
    ∀ y ∈ B.O \ exceptional B, ∃ b : ℝ, 1 < b ∧
      ∀ x, pairs B y x → ‖delta B y x‖ ≤ b * mass B y x := by
  obtain ⟨ϑ,hd,hp⟩ := choose_pair B
  obtain ⟨G,hg,ho,_,hs,hg'⟩ := small_derivative B hd (fun y hy t ht ↦ (hp y hy t ht).1)
  have he : G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨ε,hε,h⟩ := hg' y hy
    obtain ⟨t,ht,ht'⟩ := exists_between hε.1
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht,ht'.trans hε.2⟩
    obtain ⟨hϑ,hlt⟩ := h t ⟨ht,ht'⟩
    let φ := fun b ↦ ϑ (concatenate b (singletonCoord t))
    have hφ : DifferentiableAt ℝ φ y :=
      hϑ.comp y ((Unary.horizontal_smooth t).differentiable one_ne_zero y)
    have hh : ∀ᶠ b in 𝓝 y, pairs B b (φ b) :=
      (ho.eventually_mem hy).mono fun b hb ↦ (hp b (hg hb) t ht1).1
    obtain ⟨h₁,h₂⟩ := contradiction B ht hφ hh (hp y (hg hy) t ht1).2
    have hm : 0 ≤ mass B y (φ y) := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [mul_comm t (mass _ _ _),mul_assoc] at h₂
    exact (h₁.trans_le h₂).not_ge (mul_le_of_le_one_right hm hlt.le)
  rw [he,sdiff_empty] at hs
  have hi := Boundary.small_interior _ hs
  rw [interior_interior] at hi
  have hdim := Boundary.small_of_interior _ hi
  have hT := Levels.WorkPrimitive.restricted (polar_tests_original B.C).1 B.base.1 B.base.2.1
  have hgood := (hT.choice (exceptional B) (fun _ hy ↦ hy.1) (exceptional_def B)).resolve_left
    (fun h ↦ hdim.ne (hT.full _ h))
  refine ⟨hgood.1,fun y hy ↦ ?_⟩
  have hn : ¬∀ t ∈ Ioo (0 : ℝ) 1, ∃ x, pairs B y x ∧ mass B y x < t * ‖delta B y x‖ :=
    fun h ↦ hy.2 ⟨hy.1,h⟩
  push Not at hn
  obtain ⟨t,ht,hh⟩ := hn
  exact ⟨t⁻¹,(one_lt_inv₀ ht.1).mpr ht.2,fun x hx ↦
    (le_inv_mul_iff₀ ht.1).mpr (hh x hx)⟩

#print axioms contradiction
#print axioms bounded_base

end DefinableGradient.Bands.Control
