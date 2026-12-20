module

public import DefinableGradient.CapPairSelection
public import DefinableGradient.RowsReplacement

/-! # The equal-energy estimate by row replacement -/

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

/-- Lemma 5.8 (lem:cap-controls, eq:cap-row-replace, eq:cap-row-coefficients).
Use the row replacement and Laplace expansion of 3.10, taking the
zero coefficient vector in either zero case. -/
theorem row_coefficients {y : Point μ} {x : Point (κ + κ)}
    {A : Matrix (Fin r) (Fin μ) ℝ} (hy : y ∈ B.O \ exceptional B)
    (hb : Bornology.IsBounded (rows B y))
    (hr : Module.finrank ℝ (Submodule.span ℝ (rows B y)) = r)
    (ha : A ∈ Rows.tuples (rows B y) r)
    (hvol : 0 < sSup (Rows.volume '' Rows.tuples (rows B y) r) ∧
      sSup (Rows.volume '' Rows.tuples (rows B y) r) ≤ 2 * Rows.volume A)
    (hx : pairs B y x) :
    ∃ c : Fin r → ℝ, (∀ i, |c i| ≤ 2) ∧
      delta B y x = mass B y x • ∑ i, c i • (toLp 2 (A i) : Point μ) := by
  by_cases h : mass B y x = 0 ∨ r = 0
  · exact ⟨0,by simp,by simp [zero_rows B hy hx hr h]⟩
  have hm : 0 < mass B y x :=
    lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm (not_or.mp h).1)
  obtain ⟨hp,hmax⟩ := (Rows.half_iff hb ha).mp hvol
  obtain ⟨c,hc,he⟩ := Rows.coefficients hr ha hp hmax (normalized B hx hm)
  exact ⟨c,hc,by rw [he,smul_inv_smul₀ hm.ne']⟩

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-estimate). Evaluate the realizing rows
using the chain bound on their common open domain, and sum over I. -/
theorem pair_estimate :
    ∃ r ≤ (μ), ∃ G ∈ B.C.polarFamily, IsOpen G ∧ G ⊆ B.O ∧
    ∃ γ : Fin r → Point μ → Point (κ + κ),
      (∀ i, B.C.S.DefMap G (γ i) ∧ ContDiffOn ℝ 1 (γ i) G ∧
        ∀ y ∈ G, pairs B y (γ i y)) ∧
      ∀ y ∈ G, ∀ x, pairs B y x → ∀ v : Point μ,
        |⟪delta B y x,v⟫| ≤ 2 * mass B y x * ∑ i, ‖fderiv ℝ (γ i) y v‖ := by
  obtain ⟨r,hr,G,hg,ho,hs,A,γ,hγ,h⟩ := realizing_pairs B
  refine ⟨r,hr,G,hg,ho,hs.trans sdiff_subset,γ,fun i ↦ ⟨(hγ i).1,(hγ i).2,
    fun y hy ↦ ((h y hy).2.2.2.2.2 i).1⟩,?_⟩
  intro y hy x hx v
  obtain ⟨hb,hd,ha,h₁,h₂,hp⟩ := h y hy
  have hA (i) : |⟪(toLp 2 (A y i) : Point μ),v⟫| ≤ ‖fderiv ℝ (γ i) y v‖ := by
    have hh : ∀ᶠ b in 𝓝 y, pairs B b (γ i b) :=
      (ho.eventually_mem hy).mono fun b h' ↦ ((h b h').2.2.2.2.2 i).1
    have hf := ((hγ i).2.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero
    have ht := pair_chain B hf hh v
    rw [← (hp i).2.2,real_inner_smul_left,abs_mul,abs_of_pos (hp i).2.1] at ht
    exact (mul_le_mul_iff_right₀ (hp i).2.1).mp ht
  obtain ⟨c,hc,he⟩ := row_coefficients B (hs hy) hb hd ha ⟨h₁,h₂⟩ hx
  have hm : 0 ≤ mass B y x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [he,real_inner_smul_left,abs_mul,abs_of_nonneg hm,sum_inner,mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [real_inner_smul_left,abs_mul]
  exact mul_le_mul (hc i) (hA i) (abs_nonneg _) zero_le_two

#print axioms row_coefficients
#print axioms pair_estimate

end DefinableGradient.Bands.Control
