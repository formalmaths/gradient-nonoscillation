module

public import DefinableGradient.DiskRowsAux
public import DefinableGradient.DiskRowsSource
public import DefinableGradient.DiskRowsAbsorb

/-! # Physical and radial equations in the anchored chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Matrix OMinimal Formula Minimum

open DiskRows

/-- Lemma 3.17 (lem:disk-rows), the physical field and the radial
product field. Use the same j, κ, E and O in all three conclusions. -/
theorem disk_rows_original : DiskRowsStatement := by
  intro C A hA
  obtain ⟨l,α,hα,E,hE,ho,j,hb,hd,hc,hs,h⟩ := both C
  have ht := (tau_bound C).1
  have hτ : 0 < 2 * tau C := by linarith
  have hk : 1 ≤ 2 * tau C * α := one_le_mul_of_one_le_of_one_le (by linarith) hα
  refine ⟨l,2 * tau C * α,hk,E,hE,ho,j,hb,hd,hc,hs,?_⟩
  intro ε hε
  let σ := (2 * tau C)⁻¹ * ε
  have hp : 0 < σ := mul_pos (inv_pos.mpr hτ) hε.1
  have he : 2 * tau C * σ = ε := mul_inv_cancel_left₀ hτ.ne' _
  have hh : σ ≤ 1 / 2 := (inv_mul_le_iff₀ hτ).mpr (by linarith [hε.2])
  obtain ⟨O,hO,hsub,hboth⟩ := h σ ⟨hp,by linarith⟩
  refine ⟨O,hO,hsub,?_⟩
  intro y hy c
  have hw := hs (hsub hy)
  refine ⟨?_,fun _ hR ↦ radial_det C hw hR,?_⟩
  · intro z hz Z hx hX
    obtain ⟨h₁,h₂⟩ := physical_pull C hw hz hx c Z (A (y,z)) (hA _ hx) hX
    have hm : DiskMetric.physical C y z ∈ metrics C y z :=
      Or.inr ⟨(y,z),⟨hx,rfl⟩,rfl⟩
    have hsrc := field_source C hw z c _ Z _ (h₁.trans h₂) (hboth y hy z hz c Z _ hm)
    exact max_le_iff.mp (absorbed C hw c _ Z _ hα (norm_nonneg _) hp hh he hsrc)
  · intro R hR s P _ hP f hf hw'
    dsimp only
    intro hfield
    have hm : DiskMetric.B C y (R • C.e) ∈ metrics C y (R • C.e) := Or.inl rfl
    exact auxiliary_bound C hw hR c s hP hf hw' hfield hα (norm_nonneg _) hp he
      (hboth y hy _ (in_disk C hR) c (s • C.e) _ hm)

#print axioms disk_rows_original

end DefinableGradient.NormalChart
