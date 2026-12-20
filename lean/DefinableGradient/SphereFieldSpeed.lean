module

public import DefinableGradient.SphereFieldAbsorb

/-! # Comparison of both derivative blocks with the packet speed -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-speed). Differentiate
the packet on the open polar domain. Use the Frobenius bound for
the frame and Lemma 2.11 for its radial block. -/
theorem speed (hp : p ∈ sphere C) :
    ‖fderiv ℝ C.N (fstCoord C.m 1 p.1) (L.b p)‖ + ‖p.1‖ ^ ((C.β : ℝ)-1) * ‖L.Y p‖ ≤
      (1 + (C.β : ℝ)⁻¹) * ‖fderiv ℝ L.ψ p.1 (L.Y p)‖ := by
  let q : ℕ+ := ⟨C.m+1,Nat.succ_pos _⟩
  let r := Weight.extend (Weight.psi (q := q) C.β)
  have hy := hp.1.1
  have h₀ : p.1 ∈ Weight.V q := (radius_data C L).2.2.2 _ hy
  have ho : IsOpen (Weight.V q) := isOpen_ne_fun continuous_id continuous_const
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hr : DifferentiableAt ℝ r p.1 :=
    ((Weight.psi_regular C.β).contDiffAt (ho.mem_nhds h₀)).differentiableAt one_ne_zero
  have h := (PolarTests.domain_data C).1.mem_nhds hy
  have hf := (((frame_derivative C hy).1.contDiffAt h).differentiableAt (by norm_num))
  have he : L.ψ =ᶠ[𝓝 p.1] fun y ↦ concatenate (frameBlock C y) (r y) := by
    filter_upwards [h] with y h'
    rw [L.packet y h']
    unfold r
    rw [Weight.extend_psi]
    rfl
  have hcat := DiskMetric.concat_derivative hf hr (L.Y p)
  rw [he.fderiv_eq,add_mul,one_mul]
  apply add_le_add
  · have hb : fstCoord C.m 1 (L.Y p) = L.b p := by rw [(L.polar p hp).1,fstCoord_concat]
    have hh := hcat.1
    rw [(frame_derivative C hy).2,hb] at hh
    exact (norm_flat _).trans hh
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hcat.2 (inv_pos.mpr hβ).le)
    have hψ := (Weight.psi_speed (q := q) C.β C.flow.hβ ⟨p.1,h₀⟩ (L.Y p)).1
    rw [fderivWithin_of_isOpen ho h₀] at hψ
    rw [le_inv_mul_iff₀ hβ,← mul_assoc]
    exact hψ

#print axioms speed

end DefinableGradient.Polar.Comparison
