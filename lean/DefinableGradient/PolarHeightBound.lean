module

public import DefinableGradient.PolarHeightPacket

/-! # Boundedness and decoding of the paired polar observation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

/-- Theorem 4.8 (nri:polar, eq:polar-flat). Bound the two flattened
matrices simultaneously by the chart and Lipschitz bounds. -/
theorem pair_bound : Bornology.IsBounded (pair C '' C.polarDomain) := by
  obtain ⟨L,hL⟩ := C.graph.2.2
  have hh (y) (hy : y ∈ C.U) : ‖jacobian C.h y‖ ≤ L := by
    rw [jac_norm]
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards [C.base.1.mem_nhds hy] with x hx
    simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy
  have hv (y) (hy : y ∈ C.U) : ‖transverse C y‖ ≤ C.H + L * C.H := by
    obtain ⟨hu,hl⟩ := ExceptionalProfile.blocks (m := C.m) (k := C.k.val) (C.N y)
    have hn := frame_bound C hy
    exact (norm_sub_le _ _).trans (add_le_add (hl.trans hn)
      ((l2_opNorm_mul _ _).trans (mul_le_mul (hh y hy) (hu.trans hn)
        (norm_nonneg _) (by positivity))))
  obtain ⟨A,hA⟩ := (pack_bounded hv).exists_norm_le
  obtain ⟨B,hB⟩ := (pack_bounded hh).exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (A^2+B^2),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),pair,Fourth.norm_cat]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hA _ (mem_image_of_mem _ hx.1)) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hB _ (mem_image_of_mem _ hx.1)) _)

/-- Theorem 4.8 (nri:polar, eq:polar-flat). Read a pair of
limits in the operator norms, including a matrix with no columns. -/
theorem decode {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ) (v : Point (a * b)) :
    ‖F - readMatrix a b v‖ ≤ ‖flatten F - v‖ := by
  have h := (readMatrix a b).le_opNorm (flatten F - v)
  rw [map_sub,show readMatrix a b (flatten F) = F from unflat_flatten _] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (read_norm a b))

#print axioms pair_bound
#print axioms decode

end DefinableGradient.Polar.Height
