module

public import DefinableGradient.ReturnHeightSetup

/-! # Physical partial derivatives of the pulled-back row -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands InnerProductSpace

variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
  {ξ : Point C.m} {u θ ψ : Point C.m → ℝ} {v s : ℝ}

/-- Lemma 6.6 (nri:height, eq:height-partials). The pulled-back
component is continuously differentiable at every point of its domain. -/
theorem row_smooth (i : Fin q) (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ)) {z : (Point C.m × ℝ) × ℝ}
    (hz : physical C z.1 ∈ O) (hs : z.2 ∈ Ioo 0 ρ) :
    ContDiffAt ℝ 1 (fun w : (Point C.m × ℝ) × ℝ ↦ row C φ i w.1.1 w.1.2 w.2) z := by
  have hx : z.1.1 ∈ C.U := (hO hz).1
  have ha : ContDiffAt ℝ 1 C.a z.1.1 :=
    (C.width.1.contDiffAt (C.base.1.mem_nhds hx)).of_le (by norm_num)
  have hy : ContDiffAt ℝ 1 (fun t : (Point C.m × ℝ) × ℝ ↦ (physical C t.1, t.2)) z :=
    (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.mul (ha.comp z contDiffAt_fst.fst))).prodMk contDiffAt_snd
  have h : (physical C z.1, z.2) ∈ O ×ˢ Ioo 0 ρ := ⟨hz,hs⟩
  exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp z
    ((hφ.contDiffAt ((ho.prod isOpen_Ioo).mem_nhds h)).comp z hy)

/-- Lemma 6.6 (nri:height, eq:height-partials). Differentiate the
rescaling with v fixed and then with the base fixed. Eliminate the last
physical derivative using positivity of the width. -/
theorem partials (i : Fin q) (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hy : MapsTo (physical C) (W ×ˢ radialRange) O) (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ))
    (hξ : ξ ∈ W) (hv : v ∈ radialRange) (hs : s ∈ Ioo 0 ρ) :
    heightGradient (fun x ↦ φ x i) (physical C (ξ, v)) s =
      concatenate (gradient (fun x ↦ row C φ i x v s) ξ -
        (v * (C.a ξ)⁻¹ * deriv (fun r ↦ row C φ i ξ r s) v) • gradient C.a ξ)
        (singletonCoord ((C.a ξ)⁻¹ * deriv (fun r ↦ row C φ i ξ r s) v)) := by
  have hy' : physical C (ξ, v) ∈ O := hy ⟨hξ,hv⟩
  have hx : ξ ∈ C.U := (hO hy').1
  have ha := C.width.2.1 ξ hx
  have hd := (C.width.1.contDiffAt (C.base.1.mem_nhds hx)).differentiableAt (by norm_num)
  let f := fun w : Point C.m × ℝ ↦ φ (w,s) i
  have hf : DifferentiableAt ℝ f (physical C (ξ,v)) := by
    have h : (physical C (ξ,v),s) ∈ O ×ˢ Ioo 0 ρ := ⟨hy',hs⟩
    have h₁ := (hφ.contDiffAt ((ho.prod isOpen_Ioo).mem_nhds h)).differentiableAt one_ne_zero
    have h₂ : DifferentiableAt ℝ (fun t : Point C.m × ℝ ↦ (t,s)) (physical C (ξ,v)) :=
      differentiableAt_id.prodMk (differentiableAt_const s)
    exact (EuclideanSpace.proj i).differentiableAt.comp _ (h₁.comp (physical C (ξ,v)) h₂)
  let L := fderiv ℝ f (physical C (ξ,v))
  have hr : deriv (fun r ↦ f (ξ,r)) (v * C.a ξ) = L (0,1) :=
    (hf.hasFDerivAt.comp_hasDerivAt (v * C.a ξ)
      ((hasDerivAt_const _ ξ).prodMk (hasDerivAt_id' _))).deriv
  have he : (C.a ξ)⁻¹ * deriv (fun r ↦ row C φ i ξ r s) v = L (0,1) := by
    have h₀ : HasDerivAt (fun r ↦ (ξ,r * C.a ξ)) (0,1 * C.a ξ) v :=
      (hasDerivAt_const _ ξ).prodMk ((hasDerivAt_id' _).mul_const (C.a ξ))
    have hh := hf.hasFDerivAt.comp_hasDerivAt v h₀
    have h : deriv (fun r ↦ row C φ i ξ r s) v = L (0,1 * C.a ξ) := hh.deriv
    rw [h,show ((0 : Point C.m),1 * C.a ξ) = C.a ξ • ((0 : Point C.m),(1 : ℝ)) by
      ext <;> simp,map_smul,smul_eq_mul,inv_mul_cancel_left₀ ha.ne']
  refine congrArg₂ concatenate ?_ (congrArg singletonCoord (hr.trans he.symm))
  apply ext_inner_right ℝ
  intro w
  have h₁ : fderiv ℝ (fun x ↦ f (x,v * C.a ξ)) ξ w = L (w,0) :=
    DFunLike.congr_fun (hf.hasFDerivAt.comp ξ
      ((hasFDerivAt_id ξ).prodMk (hasFDerivAt_const (v * C.a ξ) ξ))).fderiv w
  have h₂ : fderiv ℝ (fun x ↦ row C φ i x v s) ξ w = L (w,v * fderiv ℝ C.a ξ w) := by
    have hh := hf.hasFDerivAt.comp ξ
      ((hasFDerivAt_id ξ).prodMk (hd.hasFDerivAt.const_smul v))
    exact DFunLike.congr_fun hh.fderiv w
  have hw : (w,v * fderiv ℝ C.a ξ w) =
      (w,(0 : ℝ)) + (v * fderiv ℝ C.a ξ w) • ((0 : Point C.m),(1 : ℝ)) := by
    ext <;> simp
  rw [inner_sub_left,real_inner_smul_left,inner_gradient_left,inner_gradient_left,
    inner_gradient_left,h₂,hw,map_add,map_smul,smul_eq_mul,mul_assoc v _ (deriv _ _),he]
  change fderiv ℝ (fun x ↦ f (x,v * C.a ξ)) ξ w = _
  rw [h₁]
  ring

#print axioms row_smooth
#print axioms partials

end DefinableGradient.Return.Height
