module

public import DefinableGradient.DiskRowsRadial

/-! # The radial field under the transpose inclusion -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m} {R : ℝ}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:product-source), iᵀ acting
on the ordered Euclidean coordinates. -/
def proj : Point (C.m + C.k.val) →L[ℝ] Point C.m × ℝ :=
  (projectAxis C).comp (unpack C.m C.k.val).toContinuousLinearMap

/-- Lemma 3.17 (lem:disk-rows, eq:disk:product-source), the two
components of iᵀ. -/
theorem proj_cat (b : Point C.m) (v : Point C.k) :
    proj C (concatenate b v) = (b, ⟪C.e,v⟫) := by
  change projectAxis C (unpack C.m C.k.val ((unpack C.m C.k.val).symm (b,v))) = _
  rw [(unpack C.m C.k.val).apply_symm_apply]
  rfl

/-- Lemma 3.17 (lem:disk-rows, eq:disk:product-source), evaluate
iᵀ 𝔅 i(c,s) by the radial field equation and the chain rule. -/
theorem product_pull (hy : y ∈ C.W) (hR : R ∈ C.I) (c : Point C.m) (s : ℝ)
    {P : Set (Point C.m × ℝ)} (ho : IsOpen P) {f : Point C.m × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f P) (hw : C.ζ (y, R) ∈ P)
    (he : let d := fderiv ℝ C.ζ (y, R) (c, s)
          let w := C.ζ (y, R)
          (toEuclideanLin (C.g (C.b (y, R • C.e))) d.1, d.2) =
            (-gradient (fun u ↦ f (u, w.2)) w.1, -deriv (fun r ↦ f (w.1, r)) w.2)) :
    proj C (toEuclideanLin (B C y (R • C.e)) (concatenate c (s • C.e))) =
      (-gradient (fun u ↦ f (C.ζ (u, R))) y, -deriv (fun r ↦ f (C.ζ (y, r))) R) := by
  have hd := (hf.contDiffAt (ho.mem_nhds hw)).differentiableAt one_ne_zero
  have hz := (radial_lift C hy hR).1
  have hc := hd.hasFDerivAt.comp _ hz.hasFDerivAt
  have h (v : Point C.m × ℝ) :
      ⟪concatenate v.1 (v.2 • C.e),toEuclideanLin (B C y (R • C.e))
        (concatenate c (s • C.e))⟫ = -fderiv ℝ (f ∘ C.ζ) (y,R) v := by
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    have h' := radial_pull C hy hR (c,s) v
    dsimp only at h'
    rw [h',h₁,h₂,hc.fderiv,ContinuousLinearMap.comp_apply,split_derivative hd,
      inner_neg_right,mul_neg,neg_add]
  have hp (b : Point C.m) (t : ℝ) (z : Point (C.m + C.k.val)) :
      ⟪concatenate b (t • C.e),z⟫ = ⟪b,(proj C z).1⟫ + t * (proj C z).2 := by
    obtain ⟨⟨u,w⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective z
    change ⟪concatenate b (t • C.e),concatenate u w⟫ = ⟪b,(proj C (concatenate u w)).1⟫ +
      t * (proj C (concatenate u w)).2
    rw [proj_cat,Barrier.inner_concat,real_inner_smul_left]
  apply Prod.ext
  · apply ext_inner_left ℝ
    intro b
    have hb := h (b,0)
    rw [hp,split_derivative hc.differentiableAt] at hb
    simpa only [Function.comp_apply,zero_mul,add_zero,inner_neg_right] using hb
  · have hb := h (0,1)
    rw [hp,split_derivative hc.differentiableAt] at hb
    simpa only [Function.comp_apply,inner_zero_left,one_mul,zero_add] using hb

#print axioms proj
#print axioms proj_cat
#print axioms product_pull

end DefinableGradient.NormalChart.DiskRows
