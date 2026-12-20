module

public import DefinableGradient.QuadraticChainRadial

/-! # The horizontal chain rule and the quadratic contradiction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open Formula OMinimal NormalChart InnerProductSpace
variable {m k : ℕ} {G : Point (m + k) → ℝ}

/-- Lemma 2.55 (nri:s2:base-chain), the derivative of b ↦ G(b,u(b,s))
for fixed s. The two summands are continuous linear maps on the base. -/
theorem selector_base_chain (b : Point m) (v : Point m → Point k)
    (hv : DifferentiableAt ℝ v b) (hG : DifferentiableAt ℝ G (concatenate b (v b))) :
    fderiv ℝ (fun x ↦ G (concatenate x (v x))) b =
      fderiv ℝ (fun x ↦ G (concatenate x (v b))) b +
      (toDual ℝ (Point k) (vertGrad G (concatenate b (v b)))).comp (fderiv ℝ v b) := by
  let L := (unpack m k).symm.toContinuousLinearMap
  have hd := hG.hasFDerivAt.comp b (L.hasFDerivAt.comp b ((hasFDerivAt_id b).prodMk hv.hasFDerivAt))
  obtain ⟨hb,hy⟩ := grad_split hG
  ext1 e
  let p := gradient G (concatenate b (v b))
  calc
    _ = fderiv ℝ G (concatenate b (v b)) (concatenate e (fderiv ℝ v b e)) :=
      congrArg (fun T : Point m →L[ℝ] ℝ ↦ T e) hd.fderiv
    _ = ⟪p,concatenate e (fderiv ℝ v b e)⟫ := inner_gradient_left.symm
    _ = ⟪fstCoord m k p,e⟫ + ⟪last m k p,fderiv ℝ v b e⟫ := by
      nth_rw 1 [← split_coords p]
      rw [inner_concat]
    _ = _ := by
      rw [← hb,← hy,inner_gradient_left,vertGrad_cat]
      rfl

/-- Lemma 2.55 (nri:s2:impossible), triangle inequality and the norm
bound for the composition with the vertical gradient. -/
theorem selector_base_bound (b : Point m) (v : Point m → Point k)
    (hv : DifferentiableAt ℝ v b) (hG : DifferentiableAt ℝ G (concatenate b (v b))) :
    baseNorm G (concatenate b (v b)) ≤ ‖fderiv ℝ (fun x ↦ G (concatenate x (v x))) b‖ +
      ‖vertGrad G (concatenate b (v b))‖ * ‖fderiv ℝ v b‖ := by
  let T := toDual ℝ (Point k) (vertGrad G (concatenate b (v b)))
  let Dg := fderiv ℝ (fun x ↦ G (concatenate x (v x))) b
  let Du := fderiv ℝ v b
  have he : fderiv ℝ (fun x ↦ G (concatenate x (v b))) b = Dg - T.comp Du :=
    eq_sub_of_add_eq (selector_base_chain b v hv hG).symm
  rw [baseNorm_cat,he]
  have hn : ‖T‖ = ‖vertGrad G (concatenate b (v b))‖ := (toDual ℝ (Point k)).norm_map _
  exact (norm_sub_le Dg (T.comp Du)).trans (add_le_add le_rfl
    ((T.opNorm_comp_le Du).trans_eq (by rw [hn])))

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:impossible. At a fixed base point with the
second application of Lemma 2.53, the identity H=s² would give 1≤0. -/
theorem base_chain_impossible (b : Point m) (u : Point m → ℝ → Point k) {C : ℝ}
    (hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun x ↦ u x s) b ∧
      DifferentiableAt ℝ G (concatenate b (u b s)) ∧
      baseNorm G (concatenate b (u b s)) = s ^ 2 ∧
      ‖vertGrad G (concatenate b (u b s))‖ ≤ C * s)
    (hu : Tendsto (fun s : ℝ ↦ s⁻¹ * ‖fderiv ℝ (fun x ↦ u x s) b‖) (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ * ‖fderiv ℝ (fun x ↦ G (concatenate x (u x s))) b‖)
      (𝓝[>] 0) (𝓝 0)) : False := by
  let h (s : ℝ) := ‖fderiv ℝ (fun x ↦ G (concatenate x (u x s))) b‖
  let v (s : ℝ) := ‖fderiv ℝ (fun x ↦ u x s) b‖
  have hlim : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ * h s + C * (s⁻¹ * v s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [h,v,mul_zero,add_zero] using hg.add ((tendsto_const_nhds (x := C)).mul hu)
  have hle : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [hd,self_mem_nhdsWithin] with s hh hs
    have hpos : 0 < s := hs
    have hb := selector_base_bound b (fun x ↦ u x s) hh.1 hh.2.1
    rw [hh.2.2.1] at hb
    have hbound : s ^ 2 ≤ h s + C * s * v s := hb.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hh.2.2.2 (norm_nonneg _)))
    calc
      (1 : ℝ) = (s ^ 2)⁻¹ * s ^ 2 := (inv_mul_cancel₀ (pow_ne_zero _ hpos.ne')).symm
      _ ≤ (s ^ 2)⁻¹ * (h s + C * s * v s) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (sq_nonneg s))
      _ = _ := by field_simp
  exact one_pos.not_ge hle

#print axioms selector_base_chain
#print axioms selector_base_bound
#print axioms base_chain_impossible
end DefinableGradient.Barrier
