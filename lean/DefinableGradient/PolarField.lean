module

public import DefinableGradient.Sphere
public import DefinableGradient.Formula

/-! # Construct the auxiliary field used at the end of the block proof -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.Polar
open Excursions NormalChart Time Blocks OMinimal Formula

/-- Setting 4.6 (set:sphere), the diagonal action with last diagonal entry one. -/
def diagonal {m : ℕ} (g : Mat m) : Point (m + 1) →ₗ[ℝ] Point (m + 1) where
  toFun x := concatenate (Matrix.toEuclideanLin g (fstCoord m 1 x)) (last m 1 x)
  map_add' x y := by
    have he : fstCoord m 1 (x + y) = fstCoord m 1 x + fstCoord m 1 y := rfl
    rw [he, map_add]
    apply PiLp.ext
    intro i
    cases i using Fin.addCases with
    | left j => simp only [concatenate, PiLp.add_apply, ofLp_toLp, Fin.append_left]
    | right j => simp only [concatenate, PiLp.add_apply, ofLp_toLp, Fin.append_right]; rfl
  map_smul' a x := by
    have he : fstCoord m 1 (a • x) = a • fstCoord m 1 x := rfl
    rw [he, map_smul, RingHom.id_apply]
    apply PiLp.ext
    intro i
    cases i using Fin.addCases with
    | left j => simp only [concatenate, PiLp.smul_apply, ofLp_toLp, Fin.append_left]
    | right j => simp only [concatenate, PiLp.smul_apply, ofLp_toLp, Fin.append_right]; rfl

variable (C : Excursions.Data)

/-- Setting 4.6 (set:sphere), the derivative of the inverse chart supplies
the required inverse velocity on the tube. -/
theorem chart_right_inv (x : Point C.m × Point C.k) (hx : x ∈ C.T)
    (w : Point (dim C.m C.k)) :
    fderiv ℝ C.Φ x (fderiv ℝ C.invΦ (C.Φ x) w) = w := by
  have he := C.chart.2.2.2.2.1 hx
  have hv := C.chart.2.2.1 hx
  have hi := (C.chart.2.1.differentiableOn one_ne_zero _ hv).differentiableAt
    (C.openV.mem_nhds hv)
  have hp := (C.chart.1.differentiableOn one_ne_zero _ hx).differentiableAt
    (C.tube.2.1.mem_nhds hx)
  have hd : DifferentiableAt ℝ C.Φ (C.invΦ (C.Φ x)) := he.symm ▸ hp
  have hid : C.Φ ∘ C.invΦ =ᶠ[𝓝 (C.Φ x)] id :=
    Filter.Eventually.mono (eventually_mem_set.mpr (C.openV.mem_nhds hv))
      fun _ hy ↦ C.chart.2.2.2.2.2 hy
  have h := (hd.hasFDerivAt.comp _ hi.hasFDerivAt).congr_of_eventuallyEq hid.symm
  have e := h.unique (hasFDerivAt_id _)
  rw [he] at e
  exact DFunLike.congr_fun e w

/-- Setting 4.6 (set:sphere) and Theorem 2.22 (nri:block). The polar
field always exists, so no extra existence hypothesis is needed when
invoking Theorem 4.8 and Proposition 6.8. -/
def canonicalField : Field C := by
  let a := fun y : Point (C.m + 1) ↦ y (Fin.last C.m)
  let G := fun y ↦ Matrix.toEuclideanLin.symm (diagonal (C.g (fstCoord C.m 1 y)))
  let x := fun t : Point (C.m + 1) × Point C.k ↦ (fstCoord C.m 1 t.1, a t.1 • t.2)
  let f := fun t ↦ C.F (C.Φ (x t))
  let q := fun t : Point (C.m + 1) × Point C.k ↦ gradient (fun y ↦ f (y, t.2)) t.1
  let p := fun t : Point (C.m + 1) × Point C.k ↦ project t.2 (gradient (fun z ↦ f (t.1, z)) t.2)
  let vel := fun t ↦ fderiv ℝ C.invΦ (C.Φ (x t)) (C.X (C.Φ (x t)))
  let Y := fun t ↦ concatenate (vel t).1 (singletonCoord ⟪t.2, (vel t).2⟫)
  let Z := fun t ↦ (a t.1)⁻¹ • project t.2 (vel t).2
  refine {
    a := a
    gbar := G
    ψ := fun y ↦ concatenate (flatten (C.N (fstCoord C.m 1 y))) (‖y‖ ^ ((C.β : ℝ) - 1) • y)
    f := f
    q := q
    p := p
    b := fun t ↦ (vel t).1
    v := fun t ↦ (vel t).2
    Y := Y
    Z := Z
    ePar := fun t ↦ Y t - -(Matrix.toEuclideanLin (G t.1)⁻¹ (q t))
    ePerp := fun t ↦ a t.1 • Z t - (-(a t.1)⁻¹ • p t)
    radius := fun _ _ ↦ rfl
    metric := ?_
    packet := fun _ _ ↦ rfl
    potential := fun _ _ ↦ rfl
    gradients := fun _ _ ↦ ⟨rfl, rfl⟩
    velocity := fun t ht ↦ chart_right_inv C (x t) ht.1.2.1 _
    polar := fun t ht ↦ ⟨rfl, smul_inv_smul₀ (show a t.1 ≠ 0 from ht.1.1.2.ne') _⟩
    errors := fun _ _ ↦ ⟨(add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩ }
  intro y _ w s
  simp [G, diagonal, fstCoord_concat, last_concat]

#print axioms diagonal
#print axioms chart_right_inv
#print axioms canonicalField
end DefinableGradient.Polar
