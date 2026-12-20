module

public import DefinableGradient.SphereFieldCovector

/-! # Angular differentiation and the projected covector -/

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

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-covector). Varying the
angular input before projection gives the radial factor s. -/
theorem vertical (hp : p ∈ sphere C) :
    gradient (fun z ↦ L.f (p.1,z)) p.2 =
      p.1 (Fin.last C.m) • last C.m C.k.val (covector C p) := by
  have ht : chartPoint C p ∈ C.T := hp.1.2.1
  have hΩ : C.Φ (chartPoint C p) ∈ C.Ω := hp.1.2.2
  have h₁ := (C.chart.1.contDiffAt (C.tube.2.1.mem_nhds ht)).differentiableAt one_ne_zero
  have h₂ := (C.flow.regular.contDiffAt (C.flow.openDomain.mem_nhds hΩ)).differentiableAt
    one_ne_zero
  let s := p.1 (Fin.last C.m)
  let b := fstCoord C.m 1 p.1
  have hb := (hasFDerivAt_const (𝕜 := ℝ) b p.2).prodMk ((hasFDerivAt_id p.2).const_smul s)
  have he := ((h₂.comp _ h₁).hasFDerivAt.comp p.2 hb).congr_of_eventuallyEq
    (f₁ := fun z ↦ L.f (p.1,z)) (by
      have ht : Continuous (fun z : Point C.k ↦ (p.1,z)) := continuous_const.prodMk continuous_id
      filter_upwards [ht.continuousAt ((disk_open C).2.mem_nhds hp.1)] with z hz
      rw [L.potential _ hz,L.radius _ hz.1]
      rfl)
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left,he.fderiv]
  change fderiv ℝ (C.F ∘ C.Φ) (chartPoint C p) (0,s • e) = _
  rw [← covector_pair C hp.1]
  let v := covector C p
  have hpair (x : Point (C.m + C.k.val)) :
      ⟪x,concatenate (0 : Point C.m) (s • e)⟫ = ⟪s • last C.m C.k.val x,e⟫ := by
    nth_rw 1 [← split_coords (n := C.m) (m := C.k.val) x]
    rw [Barrier.inner_concat,inner_zero_right,zero_add,real_inner_smul_right,real_inner_smul_left]
  exact hpair v

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-covector). Both
components of the transformed covector, with the inverse radius in
the projected component. -/
theorem split_covector (hp : p ∈ sphere C) :
    split C.m p.2 (covector C p) = (L.q p,(p.1 (Fin.last C.m))⁻¹ • L.p p) := by
  refine Prod.ext (q_eq C L hp) ?_
  have hs : 0 < p.1 (Fin.last C.m) := hp.1.1.2
  have he (v : Point C.k) : project p.2 (p.1 (Fin.last C.m) • v) =
      p.1 (Fin.last C.m) • project p.2 v := by
    rw [project,project,real_inner_smul_right,smul_sub,smul_smul]
  rw [(L.gradients p hp).2,vertical C L hp,he,inv_smul_smul₀ hs.ne']
  rfl

#print axioms vertical
#print axioms split_covector

end DefinableGradient.Polar.Comparison
