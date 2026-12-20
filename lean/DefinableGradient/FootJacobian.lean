module

public import DefinableGradient.FootProduct

/-! # Jacobian of the rescaled foot equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {y s : Point C.m} {z : Point C.k}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac), differentiate 𝓡 with
respect to its final slot. All the coordinates in the jet stay in 𝓥. -/
theorem last_deriv (hy : y ∈ C.U) (z : Point C.k) {u} (hu : u ∈ C.U) :
    let w := (C.a y)⁻¹ • (C.P u - C.P y)
    HasFDerivAt (fun x ↦ C.𝓡 (y, C.a y, gradient C.a y, z, x))
      ((chartAction ((jacobian C.P y)ᵀ + vecMulVec (gradient C.a y).ofLp w.ofLp)).comp
        ((chartAction (C.M (C.P y))).comp ((C.a y)⁻¹ • fderiv ℝ C.P u))) u := by
  have hd := ((graph_regular C).1.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt
    (by norm_num)
  have hw := (hd.hasFDerivAt.sub_const (C.P y)).const_smul (C.a y)⁻¹
  have h := chord_product hw (jacobian C.P y) (C.M (C.P y)) (gradient C.a y) (1 - ‖z‖ ^ 2)
    (Freezing.symmetric C.toNormal hy)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [C.base.1.mem_nhds hu] with x hx
  have hν : (y, C.a y, gradient C.a y, z, x) ∈ C.𝓥 := by
    rw [C.jetDomain]
    exact ⟨hy,C.width.2.1 _ hy,mem_univ _,mem_univ _,hx⟩
  obtain ⟨hw',hg,hr⟩ := C.jet _ _ _ _ _ hν
  rw [hg,hw',C.frozen hy,rectangular_action] at hr
  exact hr

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac), the first equality by
the chain rule for s ↦ y + a(y)s. -/
theorem jac_scale
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hy : y ∈ base C) (z : Point C.k) (hs : s ∈ displacements C) :
    jacobian (fun t ↦ residual C ι ((y, z), t)) s =
      C.a y • C.Du (ι (y, z, shift C y s)) := by
  have hu := (domain C).2.2 y hy s hs
  have hd := last_deriv C hy.1 z hu
  have hg : HasFDerivAt (shift C y) (C.a y • ContinuousLinearMap.id ℝ (Point C.m)) s :=
    ((hasFDerivAt_id s).const_smul (C.a y)).const_add y
  have he := (hd.comp s hg).congr_of_eventuallyEq
    (f₁ := fun t ↦ residual C ι ((y, z), t)) (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
      simp only [residual,hi _ hy.1 _ _ ((domain C).2.2 y hy t ht),Function.comp_apply])
  rw [hi _ hy.1 z _ hu]
  apply Matrix.toEuclideanLin.injective
  ext1 b
  simp only [Disk.Du,jacobian,map_smul,LinearMap.smul_apply,LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.coe_coe,he.fderiv,hd.fderiv,ContinuousLinearMap.comp_apply,
    show (C.a y • ContinuousLinearMap.id ℝ (Point C.m)) b = C.a y • b from rfl]

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac), both matrix equalities
on the open base and the enlarged disk, including the closed ball in s. -/
theorem jac
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hy : y ∈ base C) (hz : z ∈ enlarged C) (hs : s ∈ closedUnit C) :
    let u := shift C y s
    let w := chord C ι ((y, z), s)
    let J := jacobian (fun t ↦ residual C ι ((y, z), t)) s
    J = C.a y • C.Du (ι (y, z, u)) ∧
    C.a y • C.Du (ι (y, z, u)) =
      ((jacobian C.P y)ᵀ + vecMulVec (gradient C.a y).ofLp w.ofLp) *
        C.𝓜 y * jacobian C.P u := by
  have hs' : s ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hs
  have hu := (domain C).2.2 y hy s hs'
  have hd := last_deriv C hy.1 z hu
  have hw := (equations C ι hi (p := ((y,z),s)) ⟨⟨hy,hz⟩,hs'⟩).1
  refine ⟨jac_scale C ι hi hy z hs',?_⟩
  dsimp only at hw ⊢
  rw [hi y hy.1 z _ hu,hw,C.frozen hy.1]
  apply Matrix.toEuclideanLin.injective
  ext1 b
  rw [rectangular_action,rectangular_action]
  simp only [Disk.Du,jacobian,map_smul,LinearMap.smul_apply,LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.coe_coe,hd.fderiv,ContinuousLinearMap.comp_apply,
    show ((C.a y)⁻¹ • fderiv ℝ C.P (shift C y s)) b =
      (C.a y)⁻¹ • fderiv ℝ C.P (shift C y s) b from rfl,
    smul_inv_smul₀ (C.width.2.1 _ hy.1).ne']
  rfl

#print axioms last_deriv
#print axioms jac_scale
#print axioms jac

end DefinableGradient.NormalChart.Foot
