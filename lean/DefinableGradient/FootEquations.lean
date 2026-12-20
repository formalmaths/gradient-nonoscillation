module

public import DefinableGradient.FootDomain
public import DefinableGradient.FrameRegular

/-! # Expansion of the disk equations at the rescaled parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jet), evaluate the two defining
equations at the shifted point in the open product. -/
theorem equations
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {p} (hp : p ∈ box C) :
    let y := p.1.1
    let z := p.1.2
    let s := p.2
    let w := chord C ι p
    w = (C.a y)⁻¹ • (C.P (shift C y s) - C.P y) ∧
    residual C ι p = chartAction (jacobian C.P y)ᵀ (chartAction ((C.M ∘ C.P) y) w) -
      ((2 : ℝ)⁻¹ * (1 - ‖z‖ ^ 2 - ⟪w, chartAction ((C.M ∘ C.P) y) w⟫)) • gradient C.a y := by
  rcases p with ⟨⟨y,z⟩,s⟩
  have hy : y ∈ C.U := hp.1.1.1
  have hu := (domain C).2.2 y hp.1.1 s hp.2
  have hv : (y, C.a y, gradient C.a y, z, shift C y s) ∈ C.𝓥 := by
    rw [C.jetDomain]
    exact ⟨hy,C.width.2.1 _ hy,mem_univ _,mem_univ _,hu⟩
  obtain ⟨hw,hg,hr⟩ := C.jet _ _ _ _ _ hv
  rw [hg,C.frozen hy,rectangular_action] at hr
  dsimp only [chord,residual]
  rw [hi _ hy _ _ hu]
  exact ⟨hw,hr⟩

/-- Lemma 3.13 (nri:glorder:dual), evaluation at s = 0 used in
eq:disk:contraction and for the fixed unit boundary. -/
theorem center
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {y} (hy : y ∈ base C) {z} (hz : z ∈ enlarged C) :
    residual C ι ((y, z), 0) = ((2 : ℝ)⁻¹ * (‖z‖ ^ 2 - 1)) • gradient C.a y := by
  have h : ((y, z), 0) ∈ box C := ⟨⟨hy,hz⟩,Metric.mem_ball_self two_pos⟩
  obtain ⟨hw,hr⟩ := equations C ι hi h
  rw [hr,hw]
  simp only [shift,smul_zero,add_zero,sub_self,map_zero,inner_zero_left,sub_zero,zero_sub]
  rw [← neg_smul,show -(2⁻¹ * (1 - ‖z‖ ^ 2)) = (2 : ℝ)⁻¹ * (‖z‖ ^ 2 - 1) by ring]

#print axioms equations
#print axioms center

end DefinableGradient.NormalChart.Foot
