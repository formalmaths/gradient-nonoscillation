module

public import DefinableGradient.FootBranch

/-! # Construction of the implicit solution on the enlarged disk -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), the definable C²
solution on the enlarged disk, with the original uniform constants. -/
theorem solution
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ V ∈ C.family, IsOpen V ∧ V ⊆ base C ∧
    (∀ y ∈ V, ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H) ∧
    ∃ W ∈ C.family, IsOpen W ∧ W ⊆ V ∧ ∃ ψ : Point C.m × Point C.k → Point C.m,
      DefPairMap C.S (W ×ˢ enlarged C) ψ ∧ ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C) ∧
      ∀ x ∈ W ×ˢ enlarged C,
        {s ∈ closedUnit C | s = iterate (C.g x.1) (fun t ↦ residual C ι (x, t)) s} = {ψ x} ∧
        (∀ s ∈ closedUnit C, residual C ι (x, s) = 0 ↔ s = ψ x) ∧
        ‖ψ x‖ ≤ 2 * ‖chartAction (C.g x.1)⁻¹ (residual C ι (x, 0))‖ ∧
        2 * ‖chartAction (C.g x.1)⁻¹ (residual C ι (x, 0))‖ ≤ 1 / 2 ∧
        (jacobian (fun t ↦ residual C ι (x, t)) (ψ x)).det ≠ 0 ∧
        ‖(jacobian (fun t ↦ residual C ι (x, t)) (ψ x))⁻¹‖ ≤ 2 * H := by
  obtain ⟨H,hH,V,hV,ho,hsub,hb⟩ := coefficients C
  obtain ⟨W,hW,hopen,hWV,ht⟩ := contraction C ι hi hV ho hb hH hsub
  have hs := hWV.trans hsub
  have hd (x) (hx : x ∈ W ×ˢ enlarged C) (s) (h : s ∈ closedUnit C) :
      DifferentiableAt ℝ (fun t ↦ residual C ι (x, t)) s := by
    have he : (x, s) ∈ box C :=
      ⟨⟨hs hx.1,hx.2⟩,Metric.closedBall_subset_ball one_lt_two h⟩
    have hf := ((regular C ι hi).1.contDiffAt ((open_box C).mem_nhds he)).differentiableAt
      (by norm_num)
    exact hf.comp s (differentiableAt_const x |>.prodMk differentiableAt_id)
  have hpt (x) (hx : x ∈ W ×ˢ enlarged C) :=
    fixed_point (hd x hx) (ht _ hx.1 _ hx.2).1 (ht _ hx.1 _ hx.2).2
  choose! ψ hmem hfixed hnorm hhalf using hpt
  have hp (x) (hx : x ∈ W ×ˢ enlarged C) := (hnorm x hx).trans (hhalf x hx)
  have he (x) (hx : x ∈ W ×ˢ enlarged C) (s) (h : s ∈ closedUnit C) :
      residual C ι (x, s) = 0 ↔ s = ψ x := by
    have hg := (Bands.graph_metric_pos C.toNormal (hW.1 hx.1)).isUnit
    have hn := ((isUnit_iff_isUnit_det _).mp hg).ne_zero
    rw [← fixed_iff (g := C.g x.1) (f := fun t ↦ residual C ι (x, t)) hn s]
    have hh := Set.ext_iff.mp (hfixed x hx) s
    exact ⟨fun hu ↦ hh.mp ⟨h,hu⟩,fun hu ↦ (hh.mpr hu).2⟩
  have hi' (x) (hx : x ∈ W ×ˢ enlarged C) :=
    neumann (parts C (hb _ (hWV hx.1))).2.2.1 ((ht _ hx.1 _ hx.2).2 _ (hmem x hx))
  exact ⟨H,hH,V,hV,ho,hsub,hb,W,hW,hopen,hWV,ψ,
    solution_def C ι hi hW hs he hmem,
    solution_regular C ι hi hopen hs he hp (fun x hx ↦ (hi' x hx).1),
    fun x hx ↦ ⟨hfixed x hx,he x hx,hnorm x hx,hhalf x hx,hi' x hx⟩⟩

#print axioms solution

end DefinableGradient.NormalChart.Foot
