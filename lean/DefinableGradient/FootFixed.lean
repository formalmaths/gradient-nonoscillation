module

public import DefinableGradient.FootBall

/-! # The unique fixed point at each parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable {m : ℕ} {f : Point m → Point m} {g : Mat m}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), the fixed points
of 𝔗 are exactly the zeros of f, since g is invertible. -/
theorem fixed_iff (hg : g.det ≠ 0) (s : Point m) : s = iterate g f s ↔ f s = 0 := by
  rw [eq_comm,iterate,sub_eq_self]
  constructor
  · intro h
    have he := congrArg (toEuclideanLin g) h
    change toEuclideanLin g (toEuclideanLin g⁻¹ (f s)) = _ at he
    rwa [← rectangular_action,mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg),
      Rotation.act_one,map_zero] at he
  · intro h
    rw [h,map_zero]

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), Banach's theorem
on the closed unit ball and the bound by twice the center displacement. -/
theorem fixed_point
    (hf : ∀ s ∈ Metric.closedBall (0 : Point m) 1, DifferentiableAt ℝ f s)
    (h₀ : ‖chartAction g⁻¹ (f 0)‖ ≤ 1 / 4)
    (hJ : ∀ s ∈ Metric.closedBall (0 : Point m) 1, ‖1 - g⁻¹ * jacobian f s‖ ≤ 1 / 2) :
    ∃ p ∈ Metric.closedBall (0 : Point m) 1,
      {s ∈ Metric.closedBall (0 : Point m) 1 | s = iterate g f s} = {p} ∧
      ‖p‖ ≤ 2 * ‖chartAction g⁻¹ (f 0)‖ ∧ 2 * ‖chartAction g⁻¹ (f 0)‖ ≤ 1 / 2 := by
  let D := Metric.closedBall (0 : Point m) 1
  obtain ⟨hl,hb⟩ := contract_ball hf h₀ hJ
  have hm : MapsTo (iterate g f) D D := by
    intro s hs
    rw [show D = Metric.closedBall (0 : Point m) 1 from rfl,Metric.mem_closedBall,dist_zero_right]
    exact (hb s hs).1.trans (hb s hs).2.le
  have hcon : ContractingWith (1 / 2) (hm.restrict (iterate g f) D D) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    change dist (iterate g f p) (iterate g f q) ≤ _ * dist p.val q.val
    rw [dist_eq_norm,dist_eq_norm]
    simpa [div_eq_mul_inv,mul_comm] using hl p p.property q q.property
  have hzero : (0 : Point m) ∈ D := Metric.mem_closedBall_self zero_le_one
  obtain ⟨p,hp,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hcon hzero (edist_ne_top _ _)
  have he : iterate g f p = p := hfix
  refine ⟨p,hp,?_,?_,by linarith⟩
  · ext s
    constructor
    · rintro ⟨hs,hs'⟩
      have h := hl s hs p hp
      rw [he,← hs'] at h
      exact mem_singleton_iff.mpr (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith)))
    · rintro h
      rw [mem_singleton_iff.mp h]
      exact ⟨hp,he.symm⟩
  · have h := hl p hp 0 hzero
    rw [he,sub_zero] at h
    have he₀ : ‖iterate g f 0‖ = ‖chartAction g⁻¹ (f 0)‖ := by rw [iterate,zero_sub,norm_neg]
    linarith only [h,he₀,norm_le_norm_sub_add p (iterate g f 0)]

#print axioms fixed_iff
#print axioms fixed_point

end DefinableGradient.NormalChart.Foot
