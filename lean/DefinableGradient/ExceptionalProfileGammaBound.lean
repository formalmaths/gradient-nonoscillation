module

public import DefinableGradient.ExceptionalProfileGammaDef
public import DefinableGradient.BarrierLevelPoint

/-! # The inverse is nonexpansive and the image is bounded -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {b : ℝ → Point C.m} {ζ v : ℝ → Point C.k}
open Visits
open Exceptional Blocks
variable {p e : Point C.k} {𝓐 : Set (Set (Point (dim C.m C.k)))}
  {w : ℕ → Point C.k} {f g : Point C.m → ℝ} {θ : ℝ}
open ScalarCounts

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph). The axial component of
the last k coordinates is exactly the height, giving the squared distance bound. -/
theorem gamma_distance (p : Point C.k) (he : ‖e‖ = 1) (q r : Point (C.m + 1)) :
    ‖base C.m q - base C.m r‖ ^ 2 + |height C.m q - height C.m r| ^ 2 ≤
      ‖gamma C p e q - gamma C p e r‖ ^ 2 ∧ dist q r ≤ dist (gamma C p e q) (gamma C p e r) := by
  let z := fun u ↦ height C.m u • e +
    Polar.project e (C.h (base C.m u) + C.a (base C.m u) • p)
  have hz (u) : ⟪e,z u⟫ = height C.m u := by
    simp only [z,Polar.project,inner_add_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one,sub_self,add_zero]
  have h := abs_real_inner_le_norm e (z q - z r)
  rw [inner_sub_right,hz,hz,he,one_mul] at h
  have hh : ‖base C.m q - base C.m r‖ ^ 2 + |height C.m q - height C.m r| ^ 2 ≤
      ‖gamma C p e q - gamma C p e r‖ ^ 2 := by
    change _ ≤ ‖concatenate (base C.m q) (z q) - concatenate (base C.m r) (z r)‖ ^ 2
    rw [Fourth.cat_sub,Fourth.norm_cat]
    exact add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg _) h 2)
  refine ⟨hh,?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have heq := Fourth.norm_cat (base C.m q - base C.m r)
    (singletonCoord (height C.m q) - singletonCoord (height C.m r))
  rw [← Fourth.cat_sub,reconstruct,reconstruct,
    EuclideanSpace.norm_sq_eq (singletonCoord _ - _),Fin.sum_univ_one,Real.norm_eq_abs] at heq
  exact heq.trans_le hh

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph), bound γ on all of E'
using the unit bounds on the position, width and height. -/
theorem gamma_bounded (p : Point C.k) (he : ‖e‖ = 1) :
    Bornology.IsBounded (gamma C p e '' graphDomain C) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1 + (1 + (1 + ‖p‖)),?_⟩
  rintro _ ⟨q,hq,rfl⟩
  let y := base C.m q
  have hy : y ∈ C.U := hq.1
  have hb := C.position.1 hy
  rw [Metric.mem_ball,dist_zero_right,C.position.2 _ hy] at hb
  have h := hb.le.trans C.flow.hε.2
  have hh : ‖C.h y‖ ≤ 1 := by
    suffices hle : ‖C.h y‖ ≤ ‖concatenate y (C.h y)‖ from hle.trans h
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ha : ‖C.a y • p‖ ≤ ‖p‖ := by
    rw [norm_smul,Real.norm_of_nonneg hq.2.1.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hq.2.1.2
  let z := C.h y + C.a y • p
  have hp : ‖Polar.project e z‖ ≤ 1 + ‖p‖ := by
    have hz : ‖z‖ ≤ 1 + ‖p‖ := (norm_add_le _ _).trans (add_le_add hh ha)
    exact (le_of_sq_le_sq (Barrier.tangential_projection_bound he z) (norm_nonneg _)).trans hz
  have hr : ‖height C.m q • e‖ ≤ 1 := by
    rw [norm_smul,he,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr hq.2.2
  let x := height C.m q • e + Polar.project e z
  have hx : ‖x‖ ≤ 1 + (1 + ‖p‖) := (norm_add_le _ _).trans (add_le_add hr hp)
  refine le_trans ?_ (add_le_add ((Fourth.norm_first y (C.h y)).trans h) hx)
  change ‖concatenate y x‖ ≤ ‖y‖ + ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Fourth.norm_cat]
  nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg x)]

#print axioms gamma_distance
#print axioms gamma_bounded

end DefinableGradient.NormalChart.ExceptionalProfile
