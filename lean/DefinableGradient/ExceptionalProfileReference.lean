module

public import DefinableGradient.ExceptionalProfileClear

/-! # The previous-rank reference from an exceptional secant -/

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

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-finite-exceptional).
Construct the reference of dimension m+1 from the limiting secant.
In particular both the refinement and the bad blocks are produced here. -/
theorem lift {j : ℕ+} (hj : j.val + 1 = C.k.val) (hH : 1 ≤ H)
    (hx : ∀ t ∈ C.J, concatenate (b t) (ζ t) = C.x t)
    (hv : ∀ t ∈ C.J ∩ b ⁻¹' C.U, C.a (b t) • v t = ζ t - C.h (b t))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ disk C K ⊆ good C b ∧
      ∀ t ∈ D ∩ disk C K, b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
        C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε)
    (hs : Secants A (bad C.J (disk C K) C.𝓓 C.x 𝓐 (profile C) K) w p e) :
    RefinedReference C.S (dim C.m C.k) j C.J (disk C K) C.𝓓 C.x 𝓐 := by
  have he : ‖e‖ = 1 := hs.1
  obtain ⟨hf,hd,hg⟩ := refined_time C hs ha
  obtain ⟨Q,hQ,hq⟩ := reference_map C he hx hf hg
  have herr := graph_error C p hx hv hq
  have ht := expanded C he hH ha hf hd herr
  have hc := complete_type C hf ht
  obtain ⟨hzero,hclear⟩ := cleared C hf hd (distance C ht) (error_bound C ha hf hd herr)
  refine ⟨_,hd,?_,cone_block C hs ha⟩
  have hm : (dim C.m C.k).val - j.val = C.m + 1 := by
    change C.m + C.k.val - j.val = C.m + 1
    omega
  rw [hm]
  refine ⟨graphDomain C,gamma C p e,Q,fun t ↦ ‖C.x t - gamma C p e (Q t)‖,hf,
    domain_def C,gamma_bounded C p he,?_,gamma_def C p e,
    ⟨1,zero_le_one,?_⟩,hQ,hc,fun _ _ ↦ norm_nonneg _,hclear,hzero,?_⟩
  · intro a _ b' _ hab
    have h := (gamma_distance C p he a b').2
    rw [hab,dist_self] at h
    exact dist_le_zero.mp h
  · intro a _ b' _
    rw [one_mul]
    exact (gamma_distance C p he a b').2
  · exact hf.upward hf.self_mem (fun _ h ↦ ⟨h,le_rfl⟩) (fun _ h ↦ h.1)

#print axioms lift

end DefinableGradient.NormalChart.ExceptionalProfile
