module

public import DefinableGradient.ExceptionalProfileTests

/-! # Blocks in every cone test -/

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

set_option maxHeartbeats 500000 in
-- Keep the quantitative supremum and both approximation errors together.
/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-cone-block).
Every member of the refined family contains a bad block for each prescribed count. -/
theorem cone_block (hs : Secants A (bad C.J (disk C K) C.𝓓 C.x 𝓐 (profile C) K) w p e)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ disk C K ⊆ good C b ∧
      ∀ t ∈ D ∩ disk C K, b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
        C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε) :
    ∀ W ∈ refinement C K b v p e, ∀ l : ℕ+, ∃ I, IsBlock C.J I ∧ I ⊆ disk C K ∧
      I ∉ PieceBlocks C.J C.x 𝓐 l ∧ I ⊆ W := by
  rintro W ⟨_,X,hX,θ,hθ,f,hf,hsub⟩ l
  obtain ⟨i,α,hα,hcone⟩ := cone hs hθ
  obtain ⟨D,hD,hg,hd⟩ := ha _ (half_pos hα.1)
  have ht := C.time.inter hX (C.time.inter hD (hf.2.2 _ hα.1))
  have hpos : 0 < 2 + 2 * ‖A‖ := by positivity
  have hε := div_pos hα.1 hpos
  obtain ⟨I,hI,hL,hbad,hT,hclose⟩ := (hs.2.1 i).1.2 _ ht l _ hε
  have hb : BddAbove ((fun t ↦ ‖profile C t - w i‖) '' I) := by
    refine ⟨K + ‖w i‖,?_⟩
    rintro _ ⟨t,hti,rfl⟩
    have hu : ‖profile C t‖ ≤ K := by
      simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using (hL hti).2
    exact (norm_sub_le _ _).trans (add_le_add_left hu _)
  refine ⟨I,hI,hL,hbad,?_⟩
  intro t hti
  have ht' := hT hti
  have hdl : t ∈ D ∩ disk C K := ⟨ht'.2.1,hL hti⟩
  have hcut : f (C.B t) < α := by
    have h := ht'.2.2.2
    rw [Function.comp_apply,sub_zero,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans_lt h
  have hx : ‖profile C t - w i‖ < α / (2 + 2 * ‖A‖) :=
    (le_csSup hb (mem_image_of_mem _ hti)).trans_lt hclose
  have hy : ‖toEuclideanLin A (profile C t) - toEuclideanLin A (w i)‖ ≤ α / 2 := by
    rw [← map_sub]
    refine (l2_opNorm_mulVec A (profile C t - w i).ofLp).trans ?_
    linarith [(lt_div_iff₀ hpos).mp hx,norm_nonneg (profile C t - w i)]
  have hv : ‖v t - toEuclideanLin A (w i)‖ < α := by
    have h := norm_sub_le (v t - toEuclideanLin A (profile C t))
      (toEuclideanLin A (w i) - toEuclideanLin A (profile C t))
    rw [sub_sub_sub_cancel_right,norm_sub_rev (toEuclideanLin A (w i))] at h
    exact h.trans_lt ((add_lt_add_of_lt_of_le (hd _ hdl).2.2 hy).trans_eq (add_halves α))
  have h := hcone _ hv
  exact hsub ⟨ht'.1,⟨hg hdl,hL hti⟩,hcut.trans h.1,h.2⟩

#print axioms cone_block

end DefinableGradient.NormalChart.ExceptionalProfile
