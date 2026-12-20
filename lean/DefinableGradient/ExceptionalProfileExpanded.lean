module

public import DefinableGradient.ExceptionalProfileError

/-! # The expanded definable test for every lifted point -/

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
  {Q : ℝ → Point (C.m + 1)}
open ScalarCounts

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-expanded-test).
Intersect the test supplied by 3.33 with the half-aperture test and
the two late sets from 3.33 and the profile approximation. -/
theorem expanded (he : ‖e‖ = 1) (hH : 1 ≤ H)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ disk C K ⊆ good C b ∧
      ∀ t ∈ D ∩ disk C K, b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
        C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε)
    (hf : IsTimeFilter C.J (refinement C K b v p e))
    (hd : C.𝓓 ⊆ refinement C K b v p e)
    (herr : ∀ t ∈ good C b, Q t = concatenate (b t) (singletonCoord
      (⟪e,C.h (b t)⟫ + C.a (b t) * (⟪e,p⟫ + ⟪e,v t - p⟫))) ∧
      ‖C.x t - gamma C p e (Q t)‖ = C.a (b t) * ‖Polar.project e (v t - p)‖) :
    ∀ E : Set (Point (C.m + 1)), C.S.DefSet E →
      ∃ Y ∈ refinement C K b v p e, ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ flag : Bool,
        Y ⊆ test C K b v p e (1/2) (fun _ ↦ 0) ∧
        (dimension E < ((C.m + 1 : ℕ) : EReal) → flag = false) ∧
        ∀ t ∈ Y, ∀ q : Point (C.m + 1), ‖q - Q t‖ ≤ κ * C.a (C.B t) * ⟪e,v t - p⟫ →
          0 < ⟪e,v t - p⟫ ∧ (q ∈ E ↔ flag = true) := by
  intro E hE
  let Y := fun y s ↦ concatenate y
    (singletonCoord (⟪e,C.h y⟫ + C.a y * (⟪e,p⟫ + s)))
  obtain ⟨D,hD,θ,hθ,κ,hκ,flag,f,hdef,hmap,_,hlim,hthin,hlabel⟩ :=
    vertical_original C p e H hH he E hE Y (fun _ _ _ ↦ rfl)
  obtain ⟨V,hV,_,hbound⟩ := ha 1 zero_lt_one
  have h₁ := test_mem C K b v p e hθ (show f ∈ cutoffs C from ⟨hdef,hmap,hlim⟩)
  have h₂ := test_mem C K b v p e
    (show (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num) (zero_cutoff C)
  refine ⟨_,hf.inter h₂ (hf.inter h₁ (hd (C.time.inter hD hV))),
    κ,hκ,flag,inter_subset_left,hthin,?_⟩
  rintro t ⟨ht,ht',hdt,hvt⟩ q hq
  have hg := ht.1.1
  have hh := (hbound _ ⟨hvt,ht.1.2⟩).1
  rw [Metric.mem_closedBall,dist_eq_norm] at hh
  refine ⟨ht.2.1,hlabel t hdt _ hg.2.1 _ ⟨ht.2.1,ht'.2.2.1⟩ q ht'.2.1 hh ?_⟩
  rw [(herr t hg).1] at hq
  exact hq

#print axioms expanded

end DefinableGradient.NormalChart.ExceptionalProfile
