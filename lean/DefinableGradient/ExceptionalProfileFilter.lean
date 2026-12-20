module

public import DefinableGradient.ExceptionalProfileBlock

/-! # The refined time filter -/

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

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-refinement), the tests themselves
belong to the refinement. -/
theorem test_mem (K : ℝ) (b : ℝ → Point C.m) (v : ℝ → Point C.k) (p e : Point C.k)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hf : f ∈ cutoffs C) :
    test C K b v p e θ f ∈ refinement C K b v p e :=
  ⟨fun _ h ↦ C.time.domain C.visits.1 h.1.1.1,C.J,C.time.self_mem,
    θ,hθ,f,hf,inter_subset_right⟩

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-refinement).
The bad blocks give properness. Take the smaller aperture and the larger
cutoff for intersections. -/
theorem refined_time (hs : Secants A (bad C.J (disk C K) C.𝓓 C.x 𝓐 (profile C) K) w p e)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ disk C K ⊆ good C b ∧
      ∀ t ∈ D ∩ disk C K, b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
        C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε) :
    IsTimeFilter C.J (refinement C K b v p e) ∧ C.𝓓 ⊆ refinement C K b v p e ∧
    good C b ∩ disk C K ∈ refinement C K b v p e := by
  have hh : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have he : C.𝓓 ⊆ refinement C K b v p e :=
    fun X hX ↦ ⟨C.time.domain hX,X,hX,_,hh,_,zero_cutoff C,inter_subset_left⟩
  refine ⟨⟨C.time.nonempty,C.time.isOpen,C.time.ordConnected,fun h ↦ h.1,?_,
    fun s hs ↦ he (C.time.tail s hs),?_,?_⟩,he,?_⟩
  · intro h
    obtain ⟨I,⟨s,_,t,_,hst,rfl⟩,_,_,hI⟩ := cone_block C hs ha _ h 1
    exact hI (left_mem_Icc.mpr hst)
  · rintro D E ⟨hd,X,hX,θ,hθ,f,hf,h₁⟩ ⟨he',Y,hY,r,hr,g,hg,h₂⟩
    refine ⟨inter_subset_left.trans hd,_,C.time.inter hX hY,min θ r,
      ⟨lt_min hθ.1 hr.1,(min_le_left _ _).trans_lt hθ.2⟩,_,max_cutoff C hf hg,?_⟩
    rintro t ⟨⟨hx,hy⟩,hm,hl,hu,hp'⟩
    have hm' := (C.tube.1 (C.coords t hm.1.1).1).1
    obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hl
    have hpos := (hf.2.1 hm').1.trans hl₁.le
    exact ⟨h₁ ⟨hx,hm,hl₁,(lt_min_iff.mp hu).1,
      hp'.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos)⟩,
      h₂ ⟨hy,hm,hl₂,(lt_min_iff.mp hu).2,
      hp'.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos)⟩⟩
  · rintro D E ⟨_,X,hX,θ,hθ,f,hf,h⟩ hDE hE
    exact ⟨hE,X,hX,θ,hθ,f,hf,h.trans hDE⟩
  · exact ⟨fun _ h ↦ C.time.domain C.visits.1 h.1.1,C.J,C.time.self_mem,
      _,hh,_,zero_cutoff C,fun _ h ↦ h.2.1⟩

#print axioms test_mem
#print axioms refined_time

end DefinableGradient.NormalChart.ExceptionalProfile
