module

public import DefinableGradient.PolarTestSegment

/-! # Convergence and the signed polar derivative tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {A Y : Set (Point (C.m + 1))} {j : Point (C.m + 1) → ℝ}
    {e : Point (C.m + 1)} {ε σ t : ℝ}

/-- Lemma 4.4 (lem:polar-type, eq:polar-segment). Lemma 3.5
gives the scalar limit and the ε/16 test in the polar family. -/
theorem scalar_limit {E} (he : E ∈ C.polarFamily) {f : Point (C.m + 1) → ℝ}
    (hb : Bornology.IsBounded (f '' E)) (hd : C.S.DefScalar E f) :
    ∃ p : ℝ, ∀ ε : ℝ, 0 < ε → {z ∈ E | |f z - p| < ε / 16} ∈ C.polarFamily := by
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hb
  have hnorm (v : Point 1) : ‖v‖ = |v 0| := by
    rw [← Real.norm_eq_abs,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq,Fin.sum_univ_one]
  have hb' : Bornology.IsBounded ((singletonCoord ∘ f) '' E) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hnorm,← Real.norm_eq_abs]
    exact hK _ (mem_image_of_mem f hz)
  obtain ⟨p,hp⟩ := (complete C).convergence (q := ⟨1,one_pos⟩) he (singletonCoord ∘ f) hb' hd
  change Point 1 at p
  refine ⟨p 0,?_⟩
  intro ε hε
  have hr : 0 < ε/16 := by positivity
  let B := E ∩ (singletonCoord ∘ f) ⁻¹' Metric.ball p (ε/16)
  have hB : B ∈ C.polarFamily := by
    obtain ⟨V,hv,h⟩ := hp _ (half_pos hr)
    refine (complete C).supersets E he V hv B (inter_subset_left.trans he.1)
      (C.S.defSet_ball_preimage hd p _ hr) ?_
    rintro z ⟨hz,hz'⟩
    refine ⟨hz,Metric.mem_ball.mpr ?_⟩
    change Point (C.m + 1) at z
    erw [dist_eq_norm]
    exact (h z hz hz').trans_lt (by rw [mul_one]; exact half_lt_self hr)
  have heq : B = {z ∈ E | |f z - p 0| < ε / 16} := by
    ext z
    change (z ∈ E ∧ singletonCoord (f z) ∈ Metric.ball p _) ↔ _
    erw [Metric.mem_ball,dist_eq_norm,hnorm]
    rfl
  exact heq ▸ hB

/-- Lemma 4.4 (lem:polar-type, it:polar-gradient). Definability
of the large signed weighted partial derivative test Y. -/
theorem large_def (ho : IsOpen A) (hd : C.S.DefScalar A j)
    (hc : ContDiffOn ℝ 1 j A) (e : Point (C.m + 1)) (σ ε : ℝ) :
    C.S.DefSet {z ∈ A | ε ≤ z (Fin.last C.m) * (σ * D j e z)} := by
  have hD := D_def (Nat.succ_pos _) ho hd hc.differentiableOn_one e
  have ht := exists_real (Nat.succ_pos C.m) (P := fun z r ↦
    (z ∈ A ∧ r = D j e z) ∧ ε ≤ z (Fin.last C.m) * (σ * r))
    ((ScalarCounts.value_test (Nat.succ_pos _) hD (first _ 1) (second _ 1 0)).conj
      ((Formula.const ε).le (((coord (Fin.last C.m)).lift 1).mul
        ((Formula.const σ).mul (second _ 1 0))) C.S))
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨r,⟨hz,rfl⟩,hr⟩
    exact ⟨hz,hr⟩
  exact fun hz ↦ ⟨_,⟨hz.1,rfl⟩,hz.2⟩

#print axioms scalar_limit
#print axioms large_def

end DefinableGradient.Excursions.PolarTests
