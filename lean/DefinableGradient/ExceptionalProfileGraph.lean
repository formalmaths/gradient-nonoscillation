module

public import DefinableGradient.ExceptionalProfileFilter

/-! # The reference graph and its lifted coordinates -/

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

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph), the exact domain E'. -/
def graphDomain : Set (Point (C.m + 1)) :=
  {q | base C.m q ∈ C.U ∧ C.a (base C.m q) ∈ Ioc (0 : ℝ) 1 ∧
    height C.m q ∈ Icc (-1 : ℝ) 1}

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph), the reference map γ. -/
def gamma (p e : Point C.k) (q : Point (C.m + 1)) : Point (dim C.m C.k) :=
  concatenate (base C.m q) (height C.m q • e +
    Polar.project e (C.h (base C.m q) + C.a (base C.m q) • p))

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph), evaluation in product coordinates. -/
theorem gamma_cat (p e : Point C.k) (y : Point C.m) (r : ℝ) :
    gamma C p e (concatenate y (singletonCoord r)) =
      concatenate y (r • e + Polar.project e (C.h y + C.a y • p)) := by
  rw [gamma,show base C.m (concatenate y (singletonCoord r)) = y from fstCoord_concat _ _,
    show height C.m (concatenate y (singletonCoord r)) = r from Fin.append_right _ _ (0 : Fin 1)]

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph), choose Q on J
by extending the displayed map φ off 𝔘 with a constant value in E'. -/
theorem reference_map (he : ‖e‖ = 1)
    (hx : ∀ t ∈ C.J, concatenate (b t) (ζ t) = C.x t)
    (hf : IsTimeFilter C.J (refinement C K b v p e))
    (hg : good C b ∩ disk C K ∈ refinement C K b v p e) :
    ∃ Q : ℝ → Point (C.m + 1), MapsTo Q C.J (graphDomain C) ∧
      ∀ t ∈ good C b, Q t = concatenate (b t) (singletonCoord ⟪e,ζ t⟫) := by
  classical
  let φ := fun t ↦ concatenate (b t) (singletonCoord ⟪e,ζ t⟫)
  have hφ : MapsTo φ (good C b) (graphDomain C) := by
    intro t ht
    have hj := C.time.domain C.visits.1 ht.1
    have hs := C.flow.domain (C.flow.range hj)
    rw [Metric.mem_ball,dist_zero_right,← hx _ hj] at hs
    have hz : ‖ζ t‖ ≤ ‖concatenate (b t) (ζ t)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hu := abs_real_inner_le_norm e (ζ t)
    rw [he,one_mul] at hu
    change base C.m (φ t) ∈ C.U ∧ _
    rw [show base C.m (φ t) = b t from fstCoord_concat _ _,
      show height C.m (φ t) = ⟪e,ζ t⟫ from Fin.append_right _ _ (0 : Fin 1)]
    exact ⟨ht.2.1,⟨C.width.2.1 _ ht.2.1,ht.2.2⟩,
      abs_le.mp (hu.trans (hz.trans (hs.le.trans C.flow.hε.2)))⟩
  obtain ⟨s,hs⟩ := Set.ne_empty_iff_nonempty.mp (show good C b ∩ disk C K ≠ ∅ by
    exact fun h ↦ hf.proper (h ▸ hg))
  refine ⟨fun t ↦ if t ∈ good C b then φ t else φ s,?_,fun t ht ↦ ite_eq_left ht⟩
  intro t _
  by_cases h : t ∈ good C b
  · simpa only [h,ite_true] using hφ h
  · simpa only [h,ite_false] using hφ hs.1

#print axioms graphDomain
#print axioms gamma
#print axioms gamma_cat
#print axioms reference_map

end DefinableGradient.NormalChart.ExceptionalProfile
