module

public import DefinableGradient.ExceptionalProfileExpanded

/-! # Complete type, uniform wall distance and the graph error bound -/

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

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-expanded-test). Evaluate the
common label at Q itself, retaining exclusion of every thin definable set. -/
theorem complete_type (hf : IsTimeFilter C.J (refinement C K b v p e))
    (hex : ∀ E : Set (Point (C.m + 1)), C.S.DefSet E →
      ∃ Y ∈ refinement C K b v p e, ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ flag : Bool,
        Y ⊆ test C K b v p e (1/2) (fun _ ↦ 0) ∧
        (dimension E < ((C.m + 1 : ℕ) : EReal) → flag = false) ∧
        ∀ t ∈ Y, ∀ q : Point (C.m + 1), ‖q - Q t‖ ≤ κ * C.a (C.B t) * ⟪e,v t - p⟫ →
          0 < ⟪e,v t - p⟫ ∧ (q ∈ E ↔ flag = true)) :
    CompleteOpenType C.S C.J (refinement C K b v p e) C.J Q := by
  intro E hE
  obtain ⟨Y,hY,κ,hκ,flag,hs,hthin,h⟩ := hex E hE
  have heq (t) (ht : t ∈ Y) : Q t ∈ E ↔ flag = true := by
    have h₀ := hs ht
    have ha := C.width.2.1 _ (C.tube.1 (C.coords t h₀.1.1.1).1).1
    exact (h t ht (Q t) (by
      rw [sub_self,norm_zero]
      exact (mul_pos (mul_pos hκ.1 ha) h₀.2.1).le)).2
  have hno (hflag : flag = false) :
      C.J \ (C.J ∩ Q ⁻¹' E) ∈ refinement C K b v p e := by
    refine hf.upward hY ?_ sdiff_subset
    intro t ht
    exact ⟨hf.domain hY ht,fun hq ↦ Bool.false_ne_true (hflag.symm.trans ((heq _ ht).mp hq.2))⟩
  refine ⟨?_,fun hdim ↦ hno (hthin hdim)⟩
  cases hflag : flag with
  | false => exact Or.inr (hno hflag)
  | true => exact Or.inl (hf.upward hY (fun _ ht ↦
      ⟨hf.domain hY ht,(heq _ ht).mpr hflag⟩) inter_subset_left)

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-distance). A wall has false
label throughout each expanded ball, hence the infimum distance bound. -/
theorem distance (hex : ∀ E : Set (Point (C.m + 1)), C.S.DefSet E →
      ∃ Y ∈ refinement C K b v p e, ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ flag : Bool,
        Y ⊆ test C K b v p e (1/2) (fun _ ↦ 0) ∧
        (dimension E < ((C.m + 1 : ℕ) : EReal) → flag = false) ∧
        ∀ t ∈ Y, ∀ q : Point (C.m + 1), ‖q - Q t‖ ≤ κ * C.a (C.B t) * ⟪e,v t - p⟫ →
          0 < ⟪e,v t - p⟫ ∧ (q ∈ E ↔ flag = true)) :
    ∀ W : Set (Point (C.m + 1)), IsWall C.S W →
      ∃ Z ∈ refinement C K b v p e, ∃ κ ∈ Ioo (0 : ℝ) 1, Z ⊆ good C b ∧
        ∀ t ∈ Z, 0 < κ * C.a (C.B t) * ⟪e,v t - p⟫ ∧
          κ * C.a (C.B t) * ⟪e,v t - p⟫ ≤ Metric.infDist (Q t) W := by
  intro W hW
  obtain ⟨Y,hY,κ,hκ,flag,hs,hthin,h⟩ := hex W hW.2.2.1
  refine ⟨Y,hY,κ,hκ,fun _ ht ↦ (hs ht).1.1,?_⟩
  intro t ht
  have h₀ := hs ht
  have ha := C.width.2.1 _ (C.tube.1 (C.coords t h₀.1.1.1).1).1
  refine ⟨mul_pos (mul_pos hκ.1 ha) h₀.2.1,(Metric.le_infDist hW.1).mpr ?_⟩
  intro q hq
  rw [dist_comm,dist_eq_norm]
  by_contra! hlt
  exact Bool.false_ne_true ((hthin hW.2.2.2).symm.trans ((h _ ht q hlt.le).2.mp hq))

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-error-bound).
Intersect the zero-cutoff test with the late width comparison. -/
theorem error_bound (ha : ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ disk C K ⊆ good C b ∧
      ∀ t ∈ D ∩ disk C K, b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
        C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε)
    (hf : IsTimeFilter C.J (refinement C K b v p e))
    (hd : C.𝓓 ⊆ refinement C K b v p e)
    (herr : ∀ t ∈ good C b, Q t = concatenate (b t) (singletonCoord
      (⟪e,C.h (b t)⟫ + C.a (b t) * (⟪e,p⟫ + ⟪e,v t - p⟫))) ∧
      ‖C.x t - gamma C p e (Q t)‖ = C.a (b t) * ‖Polar.project e (v t - p)‖) :
    ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ D ∈ refinement C K b v p e, D ⊆ good C b ∧
      ∀ t ∈ D, ‖C.x t - gamma C p e (Q t)‖ ≤ 2 * θ * C.a (C.B t) * ⟪e,v t - p⟫ ∧
        2 * θ * C.a (C.B t) * ⟪e,v t - p⟫ ≤ 2 * θ * C.a (C.B t) := by
  intro θ hθ
  obtain ⟨V,hV,_,h⟩ := ha 1 zero_lt_one
  refine ⟨_,hf.inter (hd hV) (test_mem C K b v p e hθ (zero_cutoff C)),
    fun _ ht ↦ ht.2.1.1,?_⟩
  rintro t ⟨ht,hg,hs,hl,hp⟩
  have h₁ := C.width.2.1 _ (C.tube.1 (C.coords t hg.1.1).1).1
  have h₂ := (h t ⟨ht,hg.2⟩).2.1
  constructor
  · rw [(herr t hg.1).2]
    exact (mul_le_mul h₂ hp.le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hθ.1.le) h₁.le)
      (hl.trans hθ.2).le

#print axioms complete_type
#print axioms distance
#print axioms error_bound

end DefinableGradient.NormalChart.ExceptionalProfile
