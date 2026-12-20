module

public import DefinableGradient.PolarTestSigned

/-! # The enlarged-ball slope dichotomy -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

/-- Lemma 4.4 (lem:polar-type, eq:polar-slope). Choose the signs on
the enlarged closed balls. A positive decision gives a strict minimum
by compactness. Otherwise all signed components are small together. -/
theorem slope (hw : W ∈ C.baseFamily) (ho : IsOpen W)
    (hd : C.S.DefScalar W a) (hc : ContDiffOn ℝ 1 a W)
    (hp : 0 < p) (hτ : 0 < τ) :
    ∃ G ∈ C.exterior, G ⊆ C.positiveTimes ∧ ∀ t ∈ G,
      ball C t p ⊆ W ∧
      ((∀ x ∈ ball C t p, ‖fderiv ℝ a x‖ ≤ (C.m + 1 : ℝ) * τ) ∨
        ∃ i : Fin C.m, ∃ v : Point C.m,
        (v = EuclideanSpace.basisFun (Fin C.m) ℝ i ∨
         v = -EuclideanSpace.basisFun (Fin C.m) ℝ i) ∧
        ∃ l, IsLeast (D a v '' ball C t p) l ∧ τ < l) := by
  let e := EuclideanSpace.basisFun (Fin C.m) ℝ
  by_cases h : ∃ i, ∃ v, (v = e i ∨ v = -e i) ∧ {x ∈ W | τ < D a v x} ∈ C.baseFamily
  · obtain ⟨i,v,hv,he⟩ := h
    refine ⟨_,base_ball C he hp,sep_subset _ _,?_⟩
    intro t ht
    have hs : ball C t p ⊆ W := fun _ h ↦ (ht.2 h).1
    have hρ : 0 < C.ρ t := ht.1.2
    have hn : (ball C t p).Nonempty :=
      ⟨C.B t,Metric.mem_closedBall_self (mul_pos hp hρ).le⟩
    have hcont : ContinuousOn (D a v) (ball C t p) :=
      ((hc.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const).mono hs
    obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn hn hcont
    refine ⟨hs,.inr ⟨i,v,hv,D a v x,⟨mem_image_of_mem _ hx,?_⟩,(ht.2 hx).2⟩⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmin hy
  · have ht := (exterior_original C).1
    have h₁ := common C (P := fun i t ↦ ∀ x ∈ ball C t p, D a (e i) x ≤ τ)
      (fun i ↦ small_side C hw ho hd hc hp (e i) (fun hv ↦ h ⟨i,_,.inl rfl,hv⟩))
    have h₂ := common C (P := fun i t ↦ ∀ x ∈ ball C t p, D a (-e i) x ≤ τ)
      (fun i ↦ small_side C hw ho hd hc hp (-e i) (fun hv ↦ h ⟨i,_,.inr rfl,hv⟩))
    refine ⟨_,ht.1.inter (base_ball C hw hp) (ht.1.inter h₁ h₂),
      fun _ h ↦ h.1.1,?_⟩
    intro t h
    refine ⟨h.1.2,.inl (fun x hx ↦ operator_bound C hτ ?_)⟩
    intro i
    have hl := h.2.2.2 i x hx
    rw [D,map_neg,neg_le] at hl
    exact abs_le.mpr ⟨hl,h.2.1.2 i x hx⟩

#print axioms slope

end DefinableGradient.Excursions.PolarTests
