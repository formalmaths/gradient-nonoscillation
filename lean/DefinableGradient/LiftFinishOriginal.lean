module

public import DefinableGradient.LiftFinishProduct

/-! # Lemma 4.11, triangular lift and bounded observations -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Sample WithLp

/-- Lemma 4.11 (nri:pk:lift). Use the same determinant selection for the
Cholesky factor, the retained jet window and the compactified observations. -/
theorem lift_original : LiftStatement := by
  intro C
  obtain ⟨U,hU,hs,ho,π,Y,υ,hd,hc,hw,hr⟩ := selection C
  let p := C.m + 1
  have hp : 0 < p := Nat.succ_pos _
  have hn (b) (hb : b ∈ U) : (Y b).det ≠ 0 := by
    intro h
    have h₁ := (hr b hb).2.1
    rw [h,abs_zero,mul_zero] at h₁
    exact (hr b hb).2.2.not_ge h₁
  let E := Cholesky.factor ∘ Y
  have ht (b) (hb : b ∈ U) : (E b).IsUpperTriangular ∧ ∀ i, 0 < E b i i :=
    Cholesky.triangular (hn b hb)
  have he (b) (hb : b ∈ U) : (E b)ᵀ * E b = (Y b)ᵀ * Y b := Cholesky.gram (hn b hb)
  have hY (b) (hb : b ∈ U) : Y b ∈ matrices C b :=
    fun j ↦ ⟨π j,υ j b,(hw j).2.2 hb,(hr b hb).1 j⟩
  have hdef := Cholesky.definable C.positiveDim hp hd hn
  have hC := Cholesky.smooth_factor hc hn
  have hcomp (b) (hb : b ∈ U) (v : Point p) :=
    gauge_comparison C (hU.1 hb) (hY b hb) (hr b hb).2.1 (he b hb) v
  obtain ⟨G,hG,hgo,hsub,hjet⟩ := jet_window C hU ho hC ht (fun b hb v ↦ by
    obtain ⟨h₁,h₂,h₃⟩ := hcomp b hb v
    exact ⟨h₁,h₂.trans_le h₃⟩) hdef
  let L := fun y ↦ E (base y) * C.proj y
  let Z := packet C π υ
  have hdG : C.S.DefMap G (flatten ∘ E) :=
    C.S.defMap_subset C.positiveDim (Nat.mul_pos hp hp) hdef hG.2.1 hsub
  have hL := lifted_product C hG (hC.mono hsub) hdG
  have hcov (y) (hy : y ∈ C.annulus) (hb : base y ∈ G) :=
    cover_at C hy (hY _ (hsub hb)) (hr _ (hsub hb)).2.1 (he _ (hsub hb))
  refine ⟨G,hG,hgo,E,L,Z,hC.mono hsub,hdG,hL.1,hL.2,(packet_contDiff C hU hw π).mono hsub,
    (packet_bounded C hw π).subset (image_mono hsub),
    C.S.defMap_subset C.positiveDim (Nat.mul_pos hp (Nat.succ_pos p))
      (packet_def C hU hw π) hG.2.1 hsub,hsub.trans hs,?_,?_,fun _ _ ↦ rfl,?_,?_,?_⟩
  · intro b hb
    exact Cholesky.det_positive (ht b (hsub hb)).1 (ht b (hsub hb)).2
  · intro b hb i j
    exact ⟨(ht b (hsub hb)).2 i,fun h ↦ (ht b (hsub hb)).1 h⟩
  · exact fun y hy hb l ↦ ⟨(hcov y hy hb).1,hjet _ hb l⟩
  · exact fun y hy hb ↦ (hcov y hy hb).2
  · intro y hy hb v
    exact (paid C hU ho hw hy (hsub hb) (hr _ (hsub hb)).1 (he _ (hsub hb)) v).2.2

#check @lift_original
#print axioms lift_original

end DefinableGradient.Lift
