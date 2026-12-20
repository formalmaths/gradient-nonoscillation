module

public import DefinableGradient.FrameSigns
public import DefinableGradient.ScalarVelocity
public import DefinableGradient.InverseCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The scalar differences and their partial derivatives in Lemma 2.53 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open Formula Minimum OMinimal NormalChart

variable {S : OMinimal} {m k : ℕ} {U W : Set (Point m)}
  {D O Q : Set (Point (m + 1))} {f : Point (m + 1) → Point k} {h : Point m → Point k}

/-- Lemma 2.53 (nri:s2:diff), the ith coordinate difference on the cylinder. -/
def coordDiff (f : Point (m + 1) → Point k) (h : Point m → Point k) (i : Fin k)
    (x : Point (m + 1)) : ℝ := f x i - h (fstCoord m 1 x) i

/-- Lemma 2.53 (nri:s2:diff), definability of the scalar difference on D,
including the point base. -/
theorem coordDiff_def (hd : ∀ x ∈ D, fstCoord m 1 x ∈ U) (hf : S.DefMap D f)
    (hh : S.DefMap U h) (i : Fin k) : S.DefScalar D (coordDiff f h i) := by
  have hk : 0 < k := Fin.pos i
  have h₁ := RankAux.coord_def (Nat.succ_pos _) hk hf i
  have h₂ : S.DefScalar U (fun u ↦ h u i) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact RankAux.point_def S U _
    exact RankAux.coord_def hm hk hh i
  let n := m + 1
  have hx := first n 1
  have hy := second n 1 0
  have hb := (first m 1).lift 1
  have ht : Test S (fun x : Point (n + 1) ↦ ∃ b : ℝ,
      (fstCoord m 1 (fstCoord n 1 x) ∈ U ∧ b = h (fstCoord m 1 (fstCoord n 1 x)) i) ∧
      (fstCoord n 1 x ∈ D ∧ last n 1 x 0 + b = f (fstCoord n 1 x) i)) := by
    apply exists_real (Nat.succ_pos _)
    have hval := second (n + 1) 1 0
    exact (ScalarCounts.value_test (Nat.succ_pos _) h₂ (hb.lift 1) hval).conj
      (ScalarCounts.value_test (Nat.succ_pos _) h₁ (hx.lift 1) ((hy.lift 1).add hval))
  apply scalar_of_test
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨_,⟨_,rfl⟩,hx,he⟩
    exact ⟨hx,eq_sub_iff_add_eq.mpr he⟩
  · rintro ⟨hx,he⟩
    exact ⟨_,⟨hd _ hx,rfl⟩,hx,eq_sub_iff_add_eq.mp he⟩

/-- Lemma 2.53 (nri:s2:diff), C¹ on the part of O over the smooth base. -/
theorem coordDiff_smooth (hO : Q ⊆ O) (hW : MapsTo (fstCoord m 1) Q W)
    (hf : ContDiffOn ℝ 1 f O) (hh : ContDiffOn ℝ 1 h W) (i : Fin k) :
    ContDiffOn ℝ 1 (coordDiff f h i) Q := by
  let π := (EuclideanSpace.proj i : Point k →L[ℝ] ℝ)
  have hb : ContDiff ℝ 1 (fstCoord m 1) := (unpack m 1).contDiff.fst
  exact (π.contDiff.comp_contDiffOn (hf.mono hO)).sub
    (π.contDiff.comp_contDiffOn (hh.comp hb.contDiffOn hW))

/-- Lemma 2.53 (nri:s2:diff), definability of the joint directional
derivative on the open regularity domain. -/
theorem direction_def {g : Point (m + 1) → ℝ} (ho : IsOpen Q) (hg : S.DefScalar Q g)
    (hc : ContDiffOn ℝ 1 g Q) (e : Point (m + 1)) :
    S.DefScalar Q (fun x ↦ fderiv ℝ g x e) :=
  FrameWeighted.D_def (Nat.succ_pos _) ho hg (hc.differentiableOn one_ne_zero) e

#print axioms coordDiff_def
#print axioms coordDiff_smooth
#print axioms direction_def
end DefinableGradient.Unary
