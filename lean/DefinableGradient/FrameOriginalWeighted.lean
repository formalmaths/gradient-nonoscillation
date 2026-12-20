module

public import DefinableGradient.FrameOriginalSigns
public import DefinableGradient.FrameOriginalColumns
public import DefinableGradient.FrameMatrixDef

/-! # Weighted derivative of the full frame on the common sign cell -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace FrameWeighted
variable {𝓢 : OMinimal} {m n : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {W U : Set (Point m)} {g : Point m → ℝ} {f : Point m → Point n}

/-- Lemma 2.46 (nri:s2:frame, eq:chart:segment and eq:chart:partial).
On the common sign cell take the half-segment in the direction of
increasing absolute derivative, integrate, then use Cauchy–Schwarz. -/
theorem precise_original (hm : 0 < m) (hn : 0 < n) (ht : IsTimeFilter J 𝓓)
    (hb : CompleteOpenType 𝓢 J 𝓓 J b) (hW : J ∩ b ⁻¹' W ∈ 𝓓) (ho : IsOpen W)
    (hd : 𝓢.DefSet W) (hf : 𝓢.DefMap W f) (hr : ContDiffOn ℝ 2 f W)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ y ∈ W, ∀ j : Fin n, |f y j| ≤ C) :
    ∃ U ⊆ W, FrameCells.CellAt 𝓢 2 U ∧ IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ u ∈ U, cappedDistance U u * ‖fderiv ℝ f u‖ ≤ Real.sqrt m * (Real.sqrt n * (4 * C)) := by
  obtain ⟨U, hU, hcell, huo, hud, hul, hs⟩ := signs_original hm hn ht hb hW ho hd hf hr
  refine ⟨U, hU, hcell, huo, hud, hul, ?_⟩
  intro u hu
  have hp : 0 < cappedDistance U u := (Set.ext_iff.mp (TransferBase.cap_domain huo) u).mp hu
  have hnorm : ‖cappedDistance U u • fderiv ℝ f u‖ =
      cappedDistance U u * ‖fderiv ℝ f u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hp.le]
  rw [← hnorm]
  apply op_bound _ (by positivity)
  intro i j
  let e := EuclideanSpace.basisFun (Fin m) ℝ i
  change |cappedDistance U u * fderiv ℝ f u e j| ≤ _
  have hdiff := (hr.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hU hu))
  rw [abs_mul, abs_of_pos hp, ← D_coord hdiff]
  obtain ⟨_, s, a, hs', ha, h₁, h₂⟩ := hs j i
  exact partial_bound huo hu ((EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one i)
    ((contDiffOn_euclidean.mp hr j).mono hU) hs' ha h₁ h₂ (fun y hy ↦ hbound y (hU hy) j)

#print axioms precise_original
end FrameWeighted

open FrameSmooth FrameCalc

/-- Lemma 2.46 (nri:s2:frame, eq:chart:finalbound). Apply the
common restriction to the d² entries of S = (DP,N). Decode the
Euclidean operator norm and then read both column blocks. -/
theorem weighted_columns_original {𝓢 : OMinimal} {m : ℕ} {k j : ℕ+}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {W : Set (Point m)}
    {P : Point m → Point (m + k.val)} {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
    {K : ℝ} (hm : 0 < m) (hj : 3 ≤ j.val) (hK : 1 ≤ K)
    (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (ho : IsOpen W) (hw : 𝓢.DefSet W) (hl : J ∩ b ⁻¹' W ∈ 𝓓)
    (hP : 𝓢.DefMap W P) (hN : 𝓢.DefMap W (flatten ∘ N))
    (hp : ContDiffOn ℝ (j.val + 1 : ℕ) P W) (hn : ContDiffOn ℝ j.val N W)
    (hS : ∀ u ∈ W, ‖columns (jacobian P u) (N u)‖ ≤ K ^ 3) :
    let d := m + k.val
    let S := fun y ↦ columns (jacobian P y) (N y)
    ∃ U ⊆ W, FrameCells.CellAt 𝓢 2 U ∧ IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ u ∈ U,
        (∀ v, cappedDistance U u * ‖fderiv ℝ S u v‖ ≤ 4 * d * Real.sqrt m * K ^ 3 * ‖v‖) ∧
        cappedDistance U u * (‖fderiv ℝ (fderiv ℝ P) u‖ + ‖fderiv ℝ N u‖) ≤
          4 * d * Real.sqrt m * K ^ 3 + 4 * d * Real.sqrt m * K ^ 3 := by
  intro d S
  have hd : 0 < d := Nat.add_pos_left hm _
  have h₂ : (2 : WithTop ℕ∞) ≤ (j.val : WithTop ℕ∞) := by
    exact_mod_cast (show 2 ≤ j.val by omega)
  have hpc : ContDiffOn ℝ 1 P W := hp.of_le (by exact_mod_cast Nat.succ_pos _)
  have hjac : MDef 𝓢 W (jacobian P) := RankAux.jacobian_def hd ho hP hpc
  have hf : MDef 𝓢 W S := by
    apply hjac.combine (show MDef 𝓢 W N from hN) hm (Nat.mul_pos hd hm)
      (Nat.mul_pos hd k.pos) (fun X Y ↦ columns X Y)
    intro n X Y hx hy i l
    cases l using Fin.addCases with
    | left r => simpa only [columns,Fin.append_left] using hx i r
    | right r => simpa only [columns,Fin.append_right] using hy i r
  have hsc : ContDiffOn ℝ 2 S W := (RankAux.regular_columns ho hp hn).of_le h₂
  have hr : ContDiffOn ℝ 2 (flatten ∘ S) W := (pack d d).contDiff.comp_contDiffOn hsc
  obtain ⟨U,hU,hcell,hu,hdu,hlu,hbound⟩ :=
    FrameWeighted.precise_original hm (Nat.mul_pos hd hd) ht hb hl ho hw
      (f := flatten ∘ S) hf hr (show 0 ≤ K ^ 3 by positivity)
      (fun u h i ↦ (entry_norm (S u) i).trans (hS u h))
  refine ⟨U,hU,hcell,hu,hdu,hlu,?_⟩
  intro u h
  have huW := ho.mem_nhds (hU h)
  have hdiff := (hr.differentiableOn (by simp)).differentiableAt huW
  have hδ := (cap_range U u).1
  have he : cappedDistance U u * ‖fderiv ℝ S u‖ ≤ 4 * d * Real.sqrt m * K ^ 3 := by
    have h := read_bound (readMatrix d d) (unpack_matrix S) hdiff hδ (hbound u h)
    refine h.trans ((mul_le_mul_of_nonneg_right (read_norm d d) (by positivity)).trans_eq ?_)
    rw [Nat.cast_mul,← sq,Real.sqrt_sq (by positivity)]
    ring
  have hJ : ContDiffOn ℝ j.val (jacobian P) W := by
    simpa only [unpack_matrix] using
      (readMatrix d m).contDiff.comp_contDiffOn (pack_jac_regular ho hp)
  have h₁ : (1 : WithTop ℕ∞) ≤ (j.val : WithTop ℕ∞) := (by norm_num : (1 : WithTop ℕ∞) ≤ 2).trans h₂
  obtain ⟨h₁',h₂'⟩ := block_derivatives
    ((hJ.differentiableOn (zero_lt_one.trans_le h₁).ne').differentiableAt huW)
    ((hn.differentiableOn (zero_lt_one.trans_le h₁).ne').differentiableAt huW)
  constructor
  · intro v
    refine (mul_le_mul_of_nonneg_left ((fderiv ℝ S u).le_opNorm v) hδ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left h₁' hδ).trans he)
    ((mul_le_mul_of_nonneg_left h₂' hδ).trans he)

#print axioms weighted_columns_original

end DefinableGradient.NormalChart
