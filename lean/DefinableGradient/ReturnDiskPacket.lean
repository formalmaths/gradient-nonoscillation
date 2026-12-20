module

public import DefinableGradient.ReturnDiskPayBound
public import DefinableGradient.ReturnDiskExtraOriginal

/-! # One observation for all three estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Visits Visits.DiskWork
variable (C : DiskVisits) {W E U : Set (Point C.m)} {q p : ℕ+}
    {Z : Point C.m → Point q} {ψ : Point C.m → Point p}
    {κ ε K : ℝ} {y : Point C.m} {R : ℝ} {O : Set (Point C.m × ℝ)}
    {L : Point C.m × ℝ → Mat (C.m + 1)}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1
local notation "b₀" => diskFoot C.toAnchored
local notation "u₀" => (fun x : Point C.m × ℝ ↦ (C.a (Prod.fst x))⁻¹ * Prod.snd x)
local notation "B₀" => Set.ofPred (fun z ↦ z ∈ O ∧ u₀ z ∈ Icc (3 / 5) (9 / 10))

set_option maxHeartbeats 800000 in
-- The concatenated rows involve several dependent Euclidean dimensions.
/-- Lemma 6.5 (lem:return-work, eq:return-physical, eq:return-field,
eq:return-payment-disk, eq:return-aux). Append the observations of 3.17
to the extra observations and keep the uniform estimates together. -/
theorem joint_rows (hw : W ∈ C.family) (ho : IsOpen W) (hc : ContDiffOn ℝ 1 Z W)
    (hb : Bornology.IsBounded (Z '' W)) (hd : C.S.DefMap W Z)
    (hO : O ⊆ W ×ˢ Ioi (0 : ℝ)) (hop : IsOpen O)
    (hk : 1 ≤ κ) (hpay : ∀ Y ∈ B₀, ∀ v : Point C.m × ℝ, ‖toEuclideanLin (L Y) (Cap.pair v)‖ ≤
      κ * Y.2 * (‖fderiv ℝ Z Y.1 v.1‖ + |fderiv ℝ u₀ Y v|)) :
    ∃ U ∈ C.family, IsOpen U ∧ U ⊆ C.W ∧
    ∃ (p : ℕ+) (K : ℝ) (ψ : Point C.m → Point p), 1 ≤ K ∧
      8 * C.m * Real.sqrt (q.val + 1 : ℝ) ≤ K ∧
      ContDiffOn ℝ 2 ψ U ∧ Bornology.IsBounded (ψ '' U) ∧ C.S.DefMap U ψ ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ V ∈ C.family, V ⊆ U ∧ ∀ y ∈ V,
    (∀ z ∈ C.Sdisk, (y, z) ∈ C.𝓞 →
      max ‖(pulled C (y, z)).1 +
        toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ C.H (u, z)) y)‖
        ‖C.a y • (pulled C (y, z)).2 + vertical C (y, z)‖ ≤
      ε * ‖vertical C (y, z)‖ + K * C.a y * ‖fderiv ℝ ψ y (pulled C (y, z)).1‖) ∧
    ∀ R ∈ 𝓘, LinearMap.det (fderiv ℝ C.ζ (y, R)).toLinearMap ≠ 0 ∧
    (C.ζ (y, R) ∈ B₀ → ∀ v : Point C.m × ℝ,
      C.a y * R * ‖toEuclideanLin (L (C.ζ (y, R))) (Cap.pair (fderiv ℝ C.ζ (y, R) v))‖ ≤
        κ * (C.a y)^2 * ((1 + ε) * |v.2| + K * ‖fderiv ℝ ψ y v.1‖)) ∧
    ∀ (c : Point C.m) (t : ℝ), ∀ f : Point C.m × ℝ → ℝ, ContDiffOn ℝ 1 f O → C.ζ (y, R) ∈ O →
      let d := fderiv ℝ C.ζ (y, R) (c, t)
      let w := C.ζ (y, R)
      (toEuclideanLin (C.g (b₀ (y, R))) d.1, d.2) =
        (-gradient (fun u ↦ f (u, w.2)) w.1, -deriv (fun r ↦ f (w.1, r)) w.2) →
      ‖c + toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ f (C.ζ (u, R))) y)‖ ≤
        C.a y * (K * ‖fderiv ℝ ψ y c‖ + ε * |t|) ∧
      |(C.a y)^2 * t + deriv (fun r ↦ f (C.ζ (y, r))) R| ≤
        (C.a y)^2 * (K * ‖fderiv ℝ ψ y c‖ + ε * |t|) := by
  obtain ⟨E, hE, heo, hes, heD, l, χ, hbχ, hdχ, hcχ, hχ⟩ :=
    extra_rows C.toAnchored q.pos hw ho hc hb hd
  obtain ⟨n, k, hk', B, hB, hbo, φ, hbφ, hdφ, hcφ, hs, hφ⟩ :=
    disk_rows_original C.toAnchored (vertical C) (fun _ _ ↦ rfl)
  let U := E ∩ B
  let ψ := fun y ↦ concatenate (χ y) (φ y)
  let a : ℝ := 8 * C.m * Real.sqrt (q.val + 1 : ℝ)
  let K := max a k
  have hU := C.toWidth.complete_family.inter_mem hE hB
  obtain ⟨h₁, h₂, h₃⟩ := DiskMetric.concat_data C.positiveDim (E := U) (f := χ) (g := φ)
    ⟨hbχ.subset (image_mono inter_subset_left),
      C.S.defMap_subset C.positiveDim l.pos hdχ hU.2.1 inter_subset_left,
      hcχ.mono inter_subset_left⟩
    ⟨hbφ.subset (image_mono inter_subset_right),
      C.S.defMap_subset C.positiveDim n.pos hdφ hU.2.1 inter_subset_right,
      hcφ.mono inter_subset_right⟩
  refine ⟨U, hU, heo.inter hbo, inter_subset_left.trans hes,
    ⟨_, Nat.add_pos_left l.pos n.val⟩, K, ψ, hk'.trans (le_max_right _ _), le_max_left _ _,
    h₃, h₁, h₂, ?_⟩
  intro ε hε
  obtain ⟨F, hF, hFE, hf⟩ := hχ ε hε
  obtain ⟨V, hV, hVB, hv⟩ := hφ ε hε
  refine ⟨_, C.toWidth.complete_family.inter_mem hF hV, fun _ h ↦ ⟨hFE h.1, hVB h.2⟩, ?_⟩
  intro y hy
  have hyE := hFE hy.1
  have hyB := hVB hy.2
  have hyW := hes hyE
  have ha := C.width.2.1 _ (C.baseW.1.1 hyW)
  have hK : 0 ≤ K := zero_le_one.trans (hk'.trans (le_max_right _ _))
  have hder (c : Point C.m) :=
    DiskMetric.concat_derivative
      ((hcχ.contDiffAt (heo.mem_nhds hyE)).differentiableAt (by norm_num))
      ((hcφ.contDiffAt (hbo.mem_nhds hyB)).differentiableAt (by norm_num)) c
  have hh (c : Point C.m) : k * ‖fderiv ℝ φ y c‖ ≤ K * ‖fderiv ℝ ψ y c‖ :=
    mul_le_mul (le_max_right _ _) (hder c).2 (norm_nonneg _) hK
  constructor
  · intro z hz hm
    have hD : z ∈ C.D := by
      rw [C.disk]
      rw [C.closedDisk] at hz
      exact Metric.closedBall_subset_ball (lt_add_one _) hz
    have hX := (pulled_iff C (w := (y, z)) ⟨hyW, hD⟩ (pulled C (y, z))).mp rfl
    refine (max_le_iff.mpr ((hv y hy.2 _).1 z hD _ hm hX)).trans (add_le_add_right ?_ _)
    rw [mul_right_comm k, mul_right_comm K]
    exact mul_le_mul_of_nonneg_right (hh _) ha.le
  intro R hr
  have hi := radius_mem C.toAnchored hr
  refine ⟨(hv y hy.2 0).2.1 _ hi, ?_, ?_⟩
  · intro hB' v
    apply payment C hw ho hc hk hpay hyW hr (heD ⟨hyE, hr⟩).2 hB'
    exact (hf y hy.1 R hr v).trans (add_le_add_left
      (mul_le_mul (le_max_left _ _) (hder v.1).1 (norm_nonneg _) hK) _)
  intro c t f hd' hmem d w hgrad
  have hu : O ⊆ C.U ×ˢ univ := fun _ h ↦ ⟨hw.1 (hO h).1, mem_univ _⟩
  obtain ⟨h₄, h₅⟩ := (hv y hy.2 c).2.2 R hi t O hu hop f hd' hmem hgrad
  exact ⟨h₄.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hh c) _) ha.le),
    h₅.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hh c) _) (sq_nonneg _))⟩

#print axioms joint_rows

end DefinableGradient.Return.DiskWork
