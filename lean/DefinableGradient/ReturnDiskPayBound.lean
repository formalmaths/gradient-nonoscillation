module

public import DefinableGradient.ReturnDiskPayment

/-! # Disk payment with the transverse error -/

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

/-- Lemma 6.5 (lem:return-work, eq:return-payment-disk). Apply the
physical payment inequality, then use the extra rows and R ≤ 1. -/
theorem payment (hw : W ∈ C.family) (ho : IsOpen W) (hc : ContDiffOn ℝ 1 Z W)
    (hk : 1 ≤ κ) (hpay : ∀ Y ∈ B₀, ∀ v : Point C.m × ℝ, ‖toEuclideanLin (L Y) (Cap.pair v)‖ ≤
      κ * Y.2 * (‖fderiv ℝ Z Y.1 v.1‖ + |fderiv ℝ u₀ Y v|))
    (hy : y ∈ C.W) (hr : R ∈ 𝓘) (hb : b₀ (y, R) ∈ W)
    (hB : C.ζ (y, R) ∈ B₀) (v : Point C.m × ℝ)
    (he : ‖fderiv ℝ (Z ∘ b₀) (y, R) v‖ + |fderiv ℝ (u₀ ∘ C.ζ) (y, R) v - v.2| ≤
        K * ‖fderiv ℝ ψ y v.1‖ + ε * |v.2|) :
    C.a y * R * ‖toEuclideanLin (L (C.ζ (y, R))) (Cap.pair (fderiv ℝ C.ζ (y, R) v))‖ ≤
        κ * (C.a y)^2 * ((1 + ε) * |v.2| + K * ‖fderiv ℝ ψ y v.1‖) := by
  obtain ⟨hZ, hu, ht⟩ := payment_chain C hw ho hc hy hr hb v
  have hp := hpay _ hB (fderiv ℝ C.ζ (y, R) v)
  rw [hZ, hu, ht] at hp
  have ha := C.width.2.1 _ (C.baseW.1.1 hy)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hr.1
  have hk' := zero_lt_one.trans_le hk
  let t := fderiv ℝ (u₀ ∘ C.ζ) (y, R) v
  let z := fderiv ℝ (Z ∘ b₀) (y, R) v
  have htri : |t| ≤ |t - v.2| + |v.2| := by simpa using abs_add_le (t - v.2) v.2
  have hbound : ‖z‖ + |t| ≤ (1 + ε) * |v.2| + K * ‖fderiv ℝ ψ y v.1‖ := by
    change ‖z‖ + |t - v.2| ≤ _ at he
    linarith only [he, htri]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C.a y * R)).trans ?_
  calc
    _ = κ * (C.a y * R)^2 * (‖z‖ + |t|) := by unfold z t; ring
    _ ≤ κ * (C.a y)^2 * (‖z‖ + |t|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right ha.le hr.2) _) hk'.le)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

#print axioms payment

end DefinableGradient.Return.DiskWork
