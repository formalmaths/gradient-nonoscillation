module

public import DefinableGradient.ReturnDiskFootData
public import DefinableGradient.VisitWorkField

/-! # Payment along the disk -/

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

/-- Lemma 6.5 (lem:return-work, eq:return-payment-disk). Chain rule at
the actual foot of the disk and the identity for the second coordinate. -/
theorem payment_chain (hw : W ∈ C.family) (ho : IsOpen W) (hc : ContDiffOn ℝ 1 Z W)
    (hy : y ∈ C.W) (hr : R ∈ 𝓘) (hb : b₀ (y, R) ∈ W) (v : Point C.m × ℝ) :
    fderiv ℝ Z (C.ζ (y, R)).1 (fderiv ℝ C.ζ (y, R) v).1 =
      fderiv ℝ (Z ∘ b₀) (y, R) v ∧
    fderiv ℝ u₀ (C.ζ (y, R)) (fderiv ℝ C.ζ (y, R) v) =
      fderiv ℝ (u₀ ∘ C.ζ) (y, R) v ∧ (C.ζ (y, R)).2 = C.a y * R := by
  have hi := radius_mem C.toAnchored hr
  have hi' : IsOpen C.I := by rw [C.interval]; exact isOpen_Ioo
  have hn := (C.baseW.2.prod hi').mem_nhds (show (y, R) ∈ C.W ×ˢ C.I from ⟨hy,hi⟩)
  have hζ := ((Central.radial_regular C.toAnchored Subset.rfl).contDiffAt hn).differentiableAt
    (by norm_num)
  have he : (C.ζ (y, R)).1 = b₀ (y, R) := congrArg Prod.fst (C.radial.2 _ hy _ hi)
  have hz : (C.ζ (y, R)).1 ∈ W := he.symm ▸ hb
  have hd := (hc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hef : Z ∘ b₀ =ᶠ[𝓝 (y, R)] Z ∘ (fun z ↦ (C.ζ z).1) := by
    filter_upwards [hn] with z hz'
    exact congrArg Z (congrArg Prod.fst (C.radial.2 _ hz'.1 _ hz'.2)).symm
  have ha := (C.width.1.contDiffAt (C.base.1.mem_nhds (hw.1 hz))).differentiableAt (by norm_num)
  have hu : DifferentiableAt ℝ u₀ (C.ζ (y, R)) :=
    ((ha.comp _ differentiableAt_fst).inv (C.width.2.1 _ (hw.1 hz)).ne').mul
      differentiableAt_snd
  refine ⟨?_,?_,congrArg Prod.snd (C.radial.2 _ hy _ hi)⟩
  · rw [hef.fderiv_eq,(hd.hasFDerivAt.comp (y, R) hζ.hasFDerivAt.fst).fderiv]
    rfl
  · rw [(hu.hasFDerivAt.comp _ hζ.hasFDerivAt).fderiv]
    rfl

#print axioms payment_chain

end DefinableGradient.Return.DiskWork
