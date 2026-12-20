module

public import DefinableGradient.ReturnExclusionRootMatch
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the placement from one anchored unit disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Return.DiskWork
local notation "T₀" => Ioo (-2 : ℝ) 2
local notation "T₁" => Ioo (0 : ℝ) 2

/-- Proposition 6.8 (prop:return), eq:return-chart through eq:return-unit.
On the same anchored disk retain the root identity for both vector
and scalar radii. The foot is defined on (-2,2) and ζ on (0,2). -/
theorem disk_chart (D : Width) :
    let B := unitDisk D
    ∃ W ∈ B.family, IsOpen W ∧ (∀ x ∈ W, Metric.closedBall x (B.a x) ⊆ B.U) ∧
    ∃ (b : Point B.m × ℝ → Point B.m) (θ : Point B.m × Point B.k → Point B.m × Point B.k)
      (ζ : Point B.m × ℝ → Point B.m × ℝ),
      Cap.DefGraph B.S (W ×ˢ T₀) b ∧ ContDiffOn ℝ 2 b (W ×ˢ T₀) ∧ MapsTo b (W ×ˢ T₀) B.U ∧
      InjOn θ (W ×ˢ B.D) ∧ ContDiffOn ℝ 2 θ (W ×ˢ B.D) ∧ MapsTo θ (W ×ˢ B.D) B.T ∧
      DefPairMap B.S (W ×ˢ B.D) (fun z ↦ concatenate (θ z).1 (θ z).2) ∧
      (∀ x ∈ W, b (x, 1) = x ∧ ∀ z ∈ B.D,
        θ (x, z) = (b (x, ‖z‖), B.a x • z) ∧
        ProfileJet.roots B x (B.a x) (gradient B.a x) z = {b (x, ‖z‖)} ∧
        SignType.sign (B.a x * ‖z‖ - B.a (b (x, ‖z‖))) = SignType.sign (‖z‖ - 1)) ∧
      InjOn ζ (W ×ˢ T₁) ∧ ContDiffOn ℝ 2 ζ (W ×ˢ T₁) ∧
      Cap.DefGraph B.S (W ×ˢ T₁) (Cap.pair ∘ ζ) ∧
      ∀ x ∈ W, ∀ R ∈ T₁, ζ (x, R) = (b (x, R), R * B.a x) ∧
        SignType.sign ((B.a (ζ (x, R)).1)⁻¹ * (ζ (x, R)).2 - 1) = SignType.sign (R - 1) := by
  obtain ⟨A,hA,hball,hrot,hθ,hθd⟩ := chart_exists D
  dsimp only
  rw [← hA]
  have hk : A.K = 1 := congrArg Disk.K hA
  have hi : A.I = T₀ := by rw [A.interval,hk]; norm_num
  have hs : A.W ×ˢ T₁ ⊆ A.W ×ˢ A.I := by
    rw [hi]
    exact prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) le_rfl)
  refine ⟨A.W,A.baseW.1,A.baseW.2,hball,diskFoot A,A.θ,A.ζ,?_,?_,?_,A.inj.1,hθ,
    A.lift.2.1,hθd,?_,(radial_inj A).mono hs,
    (Return.Central.radial_regular A Subset.rfl).mono hs,radial_def A hk,?_⟩
  · rw [← hi]
    exact foot_graph A
  · rw [← hi]
    exact foot_smooth A
  · rw [← hi]
    exact fun _ h ↦ A.foot.2.1 ⟨h.1,DiskRows.in_disk A h.2⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := chart_sides A hrot hx
    refine ⟨h₁,fun z hz ↦ ⟨(h₂ _ hz).1,?_,(h₂ _ hz).2⟩⟩
    exact (A.branch x hx z hz).2.trans (congrArg (fun v ↦ ({v} : Set (Point A.m)))
      (hrot x hx z hz))
  · intro x hx R hR
    have hr : R ∈ A.I := (hs (show (x,R) ∈ A.W ×ˢ T₁ from ⟨hx,hR⟩)).2
    exact ⟨(A.radial.2 _ hx _ hr).trans (Prod.ext rfl (mul_comm _ _)),radial_side A hx hr hR.1⟩

#print axioms disk_chart

end DefinableGradient.Polar.Exclusion

