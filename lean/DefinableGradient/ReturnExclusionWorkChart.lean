module

public import DefinableGradient.ReturnExclusionWorkFamily

/-! # The radial map of the chosen work chart -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open Return.DiskWork
local notation "T₀" => Ioo (-2 : ℝ) 2
local notation "T₁" => Ioo (0 : ℝ) 2

/-- Proposition 6.8 (prop:return, eq:return-unit). Use the angular
identity for the chosen anchor and its own ζ, without a new choice
of open base or of inverse coordinates. -/
theorem given_chart (A : Anchored) (hk : A.K = 1)
    (hrot : ∀ y ∈ A.W, ∀ z ∈ A.D, A.b (y, z) = A.b (y, ‖z‖ • A.e))
    (hθ : ContDiffOn ℝ 2 A.θ (A.W ×ˢ A.D))
    (hθd : DefPairMap A.S (A.W ×ˢ A.D) (fun z ↦ concatenate (A.θ z).1 (A.θ z).2)) :
    let B := A.toDisk
    let W := A.W
    let b := diskFoot A
    let θ := A.θ
    let ζ := A.ζ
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
  dsimp only
  have hi : A.I = T₀ := by rw [A.interval,hk]; norm_num
  have hs : A.W ×ˢ T₁ ⊆ A.W ×ˢ A.I := by
    rw [hi]
    exact prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) le_rfl)
  refine ⟨?_,?_,?_,A.inj.1,hθ,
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

#print axioms given_chart


end DefinableGradient.Polar.Exclusion
