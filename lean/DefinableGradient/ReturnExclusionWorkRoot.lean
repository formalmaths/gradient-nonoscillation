module

public import DefinableGradient.ReturnExclusionWorkChart

/-! # Root identification on the same unit disk as the work -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open WidthVisits
variable (C : Excursions.Data) {a : Point C.m → ℝ} {U : Set (Point C.m)}
    (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U)

variable (A : Anchored) (hA : A.toDisk = unitDisk (workWidth C ha hU ho hc))
local notation "D₀" => unitVisits A hA

local notation "T₀" => Ioo (-2 : ℝ) 2
local notation "T₁" => Ioo (0 : ℝ) 2
local notation "𝔻" => Metric.ball (0 : Point C.k) 2

/-- Proposition 6.8 (prop:return, eq:return-root-id). The original
root identification on the very disk used by Lemma 6.5. The radial
foot is evaluated on the prescribed axis. -/
theorem work_chart
    (hball : ∀ x ∈ (D₀).W, Metric.closedBall x (a x) ⊆ U)
    (hrot : ∀ y ∈ (D₀).W, ∀ z ∈ (D₀).D, (D₀).b (y, z) = (D₀).b (y, ‖z‖ • (D₀).e))
    (hθs : ContDiffOn ℝ 2 (D₀).θ ((D₀).W ×ˢ (D₀).D))
    (hθd : DefPairMap C.S ((D₀).W ×ˢ (D₀).D)
      (fun z ↦ concatenate ((D₀).θ z).1 ((D₀).θ z).2)) :
    let W := (D₀).W
    let b := Return.DiskWork.diskFoot (D₀).toAnchored
    let θ := (D₀).θ
    let ζ := (D₀).ζ
    Cap.DefGraph C.S (W ×ˢ T₀) b ∧ ContDiffOn ℝ 2 b (W ×ˢ T₀) ∧ MapsTo b (W ×ˢ T₀) U ∧
      InjOn θ (W ×ˢ 𝔻) ∧ ContDiffOn ℝ 2 θ (W ×ˢ 𝔻) ∧ MapsTo θ (W ×ˢ 𝔻) (tube C U) ∧
      DefPairMap C.S (W ×ˢ 𝔻) (fun z ↦ concatenate (θ z).1 (θ z).2) ∧
      (∀ x ∈ W, b (x, 1) = x ∧ ∀ z ∈ 𝔻,
        θ (x, z) = (b (x, ‖z‖), a x • z) ∧
        rootSet C (x, a x, gradient a x) ‖z‖ = {b (x, ‖z‖)} ∧
        SignType.sign (a x * ‖z‖ - a (b (x, ‖z‖))) = SignType.sign (‖z‖ - 1)) ∧
      InjOn ζ (W ×ˢ T₁) ∧ ContDiffOn ℝ 2 ζ (W ×ˢ T₁) ∧
      Cap.DefGraph C.S (W ×ˢ T₁) (Cap.pair ∘ ζ) ∧ MapsTo (Cap.pair ∘ ζ) (W ×ˢ T₁) C.polarDomain ∧
      ∀ x ∈ W, ∀ R ∈ T₁, ∀ π ∈ rootParameters C, π = (x, a x, gradient a x) →
        R ∈ uniqueRadii C π ∧ rootSet C π R = {b (x, R)} ∧
        Cap.pair (ζ (x, R)) = rootPoint C π R ∧ ζ (x, R) = (b (x, R), R * a x) ∧
        b (x, 1) = x ∧
        SignType.sign ((a (ζ (x, R)).1)⁻¹ * (ζ (x, R)).2 - 1) = SignType.sign (R - 1) := by
  intro W b θ ζ
  let hm := (access C ha).1
  let hcol := (width_domain C ha hU ho hc).2.1
  let D := width C ha hm hU ho hc hcol
  obtain ⟨hb,hbc,hbu,hθ,hθc,hθu,hθd',hch,hζ,hζc,hζd,hζr⟩ :=
    given_chart (D₀).toAnchored rfl hrot hθs hθd
  have hw : W ∈ C.baseFamily ∧ W ⊆ U := by
    have hW' : W ∈ (D₀).family := (D₀).baseW.1
    rw [(work_family C ha hU ho hc A hA).2.2] at hW'
    exact hW'
  have hroot (x) (hx : x ∈ W) (z : Point C.k) (hz : z ∈ 𝔻) :
      rootSet C (x,a x,gradient a x) ‖z‖ = {b (x,‖z‖)} :=
    (roots_match C ha hm hU ho hc hcol (hball x hx) z).trans ((hch x hx).2 z hz).2.1
  refine ⟨hb,hbc,hbu,hθ,hθc,hθu,hθd,?_,hζ,hζc,hζd,?_,?_⟩
  · exact fun x hx ↦ ⟨(hch x hx).1,fun z hz ↦
      ⟨((hch x hx).2 z hz).1,hroot x hx z hz,((hch x hx).2 z hz).2.2⟩⟩
  · rintro ⟨x,R⟩ ⟨hx,hR⟩
    have hξ : @Cap.pair C.m (ζ (x,R)) = @Cap.pair C.m (b (x,R), R * a x) :=
      congrArg (@Cap.pair C.m) (hζr x hx R hR).1
    change @Cap.pair C.m (ζ (x,R)) ∈ C.polarDomain
    rw [hξ]
    have hi : R ∈ T₀ := ⟨by linarith [hR.1],hR.2⟩
    have hp : 0 < a x := ha.1.1 x (hw.1.1 hx)
    rw [Data.polarDomain,mem_ofPred_eq,Cap.pair,fstCoord_concat]
    exact ⟨hU.1 (hbu (show (x,R) ∈ W ×ˢ T₀ from ⟨hx,hi⟩)),
      (show concatenate (b (x,R) : Point C.m) (singletonCoord (R * a x)) (Fin.last C.m) =
          R * a x from
        Fin.append_right _ _ (0 : Fin 1)).symm ▸ mul_pos hR.1 hp⟩
  · rintro x hx R hR _ _ rfl
    let z : Point C.k := R • (unitDisk D).e
    have he : ‖z‖ = R := by
      have haxis : ‖((unitDisk D).e : Point C.k)‖ = 1 := Foot.axis_norm _
      change ‖R • ((unitDisk D).e : Point C.k)‖ = R
      rw [norm_smul,haxis,mul_one,
        Real.norm_of_nonneg hR.1.le]
    have h : rootSet C (x,a x,gradient a x) R = {b (x,R)} := by
      have hz : z ∈ 𝔻 := by rw [Metric.mem_ball,dist_zero_right,he]; exact hR.2
      simpa only [he] using hroot x hx z hz
    obtain ⟨hr,hp⟩ := root_identity C hR.1 h
    obtain ⟨hz,hs⟩ := hζr x hx R hR
    exact ⟨hr,h,(congrArg Cap.pair hz).trans hp.symm,hz,(hch x hx).1,hs⟩

#print axioms work_chart


end DefinableGradient.Polar.Exclusion
