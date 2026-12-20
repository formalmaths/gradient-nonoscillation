module

public import DefinableGradient.ReturnExclusionRootPlacement
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the chart and the unique radial roots on the restricted base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open WidthVisits
variable {a : Point C.m → ℝ} {U : Set (Point C.m)}
local notation "T₀" => Ioo (-2 : ℝ) 2
local notation "T₁" => Ioo (0 : ℝ) 2
local notation "𝔻" => Metric.ball (0 : Point C.k) 2

/-- Proposition 6.8 (prop:return), eq:return-width-domain. On the
restricted open base use the distance to its complement in the
collar and apply Lemma 3.8 to the restricted width. -/
theorem width_domain (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) :
    let m : ℕ+ := ⟨C.m,(access C ha).1⟩
    let T := {E ∈ C.baseFamily | E ⊆ U}
    CompleteOpenFamily (m := m) C.S U T ∧
    (∀ x ∈ U, ∀ z : Point C.k, ‖z‖ < C.η * Metric.infDist x Uᶜ → (x, z) ∈ tube C U) ∧
    FamilyLittleO (m := m) (n := 0) T U (fderiv ℝ a) (fun _ ↦ 1) := by
  have hm := (access C ha).1
  have hcol := collar_restriction C.toNormal (C.originAvoidance hm) (collar C hm) hU.1
  have h := clearance_original (width C ha hm hU ho hc hcol)
  dsimp only
  rw [← family_eq C ha hm hU ho hc hcol]
  exact ⟨h.1,hcol,h.2.2.1.2.2⟩

#print axioms width_domain

/-- Proposition 6.8 (prop:return). The same θ,
radial foot and ζ satisfy eq:return-chart, eq:return-fixed-foot,
eq:return-sides, eq:return-root-id and eq:return-unit. Both open
radial domains and the quantification over all original roots are retained. -/
theorem chart_and_root (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) :
    ∃ W ∈ C.baseFamily, W ⊆ U ∧ IsOpen W ∧ (∀ x ∈ W, Metric.closedBall x (a x) ⊆ U) ∧
    ∃ (b : Point C.m × ℝ → Point C.m) (θ : Point C.m × Point C.k → Point C.m × Point C.k)
      (ζ : Point C.m × ℝ → Point C.m × ℝ),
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
  have hm := (access C ha).1
  have hcol := (width_domain C ha hU ho hc).2.1
  let D := width C ha hm hU ho hc hcol
  obtain ⟨W,hW,hWo,hball,b,θ,ζ,hb,hbc,hbu,hθ,hθc,hθu,hθd,hch,hζ,hζc,hζd,hζr⟩ :=
    disk_chart D
  have hw : W ∈ C.baseFamily ∧ W ⊆ U := by
    have hW' : W ∈ (width C ha hm hU ho hc hcol).family := hW
    rw [family_eq C ha hm hU ho hc hcol] at hW'
    exact hW'
  have hroot (x) (hx : x ∈ W) (z : Point C.k) (hz : z ∈ 𝔻) :
      rootSet C (x,a x,gradient a x) ‖z‖ = {b (x,‖z‖)} :=
    (roots_match C ha hm hU ho hc hcol (hball x hx) z).trans ((hch x hx).2 z hz).2.1
  refine ⟨W,hw.1,hw.2,hWo,hball,b,θ,ζ,hb,hbc,hbu,hθ,hθc,hθu,hθd,?_,hζ,hζc,hζd,?_,?_⟩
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

#print axioms chart_and_root

end DefinableGradient.Polar.Exclusion

