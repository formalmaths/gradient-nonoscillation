module

public import DefinableGradient.ReturnExclusionRootBad
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), covering and represented energies for the chosen work disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Return WidthVisits Bands
variable (D : CapData) {a : Point D.C.m → ℝ} {U : Set (Point D.C.m)}
    (ha : a ∈ D.C.accessed) (hU : U ∈ D.C.baseFamily) (ho : IsOpen U) (hc : ContDiffOn ℝ 3 a U)
    (A : Anchored) (hA : A.toDisk = unitDisk (workWidth D.C ha hU ho hc))

local notation "D₀" => unitVisits A hA
local notation "u₀" => (fun t ↦ ‖profile (workWidth D.C ha hU ho hc) t‖)
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝔸₀" => Ioo (1 / 2 : ℝ) 1

variable {U₀ G : Set ℝ} {W₄ : Set (Point D.C.m)} {ν : Point D.C.k × ℝ}
    {O : Set (Point (D.C.m + 1))} {l : ℕ} {I : Fin l → Point (D.C.m + 1) → Set ℝ}
    {E₁ E₂ : Point D.C.m → ℝ}

/-- Proposition 6.8 (prop:return), eq:return-leg-slice to
eq:return-attained. Use the cap and the energies already chosen for
the work. Recover a fixed index on the whole closed annulus,
realize the corresponding energies in this disk, and retain the
graph and radial regularity of this very same placement. -/
theorem work_covered
    (hball : ∀ x ∈ (D₀).W, Metric.closedBall x (a x) ⊆ U)
    (hrot : ∀ y ∈ (D₀).W, ∀ z ∈ (D₀).D, (D₀).b (y, z) = (D₀).b (y, ‖z‖ • (D₀).e))
    (hθs : ContDiffOn ℝ 2 (D₀).θ ((D₀).W ×ˢ (D₀).D))
    (hθd : DefPairMap D.C.S ((D₀).W ×ˢ (D₀).D)
      (fun z ↦ concatenate ((D₀).θ z).1 ((D₀).θ z).2))
    (hν : ν ∈ D.parameters) (hO : O ∈ D.C.polarFamily) (hop : IsOpen O)
    (h₄ : W₄ ∈ (D₀).family) (hw : IsOpen W₄) (h₄sub : W₄ ⊆ (D₀).W)
    (hcomp : (∀ i, ∀ y ∈ O, Convex ℝ (I i y) ∧ I i y ⊆ D.energies (D.capAt ν) y) ∧
      (∀ i, DefProduct D.C.S {z : Point (D.C.m + 1) × ℝ | z.1 ∈ O ∧ z.2 ∈ I i z.1}) ∧
      ∀ J ⊆ times D.C O ∩ D.C.ω ⁻¹' D.capAt ν, Convex ℝ J → J.Nonempty →
        ∃ i, ∀ t ∈ J, D.C.energy t ∈ I i (D.C.Q t))
    (he₁ : ContinuousOn E₁ W₄) (he₂ : ContinuousOn E₂ W₄)
    (hd₁ : D.C.S.DefScalar W₄ E₁) (hd₂ : D.C.S.DefScalar W₄ E₂)
    (he : ∀ x ∈ W₄, E₁ x < E₂ x)
    (ht : U₀ ⊆ times D.C O) (hcap : capTimes D U₀ G u₀ (D₀).y E₁ E₂ ν = D.C.𝓓)
    (hG : G ⊆ D.C.𝓙 ∩ D.C.B ⁻¹' U)
    (hL : G ∩ u₀ ⁻¹' Icc 0 1 ⊆ (D₀).Ldisk ∩ (D₀).y ⁻¹' W₄)
    (hradius : ∀ t ∈ G ∩ u₀ ⁻¹' Icc 0 1,
      |‖(D₀).z t‖ - u₀ t| < 1 / 16 ∧ (u₀ t = 1 → ‖(D₀).z t‖ = 1)) :
    let Y := @Cap.pair D.C.m ∘ (D₀).ζ
    let π := fun x ↦ (x,a x,gradient a x)
    ∃ i, ∃ W₅ ∈ (D₀).family, IsOpen W₅ ∧ W₅ ⊆ W₄ ∧
      (∀ x ∈ W₅, ∀ R ∈ 𝔸, Y (x,R) ∈ O ∧ Icc (E₁ x) (E₂ x) ⊆ I i (Y (x,R)) ∧
        I i (Y (x,R)) ⊆ D.energies (D.capAt ν) (Y (x,R))) ∧
      (∀ x ∈ W₅, ∀ R ∈ 𝔸, Y (x,R) ∈ O ∧
        Icc (E₁ x) (E₂ x) ⊆ D.energies (D.capAt ν) (Y (x,R)) ∧
        D.energies (D.capAt ν) (Y (x,R)) ⊆ diskRange D.C.toNormal (D₀).θ x) ∧
      MapsTo Y (W₅ ×ˢ 𝔸) O ∧ Cap.DefGraph D.C.S (W₅ ×ˢ 𝔸) Y ∧
      (∀ x ∈ W₅, ContDiffOn ℝ 2 (fun r ↦ Y (x,r)) 𝔸₀) ∧
      (∀ x ∈ W₅, π x ∈ rootParameters D.C) ∧
      (∀ x ∈ W₅, ∀ r ∈ 𝔸, r ∈ uniqueRadii D.C (π x) ∧ Y (x,r) = rootPoint D.C (π x) r) := by
  intro Y π
  obtain ⟨hk,_,hf⟩ := work_family D.C ha hU ho hc A hA
  rw [hf] at h₄
  obtain ⟨_,_,_,_,_,_,_,_,_,hζc,hζd,hζm,hζr⟩ :=
    work_chart D.C ha hU ho hc A hA hball hrot hθs hθd
  obtain ⟨hg,hy,hm,hrc,hrm,htr,hQ⟩ := leg_slice D₀ hk hrot (T := D.C.positiveTimes)
    (fun _ h ↦ ⟨h.1.1,h.2⟩) hG hL (fun t ht ↦ (hradius t ht).1)
  have hζ := placement_trace D.C (access D.C ha).1 h₄.1 h₄sub hζd hζm
  obtain ⟨i,W₅,h₅,ho₅,h₅₄,hcov⟩ := covered D
    (V := (D₀).Ldisk ∩ D.C.positiveTimes ∩ G) hν hO hop h₄.1 hw h₄.2 hcomp hζ
    he₁ he₂ hd₁ hd₂ he ht hcap hradius (fun _ h ↦ h.1.2) hg hy hm hrc hrm
    (fun E hE ↦ htr E (base_trace D.C ha hU ho hc E hE)) hQ
  have hW : W₅ ⊆ (D₀).W := h₅₄.trans h₄sub
  have hπ (x) (hx : x ∈ W₅) : π x ∈ rootParameters D.C :=
    ⟨h₅.1.1 hx,ha.1.1 _ (h₅.1.1 hx),mem_univ _⟩
  have hR : 𝔸 ⊆ Ioo (0 : ℝ) 2 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hroot x hx R hr := hζr x (hW hx) R (hR hr) (π x) (hπ x hx) rfl
  have hatt := annulus_attained D (a := a) (θ := (D₀).θ)
    (b := DiskWork.diskFoot (D₀).toAnchored) hcov
    (fun x hx R hr ↦ congrArg Cap.pair (hroot x hx R hr).2.2.2.1)
    (fun x hx _ hr _ hz ↦ chart_slice (D₀).toAnchored hrot (hW hx) hr hz)
  refine ⟨i,W₅,by rw [hf]; exact h₅,ho₅,h₅₄,hcov,hatt,?_,
    (placement_trace D.C (access D.C ha).1 h₅.1 hW hζd hζm).2,?_,hπ,?_⟩
  · exact fun _ h ↦ (hatt _ h.1 _ h.2).1
  · intro x hx
    have hp : ContDiff ℝ 2 (@Cap.pair D.C.m) := (Cover.patchSplit D.C.m).symm.contDiff
    have hi : ContDiff ℝ 2 (fun r : ℝ ↦ (x,r)) := contDiff_const.prodMk contDiff_id
    exact hp.comp_contDiffOn (hζc.comp hi.contDiffOn
      (fun _ h ↦ ⟨hW hx,hR (Ioo_subset_Icc_self h)⟩))
  · exact fun x hx R hr ↦ ⟨(hroot x hx R hr).1,(hroot x hx R hr).2.2.1⟩

#print axioms work_covered

end DefinableGradient.Polar.Exclusion
