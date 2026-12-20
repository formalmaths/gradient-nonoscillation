module

public import DefinableGradient.ReturnExclusionSectionSharp
public import DefinableGradient.ReturnExclusionRootWorkCap

/-! # From the polar field to the fixed cap of the excursions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Return WidthVisits

set_option maxHeartbeats 2400000 in
-- The dependent cap and band indices persist through the chart and work estimates.
/-- Proposition 6.8 (prop:return, through eq:return-cap-times).
Choose the finite cover and the common observations, then the late
annulus, the anchored disk and its work. Obtain a single cap for
which the entire time filter admits the prescribed excursions. -/
theorem chosen_cap (D : CapData) :
    ∃ (a : Point D.C.m → ℝ) (ha : a ∈ D.C.accessed)
      (U : Set (Point D.C.m)) (hU : U ∈ D.C.baseFamily) (ho : IsOpen U) (hc : ContDiffOn ℝ 3 a U)
      (A : Anchored) (hA : A.toDisk = unitDisk (workWidth D.C ha hU ho hc)),
    let X := unitVisits A hA
    let u := fun t ↦ ‖profile (workWidth D.C ha hU ho hc) t‖
    ∃ W₄ ∈ X.family, IsOpen W₄ ∧ W₄ ⊆ X.W ∧ ∃ P ∈ D.C.polarFamily, IsOpen P ∧
    ∃ U₀ ∈ D.C.exterior, U₀ ⊆ times D.C P ∧
    ∃ G ∈ D.C.𝓓, G ∩ u ⁻¹' Icc 0 1 ⊆ X.Ldisk ∩ X.y ⁻¹' W₄ ∧
    (∀ t ∈ G ∩ u ⁻¹' Icc 0 1, |‖X.z t‖ - u t| < 1 / 16 ∧ (u t = 1 → ‖X.z t‖ = 1)) ∧
    ∃ E₁ E₂ : Point D.C.m → ℝ, ContinuousOn E₁ W₄ ∧ ContinuousOn E₂ W₄ ∧
      D.C.S.DefScalar W₄ E₁ ∧ D.C.S.DefScalar W₄ E₂ ∧ (∀ x ∈ W₄, E₁ x < E₂ x) ∧
    ∃ ν ∈ D.parameters, ν.2 < 1 / 25 ∧
    (∀ s ∈ U₀, ∀ t ∈ U₀, s < t → Icc s t ⊆ U₀ →
      (∫ r in s..t, ‖deriv D.C.ω r‖) < ν.2 / 4) ∧
    capTimes D U₀ G u X.y E₁ E₂ ν = D.C.𝓓 := by
  classical
  obtain ⟨k, M, hk, hM, O₀, hO₀, ho₀, hs₀, W₀, hW₀, hw₀, hm, herror⟩ := field_error D.C D.L
  obtain ⟨n, S, f, hS, N, hN, ρ, hρ, T, htf, htn, hts, htr, hr₁, hr₂, hcover, A, hA, ha, hA₀,
    hν, j, l, F, I, hatlas⟩ := finite_atlas D (k := k) hM hO₀ ho₀ hs₀
  let : Fintype T := htf.fintype
  let ι := Σ ν : T, Fin (j ν)
  let p := fun i : ι ↦ i.1.val
  let J := fun i : ι ↦ F i.1 i.2
  have hr (i : ι) : (p i).2 = ρ := htr _ i.1.property
  have hb (i : ι) : Nonempty (BandData D f (hν i.1) A (J i)) := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hatlas i.1
    exact h i.2
  let B := fun i : ι ↦ Classical.choice (hb i)
  obtain ⟨W, hW, hw, hWA, K, α, hK, hα, hgf, hgraphs, hbnd, P, hP, hpo, hPW, hdec,
    q, g, hg, hz, hctrl⟩ :=
    observations D (ι := ι) (p := p) (G := J) (hν := fun i ↦ hν i.1) B
      (k := k) hM hr hA ha
  obtain ⟨U₀, hU₀, ht₀, hvar⟩ := variation D.C D.L hP hρ.1
  obtain ⟨a, hacc, U₁, h₁, U, hU, ho, hc, hs, hcut, hrec, W₂, hW₂, hw₂, h₂u, O, E, R, Z,
    hOP, hO₂, hop, hdO, hpair, hzc, hzb, hzd, hR, hdR, hRE, hdet, hbound, hpay, hsharp, hrow⟩ :=
    final_region D.C D.L hM hW₀ hw₀ hm hU₀ hP hpo hg
  have hOA := (hOP.trans hPW).trans hWA
  have hOU : O ⊆ Lift.cylinder U (Ioi 0) := fun _ h ↦ ⟨h₂u (hO₂ h).1, (hO₂ h).2⟩
  have hband := work_bands D (p := p) (G := J) (hν := fun i ↦ hν i.1) B hr hdO hOA
  obtain ⟨disk, hdisk, hunit, hball, hrot, hθ, hθd⟩ := unit_visits (workWidth D.C hacc hU ho hc)
  let X := unitVisits disk hdisk
  obtain ⟨hγ, _, hsmall⟩ := gamma_bounds D.C k
  obtain ⟨W₄, h₄, hw₄, Y, hY, hy₄, h₄₃, U₂, h₂, hwork, w, d, r, c, H, hwb, hwc, hdd,
    hdn, hfinite, hint, hnn, htoll, hgrid, hrows⟩ :=
    work_at D.C hacc hU ho hc disk hdisk D.L
      (q := ⟨_, Nat.mul_pos (Nat.succ_pos D.C.m) (Nat.succ_pos (D.C.m + 1))⟩)
      (Z := Z) (F := J) (L := R) (O := O)
      (factor_bounds D.C hM).1 hγ hρ.1 hsmall
      hW₂ h₂u hw₂ hzc hzb hzd hO₂ (hOP.trans hP.1) hop hdO hR hdR hpay hband
  obtain ⟨G, hG, hsub, hL, hradius, E₁, E₂, he₁, he₂, hd₁, hd₂, hgap, hret, ν, hcap, hfixed⟩ :=
    work_cap D hacc hU ho hc disk hdisk hvar htf htn htr hcover h₁ hs hcut hrec h₄ hw₄
      h₂ hwork hwb hwc hdn hint htoll hgrid
  refine ⟨a, hacc, U, hU, ho, hc, disk, hdisk, W₄, h₄, hw₄, h₄₃, P, hP, hpo, U₀, hU₀, ht₀,
    G, hG, hL, hradius, E₁, E₂, he₁, he₂, hd₁, hd₂, fun x hx ↦ (hgap x hx).1, ν, hts hcap,
    (htr ν hcap).trans_lt hρ.2, ?_, hfixed⟩
  rw [htr ν hcap]
  exact hvar

#print axioms chosen_cap

end DefinableGradient.Polar.Exclusion
