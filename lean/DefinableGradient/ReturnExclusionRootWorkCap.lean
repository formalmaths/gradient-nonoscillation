module

public import DefinableGradient.ReturnExclusionRootCenter
public import DefinableGradient.ReturnExclusionWorkApply
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), survival and the cap for the chosen work disk -/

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
variable {U₀ U₁ U₂ G : Set ℝ} {ρ : ℝ} {S : Set (Point D.C.k × ℝ)}
    {w k : Point D.C.m × ℝ → ℝ} {W₄ : Set (Point D.C.m)}
    {l : ℕ+} {α : Point l} {h : Point D.C.m → Point l}

/-- Proposition 6.8 (prop:return), eq:return-time-radius to
eq:return-cap-times. Use the actual disk and the work conclusions
of Lemma 6.5. Lemma 6.1 gives the gap and survival for this same
work. The angular variation estimate and the finite covering by
quarter caps then give a single cap for the entire time filter. -/
theorem work_cap
    (hvar : ∀ s ∈ U₀, ∀ t ∈ U₀, s < t → Icc s t ⊆ U₀ →
      (∫ r in s..t, ‖deriv D.C.ω r‖) < ρ / 4)
    (hfin : S.Finite) (hne : S.Nonempty) (hr : ∀ ν ∈ S, ν.2 = ρ)
    (hcap : {z : Point D.C.k | ‖z‖ = 1} = ⋃ ν ∈ S, D.capAt (ν.1, ν.2 / 4))
    (h₁ : U₁ ∈ D.C.𝓓) (hs : U₁ ⊆ D.C.𝓙 ∩ D.C.B ⁻¹' U)
    (hcut : U₁ ∩ D.C.cut a (1 / 8) ⊆ U₀) (hrec : Recurrent D.C.J D.C.𝓓 (D.C.J \ D.C.cut a (1 / 16)))
    (h₄ : W₄ ∈ (D₀).family) (hw : IsOpen W₄)
    (h₂ : U₂ ∈ D.C.𝓓) (h₂' : U₂ ∩ (D₀).Ldisk ⊆ (D₀).times ∩ (D₀).y ⁻¹' W₄)
    (hb : Bornology.IsBounded (w '' (W₄ ×ˢ univ))) (hcont : ContinuousOn w (W₄ ×ˢ univ))
    (hn : ∀ x ∈ W₄, ∀ E : ℝ, 0 ≤ k (x, E))
    (hint : ∀ x ∈ W₄, ∀ s t : ℝ, s < t → w (x,t) - w (x,s) = ∫ E in s..t, k (x,E))
    (htoll : ∀ s ∈ U₂ ∩ (D₀).Ldisk, ∀ t ∈ U₂ ∩ (D₀).Ldisk, s ≤ t → Icc s t ⊆ U₂ ∩ (D₀).Ldisk →
      w ((D₀).y t,D.C.energy t) - w ((D₀).y s,D.C.energy s) ≤ 1 / 512 -
        (16 : ℝ)⁻¹ * Metric.diam ((fun r ↦ ‖profile (D₀).toWidth r‖) '' Icc s t))
    (hgrid : WorkGrid D.C.S W₄ w l α h) :
    ∃ G ∈ D.C.𝓓, G ⊆ U₁ ∩ U₂ ∧
      G ∩ u₀ ⁻¹' Icc 0 1 ⊆ (D₀).Ldisk ∩ (D₀).y ⁻¹' W₄ ∧
      (∀ t ∈ G ∩ u₀ ⁻¹' Icc 0 1, |‖(D₀).z t‖ - u₀ t| < 1 / 16 ∧ (u₀ t = 1 → ‖(D₀).z t‖ = 1)) ∧
      ∃ E₁ E₂ : Point D.C.m → ℝ, ContinuousOn E₁ W₄ ∧ ContinuousOn E₂ W₄ ∧
        D.C.S.DefScalar W₄ E₁ ∧ D.C.S.DefScalar W₄ E₂ ∧
        (∀ y ∈ W₄, E₁ y < E₂ y ∧ 1 / 256 ≤ ∫ r in E₁ y..E₂ y, k (y,r)) ∧
        (∀ T ∈ D.C.𝓓, ∃ t ∈ qualified D.C G u₀ (D₀).y E₁ E₂, Icc t.1 t.2.2.2 ⊆ T) ∧
        ∃ ν ∈ S, capTimes D U₀ G u₀ (D₀).y E₁ E₂ ν = D.C.𝓓 := by
  obtain ⟨hk,_,hf⟩ := work_family D.C ha hU ho hc A hA
  obtain ⟨hy,_,_,_⟩ := continuous_visits D₀ hk
  obtain ⟨G,hG,hsub,hL,hradius⟩ := time_radius D₀ hk h₁ h₂ hs h₄ h₂'
  have hu (t) (ht : t ∈ G) : u₀ t = (a (D.C.B t))⁻¹ * D.C.ρ t := time_profile D₀ (hs (hsub ht).1)
  have hW : W₄ ∈ D.C.baseFamily := by rw [hf] at h₄; exact h₄.1
  have hL' : (D₀).Ldisk ⊆ (D₀).times := by rw [(D₀).inDisk]; exact inter_subset_left
  obtain ⟨E₁,E₂,he₁,he₂,hd₁,hd₂,hgap,hret⟩ :=
    survival D.C ha hU hW ho hw hc hrec hG (hsub.trans (inter_subset_inter_left _ hs))
      (u := u₀) (fun t h ↦ ⟨norm_nonneg _,hu t h⟩) hy hL' hL hcont hb hn hint htoll hgrid
  have hfam := cap_family D ha (hsub.trans inter_subset_left)
    (hs.trans inter_subset_left) hcut hu hvar hr hcap hret
  exact ⟨G,hG,hsub,hL,hradius,E₁,E₂,he₁,he₂,hd₁,hd₂,hgap,hret,
    fixed_cap D hfin hne hfam⟩

#print axioms work_cap

end DefinableGradient.Polar.Exclusion
