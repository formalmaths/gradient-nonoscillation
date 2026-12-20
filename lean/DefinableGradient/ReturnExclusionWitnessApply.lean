module

public import DefinableGradient.ReturnExclusionWitnessArcs
public import DefinableGradient.ReturnExclusionWorkFamily

/-! # Transfer of the signed witnesses to the common physical base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open Bands Levels.Choice Levels.EnergyBands ScalarCounts
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
variable {ν : Point D.C.k × ℝ} {W₆ W₈ W₉ : Set (Point D.C.m)}
    {O : Set (Point (D.C.m + 1))} {a : Point D.C.m → ℝ}
    {g : Point D.C.m × ℝ → Point D.C.m × ℝ}
    {E : Fin 2 → Point D.C.m → ℝ} {𝒢 : Set (Point (D.C.m + 1) → ℝ)}
variable {U : Set (Point D.C.m)} {U₀ G L : Set ℝ} {u : ℝ → ℝ}
    {c : ℝ → Point D.C.m} {Δ : Set ℝ} {ρ : ℝ}
local notation "r₀" => Lift.Annulus.quotient a
local notation "v₀" => (Lift.Annulus.quotient a ∘ D.C.Q)

/-- Proposition 6.8 (prop:return, eq:return-witnesses and eq:return-signs).
Transfer each contact test, with its entire sign vector, to a common
base point by the equalities of retained indicator functions. -/
theorem witnesses (hc : ContDiffOn ℝ 3 a U) (ho : IsOpen U)
    (hp : ∀ x ∈ U, 0 < a x) (h₉ : W₉ ∈ D.C.baseFamily) (h₉u : W₉ ⊆ U)
    (hν : capTimes D U₀ G u c (E 0) (E 1) ν = D.C.𝓓)
    (hg : G ∩ u ⁻¹' Icc 0 1 ⊆ L) (hu : ∀ t ∈ G, u t = (a (D.C.B t))⁻¹ * D.C.ρ t)
    (h₀ : U₀ ⊆ D.C.positiveTimes) (hρ : ρ < 1 / 25)
    (hvar : ∀ s ∈ U₀, ∀ t ∈ U₀, s < t → Icc s t ⊆ U₀ →
      (∫ r in s..t, ‖deriv D.C.ω r‖) < ρ / 4)
    (hΔ : Δ ⊆ 𝕍) (hvol : ENNReal.ofReal (3 / 20) < volume Δ)
    (h8 : W₉ ⊆ W₈)
    (hy : ∀ x ∈ W₈, ∀ v ∈ 𝕍, Lift.pair x (v * a x) ∈ O)
    (hcenter : ∀ t ∈ L, D.C.B t ∈ W₈ → u t ∈ 𝕍 → (g (D.C.B t, u t)).1 = c t)
    (hret : ∀ x ∈ W₉, ∀ x' ∈ W₉, ∀ v ∈ Δ,
       ∀ i σ, ((x, v) ∈ witness D ν W₈ O a g E 𝒢 i σ ↔
          (x', v) ∈ witness D ν W₈ O a g E 𝒢 i σ))
    {x : Point D.C.m} (hx : x ∈ W₉) :
    ∃ v ∈ Δ, ∃ p : ℝ × ℝ, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U₀ ∩ D.C.ω ⁻¹' D.capAt ν ∧
      let y := Lift.pair x (v * a x)
      y ∈ O ∧ ∃ z : Fin 2 → Point κ,
        (∀ i, z i ∈ D.capAt ν ∩ D.dirs y ∧
          ‖D.L.Z (y,z i)‖ ≤ |witnessRate D a y (z i)| ∧
          orientation i * (D.L.f (y,z i) - E i (g (x,v)).1) < 0) ∧
        ∀ G' ∈ 𝒢, ∀ i : Fin 2,
          let t := if i = 0 then p.1 else p.2
          Real.sign (D.L.f (y,z i) - G' y) = Real.sign (D.C.energy t - G' (D.C.Q t)) := by
  obtain ⟨v,hv,p,hlt,hi,harcs⟩ := actual_arcs D hc ho hp h₉ h₉u hν hg hu h₀ hρ hvar hΔ hvol
  let y := Lift.pair x (v * a x)
  refine ⟨v,hv,p,hlt,hi,hy x (h8 hx) v (hΔ hv),?_⟩
  let τ := fun i : Fin 2 ↦ if i = 0 then p.1 else p.2
  have hz (i : Fin 2) : ∃ z ∈ D.capAt ν ∩ D.dirs y,
      ‖D.L.Z (y,z)‖ ≤ |witnessRate D a y z| ∧
      orientation i * (D.L.f (y,z) - E i (g (x,v)).1) < 0 ∧
      ∀ G' : 𝒢, Real.sign (D.L.f (y,z) - G'.val y) = (actualSigns D 𝒢 (τ i) G').val := by
    obtain ⟨ht,hb,hv',hleg,hω,he⟩ := harcs i
    have hmem : τ i ∈ Icc p.1 p.2 := by
      unfold τ
      split
      · exact left_mem_Icc.mpr hlt.le
      · exact right_mem_Icc.mpr hlt.le
    have hh := hi hmem
    have hu' : u (τ i) = v := hv'
    have hc' := hcenter (τ i) ht.2 (h8 hb) (by rw [hu']; exact hΔ hv)
    rw [hu'] at hc'
    have hw := witness_contact D hc ho hp hy i 𝒢 (h₀ hh.1) hh.2 (h₉u hb) (h8 hb)
      (hΔ hv) (hu'.symm.trans (hu _ ht.1)) hleg hω he hc'
    have hw' := (hret _ hb x hx _ hv _ _).mp hw
    obtain ⟨_,_,_,z,hz,rfl,_,hZ,hE,hs⟩ := hw'
    exact ⟨z,hz,hZ,hE,hs⟩
  choose z hz hZ hE hs using hz
  exact ⟨z,fun i ↦ ⟨hz i,hZ i,hE i⟩,fun G' hG i ↦ hs i ⟨G',hG⟩⟩

#print axioms witnesses

open WidthVisits
variable (ha : a ∈ D.C.accessed) (hU : U ∈ D.C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) (J : Anchored)
    (hJ : J.toDisk = unitDisk (workWidth D.C ha hU ho hc))
local notation "V₀" => unitVisits J hJ
local notation "u₀" => (fun t ↦ ‖profile (workWidth D.C ha hU ho hc) t‖)

/-- Proposition 6.8 (prop:return, eq:return-retained through eq:return-signs).
Apply the center identity on the original disk and both directed
contacts, retaining avoidance at the center and at the base point. -/
theorem witnesses_at {A B : Point D.C.m → Set ℝ}
    (h₉ : W₉ ∈ (V₀).family) (h8 : W₉ ⊆ W₈)
    (hν : capTimes D U₀ G u₀ (V₀).y (E 0) (E 1) ν = D.C.𝓓)
    (hg : G ∩ u₀ ⁻¹' Icc 0 1 ⊆ (V₀).Ldisk) (hgu : G ⊆ D.C.𝓙 ∩ D.C.B ⁻¹' U)
    (h₀ : U₀ ⊆ D.C.positiveTimes) (hρ : ρ < 1 / 25)
    (hvar : ∀ s ∈ U₀, ∀ t ∈ U₀, s < t → Icc s t ⊆ U₀ →
      (∫ r in s..t, ‖deriv D.C.ω r‖) < ρ / 4)
    (hΔ : Δ ⊆ 𝕍) (hvol : ENNReal.ofReal (3 / 20) < volume Δ)
    (hy : ∀ x ∈ W₈, ∀ v ∈ 𝕍, Lift.pair x (v * a x) ∈ O)
    (hθ : ∀ x ∈ W₈, ∀ v ∈ 𝕍, ∀ z : Point κ, ‖z‖ = 1 →
      (V₀).θ ((g (x,v)).1,(g (x,v)).2 • z) = (x,(v * a x) • z))
    (hm : MapsTo g (W₈ ×ˢ 𝕍) ((V₀).W ×ˢ 𝔸))
    (hret : ∀ x ∈ W₉, ∀ x' ∈ W₉, ∀ c ∈ W₉, ∀ v ∈ Δ,
      (g (x,v)).2 ∉ A c ∧ v ∉ B x ∧
      ∀ i σ, ((x,v) ∈ witness D ν W₈ O a g E 𝒢 i σ ↔
        (x',v) ∈ witness D ν W₈ O a g E 𝒢 i σ)) :
    ∃ x ∈ W₉, ∃ v ∈ Δ, (g (x,v)).1 ∈ W₉ ∧
      (g (x,v)).2 ∉ A (g (x,v)).1 ∧ v ∉ B x ∧
      ∃ p : ℝ × ℝ, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U₀ ∩ D.C.ω ⁻¹' D.capAt ν ∧
      let y := Lift.pair x (v * a x)
      y ∈ O ∧ ∃ z : Fin 2 → Point κ,
        (∀ i, z i ∈ D.capAt ν ∩ D.dirs y ∧
          ‖D.L.Z (y,z i)‖ ≤ |witnessRate D a y (z i)| ∧
          orientation i * (D.L.f (y,z i) - E i (g (x,v)).1) < 0) ∧
        ∀ G' ∈ 𝒢, ∀ i : Fin 2,
          let t := if i = 0 then p.1 else p.2
          Real.sign (D.L.f (y,z i) - G' y) = Real.sign (D.C.energy t - G' (D.C.Q t)) := by
  obtain ⟨x,hx,hex⟩ := retained_center (V₀).toAnchored h₉ h8 hθ hm
  have h₉' := h₉
  rw [(work_family D.C ha hU ho hc J hJ).2.2] at h₉'
  have hu (t) (ht : t ∈ G) : u₀ t = (a (D.C.B t))⁻¹ * D.C.ρ t := time_profile V₀ (hgu ht)
  obtain ⟨v,hv,h⟩ := witnesses D hc ho (fun _ h ↦ ha.1.1 _ (hU.1 h))
    h₉'.1 h₉'.2 hν hg hu h₀ hρ hvar hΔ hvol h8 hy
    (fun _ ht hb hu' ↦ actual_center V₀ hθ hm ht hb hu')
    (fun _ h _ h' _ hv' ↦ (hret _ h _ h' _ hx _ hv').2.2) hx
  have hv' := hex v (hΔ hv)
  obtain ⟨hA,hB,_⟩ := hret x hx x hx _ hv' v hv
  exact ⟨x,hx,v,hv,hv',hA,hB,h⟩

#print axioms witnesses_at


end DefinableGradient.Polar.Exclusion
