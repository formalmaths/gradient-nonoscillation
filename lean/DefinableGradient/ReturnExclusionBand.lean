module

public import DefinableGradient.ReturnExclusionBandChain
public import DefinableGradient.ReturnExclusionEnd

/-! # The common family of normalized bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData)
local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "δ" => (κ + (μ + κ))
variable {f : AtlasInput D → AtlasTriple D} {ν : Point D.C.k × ℝ}
    {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-normalization through
eq:return-band-positions). Normalize one atlas selection, take
its two endpoint traces and restrict to any smaller open member. -/
theorem single_band (hO : O ∈ D.C.polarFamily) (ho : IsOpen O) (hs : O ⊆ smallDomain D.C)
    (hf : AtlasGraph D (Levels.triple ∘ f)) (hν : ν ∈ D.parameters)
    (hF : ContDiffOn ℝ 2 F (O ×ˢ Ioo 0 ν.2) ∧
      Cap.DefGraph D.C.S (O ×ˢ Ioo 0 ν.2) (singletonCoord ∘ F))
    (hmin : ∀ y ∈ D.C.polarDomain, ∀ E ∈ D.energies (D.capAt ν) y,
      f (ν, y, E) ∈ D.level ν y E ∧
      ∀ x ∈ D.level ν y E, cost D y (f (ν, y, E)) ≤ cost D y x)
    (hr : ∀ z ∈ O ×ˢ Ioo 0 ν.2, F z ∈ D.energies (D.capAt ν) z.1)
    (hp : ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2, 0 < deriv (fun t ↦ F (y, t)) s)
    (hsm :
      let X := fun z ↦ f (ν, z.1, F z)
      let H := O ×ˢ Ioo 0 ν.2
      ContDiffOn ℝ 2 (fun z ↦ (X z).1) H ∧ ContDiffOn ℝ 2 (fun z ↦ (X z).2.1) H ∧
      ContDiffOn ℝ 2 (fun z ↦ (X z).2.2) H)
    (hc :
      let X := fun z ↦ f (ν, z.1, F z)
      ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
      let v := deriv (fun t ↦ (X (y, t)).1) s
      let x := X (y, s)
      ‖v‖ ≤ 2 * D.C.k.val ∧ deriv (fun t ↦ F (y, t)) s = D.L.a y * ⟪x.2.2, v⟫ ∧
      gradient (fun u ↦ F (u, s)) y =
        x.2.1 + D.L.a y • toEuclideanLin (jacobian (fun u ↦ (X (u, s)).1) y)ᵀ x.2.2) :
    ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ O ∧
      ∀ U ∈ D.C.polarFamily, IsOpen U → U ⊆ W → Nonempty (BandData D f hν U F) := by
  let H := O ×ˢ Ioo 0 ν.2
  let X : Point μ × ℝ → AtlasTriple D := fun z ↦ f (ν,z.1,F z)
  let σ := fun z ↦ (X z).1
  have hm (z) (hz : z ∈ H) : (ν,z.1,F z) ∈ D.attained := ⟨hν,hO.1 hz.1,hr z hz⟩
  have hM (z) (hz : z ∈ H) := band_minimum D (X := X) hν (z := z) (hO.1 hz.1)
    (hmin z.1 (hO.1 hz.1) _ (hr z hz))
  have hcap : MapsTo σ H (D.capAt ν) := fun _ hz ↦ (hM _ hz).1
  obtain ⟨hσd,hVd,hPd⟩ := band_graphs D hν hf (Atlas.cylinder_def D hO.2.1 ν.2) hm hF.2
  obtain ⟨hV,hP⟩ := band_smooth D (X := X) (H := H) (fun _ h ↦ hO.1 h.1) hsm.2.1 hsm.2.2
  have hder := band_chain D (ν := ν) (X := X) (F := F) hO hp hc
  have hG := band_packet D (X := X) hm hF.1 hF.2 hsm.1 hσd hcap hV hVd hP hPd
  obtain ⟨W,hW,hw,hwo,hend⟩ := endpoints (bandCap D hν) (F := F) (σ := σ)
    (V := bandV D X) (P := bandP D X)
    hO ho hs ⟨hF.1,hF.2,hsm.1,hσd,hcap,hV,hVd,hP,hPd⟩ hr hder hG
  refine ⟨W,hW,hw,hwo,?_⟩
  intro U hU hu huW
  have hUO := huW.trans hwo
  have ht : U ×ˢ Ioo 0 ν.2 ⊆ H := prod_mono_left hUO
  obtain ⟨E,σEnd,hEnd,vEnd,pEnd,mEnd,hends,hlabels,hlimits,htrace⟩ := hend U hU hu huW
  refine ⟨⟨E,σEnd,hEnd,vEnd,pEnd,mEnd,⟨hU,hu,hUO.trans hs⟩,?_,hends,hlabels,
    ?_,?_,hlimits,htrace⟩⟩
  · exact ⟨hF.1.mono ht,band_restrict D one_pos hU hUO hF.2,
      hsm.1.mono ht,band_restrict D D.C.k.pos hU hUO hσd,hcap.mono_left ht,
      hV.mono ht,band_restrict D (Nat.succ_pos _) hU hUO hVd,
      hP.mono ht,band_restrict D D.C.k.pos hU hUO hPd⟩
  · exact fun z hz ↦ (hM z (ht hz)).2
  · exact fun y hy ↦ hder y (hUO hy)

#print axioms single_band

/-- Proposition 6.8 (prop:return, eq:return-band-end to
eq:return-band-positions). Take the finite intersection O₂ of all
trace restrictions inside O₁. The cap-dependent atlas bases may
be larger than O₁. -/
theorem bands {ι : Type} [Finite ι] {A : ι → Set (Point μ)}
    {p : ι → Point D.C.k × ℝ} {G : ι → Point μ × ℝ → ℝ}
    (hO : O ∈ D.C.polarFamily) (ho : IsOpen O) (hs : O ⊆ smallDomain D.C)
    (hA : ∀ i, O ⊆ A i) (hf : AtlasGraph D (Levels.triple ∘ f)) (hν : ∀ i, p i ∈ D.parameters)
    (hF : ∀ i, ContDiffOn ℝ 2 (G i) (A i ×ˢ Ioo 0 (p i).2) ∧
      Cap.DefGraph D.C.S (A i ×ˢ Ioo 0 (p i).2) (singletonCoord ∘ G i))
    (hmin : ∀ i, ∀ y ∈ D.C.polarDomain, ∀ E ∈ D.energies (D.capAt (p i)) y,
      f (p i, y, E) ∈ D.level (p i) y E ∧
      ∀ x ∈ D.level (p i) y E, cost D y (f (p i, y, E)) ≤ cost D y x)
    (hr : ∀ i, ∀ z ∈ A i ×ˢ Ioo 0 (p i).2, G i z ∈ D.energies (D.capAt (p i)) z.1)
    (hp : ∀ i, ∀ y ∈ A i, ∀ s ∈ Ioo 0 (p i).2, 0 < deriv (fun t ↦ G i (y, t)) s)
    (hsm : ∀ i,
      let X := fun z ↦ f (p i, z.1, G i z)
      let H := A i ×ˢ Ioo 0 (p i).2
      ContDiffOn ℝ 2 (fun z ↦ (X z).1) H ∧ ContDiffOn ℝ 2 (fun z ↦ (X z).2.1) H ∧
      ContDiffOn ℝ 2 (fun z ↦ (X z).2.2) H)
    (hc : ∀ i,
      let X := fun z ↦ f (p i, z.1, G i z)
      ∀ y ∈ A i, ∀ s ∈ Ioo 0 (p i).2,
      let v := deriv (fun t ↦ (X (y, t)).1) s
      let x := X (y, s)
      ‖v‖ ≤ 2 * D.C.k.val ∧ deriv (fun t ↦ G i (y, t)) s = D.L.a y * ⟪x.2.2, v⟫ ∧
      gradient (fun u ↦ G i (u, s)) y =
        x.2.1 + D.L.a y • toEuclideanLin (jacobian (fun u ↦ (X (u, s)).1) y)ᵀ x.2.2) :
    ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ O ∧
      ∀ i, Nonempty (BandData D f (hν i) W (G i)) := by
  have h (i : ι) : ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ O ∧
      ∀ U ∈ D.C.polarFamily, IsOpen U → U ⊆ W → Nonempty (BandData D f (hν i) U (G i)) := by
    have ht : O ×ˢ Ioo 0 (p i).2 ⊆ A i ×ˢ Ioo 0 (p i).2 := prod_mono_left (hA i)
    exact single_band D hO ho hs hf (hν i)
      ⟨(hF i).1.mono ht,band_restrict D one_pos hO (hA i) (hF i).2⟩
      (hmin i) (fun z hz ↦ hr i z (ht hz)) (fun y hy ↦ hp i y (hA i hy))
      ⟨(hsm i).1.mono ht,(hsm i).2.1.mono ht,(hsm i).2.2.mono ht⟩
      (fun y hy ↦ hc i y (hA i hy))
  choose W hw ho' _ husing using h
  obtain ⟨hm,hm'⟩ := polar_intersection D hO ho hw ho'
  exact ⟨_,hm,hm',inter_subset_left,fun i ↦ husing i _ hm hm'
    (inter_subset_right.trans (iInter_subset _ i))⟩

#print axioms bands


end DefinableGradient.Polar.Exclusion
