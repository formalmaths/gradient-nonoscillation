module

public import DefinableGradient.ReturnExclusionEndData

/-! # The endpoint data of an individual return band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
local notation "I₀" => (Ioo 0 D.radius)
local notation "J₀" => ({0, D.radius} : Set ℝ)
variable {O : Set (Point (D.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-traces through
eq:return-band-positions). Extract the endpoints before the common
finite intersection and carry all four clauses of Setting 5.5 down
to each further open member. -/
theorem endpoints {F : Point μ × ℝ → ℝ} {σ : Point μ × ℝ → Point κ}
    {V : Point μ × ℝ → Point μ} {P : Point μ × ℝ → Point κ}
    (hO : O ∈ D.C.polarFamily) (ho : IsOpen O) (hs : O ⊆ smallDomain D.C)
    (hreg :
      let H := O ×ˢ I₀
      ContDiffOn ℝ 2 F H ∧ Cap.DefGraph D.C.S H (singletonCoord ∘ F) ∧
      ContDiffOn ℝ 2 σ H ∧ Cap.DefGraph D.C.S H σ ∧ MapsTo σ H D.cap ∧
      ContDiffOn ℝ 2 V H ∧ Cap.DefGraph D.C.S H V ∧ ContDiffOn ℝ 2 P H ∧ Cap.DefGraph D.C.S H P)
    (hdata : ∀ t ∈ O ×ˢ I₀, F t ∈ D.energies D.cap t.1)
    (hder : ∀ y ∈ O, ∀ s ∈ I₀,
      gradient (fun z ↦ F (z, s)) y = toEuclideanLin (D.L.gbar y) (V (y, s)) +
        toEuclideanLin (jacobian (fun z ↦ σ (z, s)) y).transpose (P (y, s)) ∧
      0 < deriv (fun t ↦ F (y, t)) s ∧
      deriv (fun t ↦ F (y, t)) s = ⟪P (y, s), deriv (fun t ↦ σ (y, t)) s⟫ ∧
      ‖deriv (fun t ↦ σ (y, t)) s‖ ≤ 2 * (D.C.k.val : ℝ))
    (hG :
      let H := O ×ˢ I₀
      let h := fun z ↦ compactify (concatenate (V z) (P z))
      let G := fun z ↦ concatenate (singletonCoord (F z)) (concatenate (σ z) (h z))
      ContDiffOn ℝ 1 G H ∧ Bornology.IsBounded (G '' H) ∧ Cap.DefGraph D.C.S H G) :
    ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ O ∧
      ∀ U ∈ D.C.polarFamily, IsOpen U → U ⊆ W →
      ∃ (E : ℝ → Point μ → ℝ) (σEnd : ℝ → Point μ → Point κ)
        (hEnd : ℝ → Point μ → Point (μ + κ)) (vEnd : ℝ → Point μ → Point μ)
        (pEnd : ℝ → Point μ → Point κ) (mEnd : ℝ → Point μ → ℝ),
      (∀ r ∈ J₀,
        ContDiffOn ℝ 2 (E r) U ∧ D.C.S.DefScalar U (E r) ∧
        ContDiffOn ℝ 2 (σEnd r) U ∧ D.C.S.DefMap U (σEnd r) ∧ MapsTo (σEnd r) U D.cap ∧
        ContDiffOn ℝ 2 (hEnd r) U ∧ D.C.S.DefMap U (hEnd r)) ∧
      (∀ y ∈ U,
        let I := Ioo (E 0 y) (E D.radius y)
        E 0 y < E D.radius y ∧ StrictMonoOn (fun s ↦ F (y, s)) I₀ ∧
        BijOn (fun s ↦ F (y, s)) I₀ I ∧ I ⊆ D.energies D.cap y) ∧
      (∀ y ∈ U, ∀ r ∈ J₀,
        Tendsto (fun t ↦ (F t, σ t, compactify (concatenate (V t) (P t)))) (𝓝[U ×ˢ I₀] (y, r))
          (𝓝 (E r y, σEnd r y, hEnd r y)) ∧
        Tendsto (fun s ↦ ‖gradient (fun z ↦ F (z, s)) y - gradient (E r) y‖ +
          ‖fderiv ℝ (fun z ↦ σ (z, s)) y - fderiv ℝ (σEnd r) y‖) (𝓝[I₀] r) (𝓝 0)) ∧
      ∀ r ∈ J₀, ∀ y ∈ U,
        concatenate (vEnd r y) (pEnd r y) = decode (hEnd r y) ∧
        0 ≤ mEnd r y ∧ mEnd r y = D.cost y (vEnd r y) (pEnd r y) := by
  let h := fun z ↦ compactify (concatenate (V z) (P z))
  let G := fun z ↦ concatenate (singletonCoord (F z)) (concatenate (σ z) (h z))
  obtain ⟨W,hw,how,hwo,hW⟩ := End.extension D hO ho (G := G) hG.1 hG.2.1 hG.2.2
  refine ⟨W,hw,how,hwo,?_⟩
  intro U hu hou huw
  obtain ⟨L,hL⟩ := hW U hu hou huw
  let E := fun r ↦ End.energy μ κ ∘ L r
  let Z := fun r ↦ End.position μ κ ∘ L r
  let H := fun r ↦ End.vectors μ κ ∘ L r
  have huo := huw.trans hwo
  have hsub : U ×ˢ I₀ ⊆ O ×ˢ I₀ := prod_mono huo (Subset.refl _)
  have ht (y) (hy : y ∈ U) (r) (hr : r ∈ J₀) := End.limits F σ h (L r) hou hy
    (hL r hr).2.1 (hG.1.mono hsub) ((hL r hr).2.2 y hy).1 ((hL r hr).2.2 y hy).2
  obtain ⟨v,p,a,ha⟩ := End.decode_data D (huo.trans hs) H
  refine ⟨E,Z,H,v,p,a,?_,?_,ht,ha⟩
  · intro r hr
    obtain ⟨hc,hd,hc',hd',hc'',hd''⟩ := End.regular (k := κ) (Nat.succ_pos _)
      ((polar_tests_original D.C).1.members _ hu).2 (hL r hr).1 (hL r hr).2.1
    refine ⟨hc,hd,hc',hd',?_,hc'',hd''⟩
    intro y hy
    have he := (ht y hy r hr).1
    exact (End.positions D hy hr (w := fun t ↦ concatenate (V t) (P t))
      (hreg.2.2.2.2.1.mono_left hsub) he.snd_nhds.fst_nhds he.snd_nhds.snd_nhds).1
  · intro y hy
    exact End.labels D hy E (fun s hs ↦ (hder y (huo hy) s hs).2.1)
      (fun s hs ↦ hdata (y, s) ⟨huo hy,hs⟩) (fun r hr ↦ (ht y hy r hr).1.fst_nhds)

#print axioms endpoints

end DefinableGradient.Polar.Exclusion
