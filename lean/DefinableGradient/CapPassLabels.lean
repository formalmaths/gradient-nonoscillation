module

public import DefinableGradient.CapPassInside

/-! # Interior sequences and moving-base label recovery -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Passage
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {r a b c : ℝ}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "V₀" => D.vEnd r y
local notation "P₀" => D.pEnd r y
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "R₀" => jacobian (D.σEnd r) y
local notation "Δ₀" => D.diff (D.E r)
local notation "ε₀" => (1 - 2 * r / D.radius)

/-- Lemma 5.15 (nri:cap:end). Take times tending to the contact
from inside the band, then choose labels using the increasing bijection. -/
theorem sequences (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hi : Icc a b ⊆ D.J) (hc : c ∈ Icc a b) (he : Δ₀ c = 0)
    {γ : ℝ} (hg : 0 < γ) (hs : ∀ t ∈ Ioo 0 γ, c + ε₀ * t ∈ Icc a b ∧ 0 < ε₀ * Δ₀ (c + ε₀ * t)) :
    ∃ τ s : ℕ → ℝ, (∀ i, τ i ∈ Icc a b) ∧ Tendsto τ atTop (𝓝 c) ∧
      limsup (fun i ↦ |τ i - c|) atTop = 0 ∧
      (∀ i, s i ∈ Ioo 0 D.radius) ∧
      (∀ i, D.C.energy (τ i) = D.F (D.C.Q (τ i), s i)) ∧
      ∀ i, D.C.energy (τ i) ∈ Ioo (D.E 0 (D.C.Q (τ i))) (D.E D.radius (D.C.Q (τ i))) := by
  obtain ⟨τ,hτ,ht⟩ := mem_closure_iff_seq_limit.mp (inside D hr hi hc he hg hs)
  have hm (i) : ∃ v ∈ Ioo 0 D.radius, D.C.energy (τ i) = D.F (D.C.Q (τ i),v) := by
    have ho := (location D (hi (hτ i).1)).1.2
    obtain ⟨v,hv,h⟩ := (D.labels _ ho).2.2.1.surjOn (hτ i).2
    exact ⟨v,hv,h.symm⟩
  choose s h₁ h₂ using hm
  have h₀ : Tendsto (fun i ↦ |τ i - c|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (ht.sub_const c).abs
  exact ⟨τ,s,fun i ↦ (hτ i).1,ht,h₀.limsup_eq,h₁,h₂,fun i ↦ (hτ i).2⟩

/-- Lemma 5.15 (nri:cap:end, it:cap-label-limit). Apply 5.6(i)
to the moving bases and use minimality at every selected label. -/
theorem labels (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hi : Icc a b ⊆ D.J) (hc : c ∈ Icc a b) (he : Δ₀ c = 0)
    (τ s : ℕ → ℝ) (hτ : ∀ i, τ i ∈ Icc a b)
    (ht : Tendsto τ atTop (𝓝 c)) (hs : ∀ i, s i ∈ Ioo 0 D.radius)
    (hf : ∀ i, D.C.energy (τ i) = D.F (D.C.Q (τ i), s i)) :
    limsup (fun i ↦ |s i - r|) atTop = 0 ∧
    Tendsto (fun i ↦ (D.C.Q (τ i),s i)) atTop
      (𝓝[D.O ×ˢ Ioo 0 D.radius] (D.C.Q c,r)) ∧
    ∀ i, D.M (D.C.Q (τ i),s i) ≤ D.mass (D.C.Q (τ i)) (D.C.ω (τ i)) := by
  let u := fun i ↦ (D.C.Q (τ i),s i)
  have hloc (i) := location D (hi (hτ i))
  have hc' := (location D (hi hc)).1
  have hu (i) : u i ∈ D.O ×ˢ Ioo 0 D.radius := ⟨(hloc i).1.2,hs i⟩
  obtain ⟨hp,_,hpath⟩ := Comparison.path_smooth D.C
  have hQ : Tendsto (D.C.Q ∘ τ) atTop (𝓝 (D.C.Q c)) :=
    (hpath.fst.continuousOn.continuousAt (hp.mem_nhds hc'.1)).tendsto.comp ht
  have hE : ContDiffOn ℝ 1 D.C.energy D.C.J :=
    D.C.flow.regular.comp D.C.flow.path D.C.flow.range
  have hF : Tendsto (D.F ∘ u) atTop (𝓝 (D.E r (D.C.Q c))) := by
    rw [← (show D.C.energy c = D.E r (D.C.Q c) from sub_eq_zero.mp he)]
    exact (((hE.mono (show D.C.positiveTimes ⊆ D.C.J from
      fun _ h ↦ D.C.time.domain D.C.visits.1 h.1)).continuousOn.continuousAt
      (hp.mem_nhds hc'.1)).tendsto.comp ht).congr (fun i ↦ hf i)
  have hlim : Tendsto s atTop (𝓝 r) :=
    (recover_band_original D.toBand _ hc'.2 r hr).1 u hu hQ hF
  have h₀ : Tendsto (fun i ↦ |s i - r|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hlim.sub_const r).abs
  exact ⟨h₀.limsup_eq,tendsto_nhdsWithin_iff.mpr
    ⟨hQ.prodMk_nhds hlim,Eventually.of_forall hu⟩,fun i ↦
    (D.limit_data _ (hu i)).2 _ (hloc i).2.1 ((hloc i).2.2.symm.trans (hf i))⟩

#print axioms sequences
#print axioms labels

end DefinableGradient.Bands.Passage
