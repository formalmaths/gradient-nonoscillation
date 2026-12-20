module

public import DefinableGradient.CapPassGradients

/-! # Exclusion of an infinite trace and recovery of the endpoint cost -/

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

/-- Lemma 5.15 (nri:cap:end, eq:cap-metric). Continuity of the
actual mass along an admissible sequence tending to contact. -/
theorem mass_limit (hc : c ∈ D.J) {τ : ℕ → ℝ} (hτ : ∀ i, τ i ∈ D.J)
    (ht : Tendsto τ atTop (𝓝 c)) :
    Tendsto (fun i ↦ D.mass (D.C.Q (τ i)) (D.C.ω (τ i))) atTop
      (𝓝 (D.mass (D.C.Q c) (D.C.ω c))) := by
  have ho := (location D hc).1.2
  obtain ⟨hp,_,hpath⟩ := Comparison.path_smooth D.C
  have h := (hpath.continuousOn.continuousAt (hp.mem_nhds hc.1.1)).tendsto.comp ht
  have hs : Tendsto (fun i ↦ (D.C.Q (τ i),D.C.ω (τ i))) atTop
      (𝓝[sphere D.C] (D.C.Q c,D.C.ω c)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun i ↦ (location D (hτ i)).2.1.2⟩
  obtain ⟨hq,hp'⟩ := gradients D
  have hq' := (hq _ (location D hc).2.1.2).tendsto.comp hs
  have hP := (hp' _ (location D hc).2.1.2).tendsto.comp hs
  obtain ⟨hg,ha,ht'⟩ := band_metric D.toBand
  have hi := Barrier.NoReturn.inv_cont hg fun y hy ↦
    ((Comparison.metric_bounds D.C D.L).1 _ (D.base.2.2 hy).1).2.det_pos.ne'
  have hO := D.base.2.1.mem_nhds ho
  have hgt := (hg.continuousAt hO).tendsto.comp h.fst_nhds
  have hit := (hi.continuousAt hO).tendsto.comp h.fst_nhds
  have hat := (ha.continuousAt hO).tendsto.comp h.fst_nhds
  have hv := matrix_action_continuous.continuousAt.tendsto.comp (hit.prodMk_nhds hq')
  have hv' := matrix_action_continuous.continuousAt.tendsto.comp (hgt.prodMk_nhds hv)
  exact (hv.inner (𝕜 := ℝ) hv').add
    ((hat.zpow₀ (-2) (Or.inl (ht' _ ho).ne')).mul (hP.norm.pow 2))

/-- Lemma 5.15 (nri:cap:end, eq:cap-finite). Divergence would
contradict the limit of the actual costs. Compare the finite limits. -/
theorem finite_cost (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hi : Icc a b ⊆ D.J) (hc : c ∈ Icc a b) (he : Δ₀ c = 0)
    {γ : ℝ} (hg : 0 < γ) (hs : ∀ t ∈ Ioo 0 γ, c + ε₀ * t ∈ Icc a b ∧ 0 < ε₀ * Δ₀ (c + ε₀ * t)) :
    D.C.Q c ∉ D.infEnd r ∧
      D.mEnd r (D.C.Q c) ≤ D.mass (D.C.Q c) (D.C.ω c) := by
  obtain ⟨τ,s,hτ,ht,_,hs',hf,_⟩ := sequences D hr hi hc he hg hs
  obtain ⟨_,hl,hm⟩ := labels D hr hi hc he τ s hτ ht hs' hf
  have ho := (location D (hi hc)).1.2
  have h := recover_band_original D.toBand _ ho r hr
  have ha := mass_limit D (hi hc) (fun i ↦ hi (hτ i)) ht
  have hn : D.C.Q c ∉ D.infEnd r := by
    intro hx
    have hinf := (h.2.2.1 hx.2).comp hl
    let x := D.mass (D.C.Q c) (D.C.ω c)
    have hlt := ha.eventually (gt_mem_nhds (lt_add_one x))
    obtain ⟨i,hu,hv⟩ := (hlt.and (hinf.eventually (eventually_ge_atTop (x+1)))).exists
    exact hu.not_ge (hv.trans (hm i))
  have hh := ((h.2.2.2 (finite_trace D hr ho hn)).1.comp hl).snd_nhds.snd_nhds
  exact ⟨hn,le_of_tendsto_of_tendsto hh ha (Eventually.of_forall hm)⟩

#print axioms mass_limit
#print axioms finite_cost

end DefinableGradient.Bands.Passage
