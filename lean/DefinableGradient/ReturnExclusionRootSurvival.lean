module

public import DefinableGradient.ReturnExclusionRootTime
public import DefinableGradient.ReturnFirstOriginal
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), qualified times and the work gap -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Return

/-- Proposition 6.8 (prop:return), eq:return-qualified. Write the four
times as an ordered tuple. The common conditions are exactly those of
eq:legs-times, with both energy conditions imposed on the indicated
intersections with the upper radial subinterval. -/
def qualified (G : Set ℝ) (u : ℝ → ℝ) (c : ℝ → Point C.m) (φ₁ φ₂ : Point C.m → ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  let L := G ∩ u ⁻¹' Icc 0 1
  let J := L ∩ u ⁻¹' Icc (3 / 8) 1
  {t | First.times G u t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
    (∀ s ∈ Icc t.1 t.2.1 ∩ J, C.energy s < φ₁ (c s)) ∧
    (∀ s ∈ Icc t.2.2.1 t.2.2.2 ∩ J, φ₂ (c s) < C.energy s)}

#print axioms qualified

/-- Proposition 6.8 (prop:return), eq:return-gap and eq:return-survival.
Restrict the disk work inequality to the time set just selected.
Apply Lemma 6.1 with the work grid of Lemma 6.5 and convert the work
difference at the two cuts back to the integral of the density. -/
theorem survival {a : Point C.m → ℝ} {U W : Set (Point C.m)}
    (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (hW : W ∈ C.baseFamily)
    (ho : IsOpen U) (hw : IsOpen W) (hc : ContDiffOn ℝ 3 a U)
    (hr : Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)))
    {G U₂ X L : Set ℝ} (hG : G ∈ C.𝓓) (hs : G ⊆ (C.𝓙 ∩ C.B ⁻¹' U) ∩ U₂)
    {u : ℝ → ℝ} (hu : ∀ t ∈ G, 0 ≤ u t ∧ u t = (a (C.B t))⁻¹ * C.ρ t)
    {c : ℝ → Point C.m} (hcx : ContinuousOn c X) (hL : L ⊆ X)
    (hg : G ∩ u ⁻¹' Icc 0 1 ⊆ L ∩ c ⁻¹' W)
    {w k : Point C.m × ℝ → ℝ}
    (hcont : ContinuousOn w (W ×ˢ univ)) (hb : Bornology.IsBounded (w '' (W ×ˢ univ)))
    (hn : ∀ y ∈ W, ∀ r, 0 ≤ k (y, r))
    (hint : ∀ y ∈ W, ∀ s t : ℝ, s < t → w (y,t) - w (y,s) = ∫ E in s..t, k (y,E))
    (htoll : ∀ s ∈ U₂ ∩ L, ∀ t ∈ U₂ ∩ L, s ≤ t → Icc s t ⊆ U₂ ∩ L →
      w (c t,C.energy t) - w (c s,C.energy s) ≤ 1 / 512 -
        (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t))
    {l : ℕ+} {α : Point l} {h : Point C.m → Point l} (hgrid : WorkGrid C.S W w l α h) :
    ∃ E₁ E₂ : Point C.m → ℝ, ContinuousOn E₁ W ∧ ContinuousOn E₂ W ∧
      C.S.DefScalar W E₁ ∧ C.S.DefScalar W E₂ ∧
      (∀ y ∈ W, E₁ y < E₂ y ∧ 1 / 256 ≤ ∫ r in E₁ y..E₂ y, k (y, r)) ∧
      ∀ D ∈ C.𝓓, ∃ t ∈ qualified C G u c E₁ E₂, Icc t.1 t.2.2.2 ⊆ D := by
  have hm (y) (hy : y ∈ W) : Monotone (fun E ↦ w (y,E)) := by
    intro s t hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    · exact sub_nonneg.mp ((hint y hy s t hst).symm ▸
        (intervalIntegral.integral_nonneg (μ := volume) hst.le (f := fun r ↦ k (y, r))
          (fun v _ ↦ hn y hy v)))
  have hs' : G ∩ u ⁻¹' Icc 0 1 ⊆ U₂ ∩ L := fun _ ht ↦ ⟨(hs ht.1).2,(hg ht).1⟩
  obtain ⟨E₁,E₂,h₁,h₂,d₁,d₂,hgap,hret⟩ := return_legs_original C a ha U hU W hW ho hw hc hr
    G hG (hs.trans inter_subset_left) u hu c
    (hcx.mono (hs'.trans (inter_subset_right.trans hL))) (fun _ ht ↦ (hg ht).2)
    w hcont hb hm (fun s h₁ t h₂ hst hi ↦ htoll s (hs' h₁) t (hs' h₂) hst (hi.trans hs'))
    l α h hgrid
  refine ⟨E₁,E₂,h₁,h₂,d₁,d₂,?_,?_⟩
  · intro y hy
    obtain ⟨hlt,hq⟩ := hgap y hy
    exact ⟨hlt,hq.trans_eq (hint y hy _ _ hlt)⟩
  · intro D hD
    obtain ⟨t₁,h₁,t₂,h₂,t₃,h₃,t₄,h₄,h₁₂,h₂₃,h₃₄,hI,hv₁,hv₄,hv₂,hv₃,hi,hsub,hl,hr'⟩ :=
      hret D hD
    exact ⟨(t₁,t₂,t₃,t₄),⟨⟨h₁,h₂,h₃,h₄,h₁₂,h₂₃,h₃₄,hI,hv₁,hv₄,hv₂,hv₃,hi⟩,
      fun s h ↦ hl s ⟨h.1,h.2.1.1,h.2.2⟩,
      fun s h ↦ hr' s ⟨h.1,h.2.1.1,h.2.2⟩⟩,hsub⟩

#print axioms survival

end DefinableGradient.Polar.Exclusion
