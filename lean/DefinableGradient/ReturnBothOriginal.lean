module

public import DefinableGradient.ReturnBothRestriction

/-! # One component of the attained energies on both legs -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return
open Minimum NormalChart Time Excursions

/-- Lemma 6.2 (nri:legs, nri:all). Use one component index for the
two legs. Intersect the two retained open sets and use convexity of
this same component to include the full closed energy interval. -/
theorem both_legs_original : BothLegsStatement := by
  intro D O _ W hw _ _ l I hI hd J hcomp H ζ _ hζ E₁ E₂ _ _ hE₁ hE₂ hlt
    L _ c R hc _ hR _ hQ hfilter harcs
  obtain ⟨i,hi⟩ := Both.common_index D.C I hcomp harcs
  have hJ : J ⊆ D.C.Q ⁻¹' O := fun _ h ↦ h.1.2
  obtain ⟨V₁,hv₁,ho₁,hs₁,h₁⟩ := Both.open_side D.C hw (hd i) hζ hE₁ hJ hc hR hQ hfilter
    (fun G hG ↦ (hi G hG).1)
  obtain ⟨V₂,hv₂,ho₂,_,h₂⟩ := Both.open_side D.C hw (hd i) hζ hE₂ hJ hc hR hQ hfilter
    (fun G hG ↦ (hi G hG).2)
  have hv : V₁ ∩ V₂ ∈ D.C.baseFamily := by
    refine ⟨inter_subset_left.trans hv₁.1,
      Test.conj (P := fun x ↦ x ∈ V₁) (Q := fun x ↦ x ∈ V₂) hv₁.2.1 hv₂.2.1,
      D.C.time.upward (D.C.time.inter hv₁.2.2 hv₂.2.2) ?_
        (fun _ h ↦ D.C.time.domain D.C.visits.1 h.1)⟩
    exact fun _ h ↦ ⟨h.1.1,h.1.2,h.2.2⟩
  refine ⟨i,V₁ ∩ V₂,hv,ho₁.inter ho₂,inter_subset_left.trans hs₁,?_⟩
  intro y hy v hv'
  obtain ⟨_,ho,a,ha,ha'⟩ := h₁ (show (y,v) ∈ V₁ ×ˢ H from ⟨hy.1,hv'⟩)
  obtain ⟨_,_,b,hb,hb'⟩ := h₂ (show (y,v) ∈ V₂ ×ˢ H from ⟨hy.2,hv'⟩)
  have hlow : a < E₁ y := sub_neg.mp (by rwa [one_mul] at ha')
  have hhigh : E₂ y < b := sub_pos.mp (by rwa [neg_one_mul,neg_lt_zero] at hb')
  obtain ⟨hconv,hsub⟩ := hI i _ ho
  have ht := hlt y (hs₁ hy.1)
  have he₁ := hconv.ordConnected.out ha hb
    (show E₁ y ∈ Icc a b from ⟨hlow.le,(ht.trans hhigh).le⟩)
  have he₂ := hconv.ordConnected.out ha hb
    (show E₂ y ∈ Icc a b from ⟨(hlow.trans ht).le,hhigh.le⟩)
  exact ⟨ho,hconv.ordConnected.out he₁ he₂,hsub⟩

#print axioms both_legs_original

end DefinableGradient.Return
