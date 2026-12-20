module

public import DefinableGradient.DecayAtEndpoint
import Mathlib.Topology.Separation.Hausdorff

/-! # Agreement with a single sheet on an open subset -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.KP

/-- Lemma 2.37 (pre:cover), external KP input. If a continuous section
takes its values in a finite family of continuous sheets, then on some
nonempty open subset one sheet represents the section. A sheet that fails
at a point can be discarded on an open neighborhood of that point. -/
theorem coincide {m n : ℕ} {T : Set (Fin n → Point m → ℝ)} {U : Set (Point m)}
    {g : Point m → Point n} (ht : T.Finite) (ho : IsOpen U) (hne : U.Nonempty)
    (hg : ContinuousOn g U) (hf : ∀ f ∈ T, ∀ a, ContinuousOn (f a) U)
    (he : ∀ x ∈ U, ∃ f ∈ T, ∀ a, f a x = g x a) :
    ∃ (f : Fin n → Point m → ℝ) (W : Set (Point m)),
      f ∈ T ∧ W ⊆ U ∧ IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, ∀ a, f a x = g x a := by
  induction T,ht using Set.Finite.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := hne
    obtain ⟨f,hf,_⟩ := he x hx
    exact (notMem_empty f hf).elim
  | @insert f T _ _ ih =>
    by_cases h : ∀ x ∈ U, ∀ a, f a x = g x a
    · exact ⟨f,U,mem_insert _ _,Subset.rfl,ho,hne,h⟩
    push Not at h
    obtain ⟨x,hx,a,ha⟩ := h
    have hc := (hf f (mem_insert _ _) a).continuousAt (ho.mem_nhds hx)
    have hd : ContinuousAt (fun y ↦ g y a) x :=
      (EuclideanSpace.proj a : Point n →L[ℝ] ℝ).continuous.continuousAt.comp
        (hg.continuousAt (ho.mem_nhds hx))
    have hv := (hc.ne_iff_eventually_ne hd).mp ha
    obtain ⟨V,hs,hv',hxv⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hv)
    have hsub : V ⊆ U := hs.trans inter_subset_left
    have hcov (z) (hz : z ∈ V) : ∃ p ∈ T, ∀ b, p b z = g z b := by
      obtain ⟨p,hp,hp'⟩ := he z (hsub hz)
      rcases mem_insert_iff.mp hp with rfl | hp
      · exact ((hs hz).2 (hp' a)).elim
      · exact ⟨p,hp,hp'⟩
    obtain ⟨p,W,hp,hw,ho',hne',he'⟩ := ih hv' ⟨x,hxv⟩ (hg.mono hsub)
      (fun p hp b ↦ (hf p (mem_insert_of_mem _ hp) b).mono hsub) hcov
    exact ⟨p,W,mem_insert_of_mem _ hp,hw.trans hsub,ho',hne',he'⟩

#check @coincide
#print axioms coincide
end DefinableGradient.KP
