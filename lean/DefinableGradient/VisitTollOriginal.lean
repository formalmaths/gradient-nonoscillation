module

public import DefinableGradient.VisitTollIntegral

/-! # Uniform bound for divided displacement -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits
open Matrix OMinimal Formula Minimum Time NormalChart

open Toll

/-- Proposition 3.40 (nri:glorder:toll). Apply the cost of displacement
on B₃ ∩ ℒ, and intersect the resulting witness with B₃. -/
theorem toll_original : TollStatement := by
  intro C hprev p R hR E hE ho hs l hl hb hd LE F hin
  obtain ⟨hopen,hvis,hj,hz,_,_⟩ := times_data C ho hl
  obtain ⟨f,hf,_,_,hvel,hchain⟩ := native_derivative C hE ho hs hl hd
  obtain ⟨α,hlim⟩ := source_limit C hE hb hd
  obtain ⟨B,hB,hsub,hK,hcost⟩ := source_integral C hlim hchain hin
  let H := B ∩ C.Ldisk
  have hH : H ⊆ times C E := by
    intro t ht
    have hh := hsub ht
    have hm := hh.1
    rw [C.inDisk] at hm
    exact ⟨hm.1,hh.2⟩
  have hw (s) (hs : s ∈ H) (t) (ht : t ∈ H) (hst : s ≤ t) (hi : Icc s t ⊆ H) :
      F t - F s ≤ -(16 : ℝ)⁻¹ * (∫ b in s..t, ‖deriv C.z b‖) +
        R * (∫ b in s..t, ‖deriv (l ∘ C.y) b‖) := by
    rw [neg_mul,add_comm,← sub_eq_add_neg]
    exact hcost s hs t ht hst hi
  have herr (τ : ℝ) (hτ : 0 < τ) : ∃ D ∈ C.𝓓, ∀ s ∈ D ∩ H, ∀ t ∈ D ∩ H,
      ‖(l ∘ C.y) s - α‖ + ‖C.z s - profile C.toWidth s‖ ≤ τ ∧
        (s ≤ t → Icc s t ⊆ D ∩ H → F t - F s ≤ τ) := by
    have ht : min τ (1/2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min hτ (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
    obtain ⟨V,hV,_,h⟩ := hlim _ ht
    obtain ⟨U,hU,hup⟩ := hin τ hτ
    refine ⟨_,C.time.inter hV hU,?_⟩
    intro s h₁ t h₂
    refine ⟨(h _ ⟨h₁.1.1,h₁.2.2⟩).2.trans (min_le_left _ _),?_⟩
    intro hst hi
    exact (hup s (hsub h₁.2) t (hsub h₂.2) hst
      (fun _ h ↦ ⟨hsub (hi h).2,(hi h).1.2⟩)).trans (min_le_left _ _)
  intro ε hε
  obtain ⟨D,hD,h⟩ := cost_original C.toWidth hprev p (C.K + 1) (16 : ℝ)⁻¹ R
    (by linarith [C.hK]) (by norm_num) hR (times C E) hvis hopen H hH hK
    C.z hz (l ∘ C.y) hj α F f hf hvel hw herr ε hε
  refine ⟨_,C.time.inter hD hB,fun _ ht ↦ hsub ⟨ht.1.2,ht.2⟩,?_⟩
  intro s _ t _ hst hi
  have hI : Icc s t ⊆ D ∩ H := fun _ hx ↦ ⟨(hi hx).2.1,(hi hx).2.2,(hi hx).1.1⟩
  exact h _ (hI (left_mem_Icc.mpr hst)).2 _ (hI (right_mem_Icc.mpr hst)).2 hst hI

#check @toll_original
#print axioms toll_original

end DefinableGradient.Visits
