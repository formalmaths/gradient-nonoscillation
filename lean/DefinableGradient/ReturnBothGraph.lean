module

public import DefinableGradient.ReturnBothHits

/-! # The two legs meet every retained continuous height graph -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Both
open NormalChart Time Excursions

variable (C : Excursions.Data) {J L : Set ℝ} {W V : Set (Point C.m)}
  {O : Set (Point (C.m + 1))} {I : Point (C.m + 1) → Set ℝ}
  {ζ : Point C.m × ℝ → Point (C.m + 1)} {E E₁ E₂ : Point C.m → ℝ}
  {c : ℝ → Point C.m} {R : ℝ → ℝ} {ε : ℝ}

local notation "H₀" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.2 (nri:legs, eq:return-side). The side set Pⱼ,ᵢ for one
component and one sign, on the prescribed base and height domain. -/
def side {m : ℕ} (W : Set (Point m)) (O : Set (Point (m + 1)))
    (ζ : Point m × ℝ → Point (m + 1)) (I : Point (m + 1) → Set ℝ)
    (ε : ℝ) (E : Point m → ℝ) : Set (Point m × ℝ) :=
  {p ∈ W ×ˢ H₀ | ζ p ∈ O ∧ ∃ e ∈ I (ζ p), ε * (e - E p.1) < 0}

/-- Lemma 6.2 (nri:legs, eq:return-side-hit). Restrict the arc to the
filter member for V and apply the intermediate value theorem to R − α ∘ c.
The endpoints can occur in either order. At contact the actual energy
witnesses membership in the side set. -/
theorem graph_hit (hJ : J ⊆ C.Q ⁻¹' O) (hc : ContinuousOn c L) (hR : ContinuousOn R L)
    (hQ : ∀ t ∈ L, R t ∈ H₀ → C.Q t = ζ (c t, R t))
    (hfilter : ∀ V ∈ C.baseFamily, (L ∩ c ⁻¹' V) ∪ (C.J \ L) ∈ C.𝓓)
    (ha : ∀ G ∈ C.𝓓, arc C G (component C J I) L c R ε E)
    (hv : V ∈ C.baseFamily) (hs : V ⊆ W) {α : Point C.m → ℝ}
    (hα : ContinuousOn α V) (hm : MapsTo α V H₀) :
    ∃ θ ∈ component C J I ∩ c ⁻¹' V, R θ = α (c θ) ∧
      (c θ, α (c θ)) ∈ side W O ζ I ε E := by
  obtain ⟨s,_,t,_,hst,hsub,hmin,hmax,hside⟩ := ha _ (hfilter V hv)
  have hl : Icc s t ⊆ L := hsub.trans inter_subset_right
  have hv' : MapsTo c (Icc s t) V := by
    intro u hu
    exact ((hsub hu).1.1.resolve_right fun h ↦ h.2 (hl hu)).2
  have hcont := (hR.mono hl).sub (hα.comp (hc.mono hl) hv')
  have hs' := hm (hv' (left_mem_Icc.mpr hst.le))
  have ht' := hm (hv' (right_mem_Icc.mpr hst.le))
  have hzero : (0 : ℝ) ∈ (fun u ↦ R u - α (c u)) '' Icc s t := by
    rcases le_total (R s) (R t) with h|h
    · rw [min_eq_left h] at hmin
      rw [max_eq_right h] at hmax
      exact intermediate_value_Icc hst.le hcont
        ⟨sub_nonpos.mpr (hmin.le.trans hs'.1),sub_nonneg.mpr (ht'.2.trans_eq hmax.symm)⟩
    · rw [min_eq_right h] at hmin
      rw [max_eq_left h] at hmax
      exact intermediate_value_Icc' hst.le hcont
        ⟨sub_nonpos.mpr (hmin.le.trans ht'.1),sub_nonneg.mpr (hs'.2.trans_eq hmax.symm)⟩
  obtain ⟨θ,hθ,hz⟩ := hzero
  have he : R θ = α (c θ) := sub_eq_zero.mp hz
  have hr : R θ ∈ H₀ := he.symm ▸ hm (hv' hθ)
  have hT := (hsub hθ).1.2
  have hζ : C.Q θ = ζ (c θ, α (c θ)) := (hQ θ (hl hθ) hr).trans (by rw [he])
  refine ⟨θ,⟨hT,hv' hθ⟩,he,⟨hs (hv' hθ),hm (hv' hθ)⟩,?_,C.energy θ,?_,hside θ ⟨hθ,hr⟩⟩
  · rw [← hζ]
    exact hJ hT.1
  · rw [← hζ]
    exact hT.2

#print axioms side
#print axioms graph_hit

end DefinableGradient.Return.Both
