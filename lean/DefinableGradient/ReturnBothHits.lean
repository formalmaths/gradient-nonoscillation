module

public import DefinableGradient.ReturnLegs

/-! # One component index for both legs on every filter member -/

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

/-- Lemma 6.2 (nri:legs). The times Tⱼ on the selected energy component. -/
def component (J : Set ℝ) (I : Point (C.m + 1) → Set ℝ) :=
  {t ∈ J | C.energy t ∈ I (C.Q t)}

/-- Lemma 6.2 (nri:legs, eq:return-side-hit). A single arc in the time
filter member G, with its side inequality on the closed height range. -/
def arc (G T L : Set ℝ) (c : ℝ → Point C.m) (R : ℝ → ℝ) (ε : ℝ) (E : Point C.m → ℝ) : Prop :=
  ∃ s ∈ L, ∃ t ∈ L, s < t ∧ Icc s t ⊆ G ∩ T ∩ L ∧
    min (R s) (R t) < 1 / 2 ∧ max (R s) (R t) = 1 ∧
    ∀ θ ∈ Icc s t ∩ R ⁻¹' H₀, ε * (C.energy θ - E (c θ)) < 0

/-- Lemma 6.2 (nri:legs, eq:return-two-arcs, eq:return-side-hit). If no
component works on every filter member, intersect their finitely many
counterexamples. Apply the interval assumption to the whole time hull
before restricting to each of its legs. -/
theorem common_index {l : ℕ} (F : Fin l → Point (C.m + 1) → Set ℝ)
    (hcomp : ∀ B ⊆ J, Convex ℝ B → B.Nonempty → ∃ i, ∀ t ∈ B, C.energy t ∈ F i (C.Q t))
    (harcs : ∀ G ∈ C.𝓓, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ t₃ ∈ L, ∃ t₄ ∈ L,
      t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ Icc t₁ t₄ ⊆ G ∩ J ∧
      max (R t₁) (R t₄) < 1 / 2 ∧ R t₂ = 1 ∧ R t₃ = 1 ∧
      Icc t₁ t₂ ⊆ L ∧ Icc t₃ t₄ ⊆ L ∧
      (∀ s ∈ Icc t₁ t₂ ∩ R ⁻¹' H₀, C.energy s < E₁ (c s)) ∧
      (∀ s ∈ Icc t₃ t₄ ∩ R ⁻¹' H₀, E₂ (c s) < C.energy s)) :
    ∃ i, ∀ G ∈ C.𝓓, arc C G (component C J (F i)) L c R 1 E₁ ∧
      arc C G (component C J (F i)) L c R (-1) E₂ := by
  by_contra hn
  have hf (i : Fin l) : ∃ G ∈ C.𝓓, ¬ (arc C G (component C J (F i)) L c R 1 E₁ ∧
      arc C G (component C J (F i)) L c R (-1) E₂) := by
    by_contra! h
    exact hn ⟨i,h⟩
  choose G hG hbad using hf
  obtain ⟨D,hD,_,hsub⟩ := C.time.restrictFinite C.time.self_mem G hG Finset.univ
  obtain ⟨t₁,h₁,t₂,h₂,t₃,h₃,t₄,h₄,h₁₂,h₂₃,h₃₄,ht,hr,r₂,r₃,hl,hu,hL,hU⟩ := harcs D hD
  have h₁₄ := (h₁₂.trans_le h₂₃).trans h₃₄
  obtain ⟨i,hI⟩ := hcomp _ (ht.trans inter_subset_right) (convex_Icc _ _)
    (nonempty_Icc.mpr h₁₄.le)
  have hc : Icc t₁ t₄ ⊆ G i ∩ component C J (F i) :=
    fun t h ↦ ⟨hsub i (Finset.mem_univ _) (ht h).1,(ht h).2,hI t h⟩
  obtain ⟨r₁,r₄⟩ := max_lt_iff.mp hr
  apply hbad i
  constructor
  · have hi := (Icc_subset_Icc (le_refl t₁) (h₂₃.trans h₃₄.le)).trans hc
    refine ⟨t₁,h₁,t₂,h₂,h₁₂,subset_inter hi hl,(min_le_left _ _).trans_lt r₁,?_,?_⟩
    · rw [r₂,max_eq_right (r₁.le.trans (by norm_num))]
    · exact fun s hs ↦ by rw [one_mul]; exact sub_neg.mpr (hL s hs)
  · have hi := (Icc_subset_Icc (h₁₂.le.trans h₂₃) (le_refl t₄)).trans hc
    refine ⟨t₃,h₃,t₄,h₄,h₃₄,subset_inter hi hu,(min_le_right _ _).trans_lt r₄,?_,?_⟩
    · rw [r₃,max_eq_left (r₄.le.trans (by norm_num))]
    · exact fun s hs ↦ by rw [neg_one_mul,neg_lt_zero]; exact sub_pos.mpr (hU s hs)

#print axioms component
#print axioms arc
#print axioms common_index

end DefinableGradient.Return.Both
