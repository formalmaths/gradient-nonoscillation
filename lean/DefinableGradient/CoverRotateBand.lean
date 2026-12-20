module

public import DefinableGradient.CoverDense
public import DefinableGradient.CoverRotateDense
public import DefinableGradient.CoverBand
public import DefinableGradient.CoverVerticalPiece

/-! # Local slope estimates for endpoints of bands after rotation -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

variable {m : ℕ} {S : OMinimal} {U : Set (Point (m + 1))}
  {P : Set (Set (Point (m + 1)))} {D : Set (Point m)}

/-- Lemma 2.37 (pre:cover). A finite endpoint lying on the frontier
inherits a uniform slope bound on each of finitely many open pieces
dense in the base. An absent endpoint requires no subdivision. -/
theorem bound_interiors (hm : 0 < m) (hp : P.Finite) (hsub : frontier U ⊆ ⋃₀ P)
    (h : ∀ A ∈ P, S.DefSet A ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ A, LocalVertical A K z)
    (hd : S.DefSet D) (ho : IsOpen D) {f : Point m → ℝ} (hf : S.DefScalar univ f)
    (hc : ContinuousOn f D) {a : Bool}
    (he : a = true → ∀ x ∈ D, concatenate x (singletonCoord (f x)) ∈ frontier U) :
    DensePieces (fun W ↦ S.DefSet W ∧ IsOpen W ∧
      (a = true → ∃ K, 0 ≤ K ∧ LocalBound W f K)) D := by
  by_cases ha : a = true
  swap
  · refine ⟨{D}, finite_singleton _, ?_, ?_⟩
    · intro W hw
      have heq := mem_singleton_iff.mp hw
      subst W
      exact ⟨Subset.rfl, hd, ho, fun h ↦ (ha h).elim⟩
    · rw [sUnion_singleton]
      exact subset_closure
  let B := fun A : P ↦ {x ∈ D | concatenate x (singletonCoord (f x)) ∈ A.val}
  let _ : Fintype P := hp.fintype
  have hb (A : P) : S.DefSet (B A) := section_base_def hm (h _ A.property).1 hd hf
  have hs (A : P) : B A ⊆ D := fun _ hx ↦ hx.1
  have hu (x) (hx : x ∈ D) : ∃ A, x ∈ B A := by
    obtain ⟨A,hA,hx'⟩ := hsub (he ha x hx)
    exact ⟨⟨A,hA⟩,hx,hx'⟩
  obtain ⟨T,hT,hW,hc'⟩ := interior_cover ho hb hs hu
  refine ⟨T,hT,?_,hc'⟩
  intro W hw
  obtain ⟨hw', A, rfl⟩ := hW W hw
  obtain ⟨_,K,hK,ht⟩ := h _ A.property
  exact ⟨hw',S.interior_def (hb A), isOpen_interior, fun _ ↦ ⟨K,hK,
    vertical_section ht (hc.mono hw') (fun _ hx ↦ (interior_subset (s := B A) hx).2)⟩⟩

/-- Lemma 2.37 (pre:cover). Uniform estimates propagate to bands with
either, both, or neither of their endpoints finite. -/
theorem whitney_bands {a b : Bool} {f g : Point m → ℝ} (hw : Whitney D)
    (hf : a = true → ∃ K, 0 ≤ K ∧ LocalBound D f K)
    (hg : b = true → ∃ K, 0 ≤ K ∧ LocalBound D g K)
    (hfg : a = true → b = true → ∀ x ∈ D, f x < g x) : Whitney (band D a b f g) := by
  cases a <;> cases b
  · simpa [band] using whitney_full hw
  · obtain ⟨K,hk,h⟩ := hg rfl
    simpa [band] using whitney_below hw hk h
  · obtain ⟨K,hk,h⟩ := hf rfl
    simpa [band] using whitney_above hw hk h
  · obtain ⟨K,hk,h₁⟩ := hf rfl
    obtain ⟨L,hl,h₂⟩ := hg rfl
    simpa [band,and_assoc] using whitney_band hw hk hl h₁ h₂ (hfg rfl rfl)

/-- Lemma 2.37 (pre:cover). A local slope estimate restricts to every subset. -/
theorem LocalBound.mono {f : Point m → ℝ} {K : ℝ} (hf : LocalBound D f K)
    {D' : Set (Point m)} (hs : D' ⊆ D) : LocalBound D' f K :=
  fun x hx ↦ (hf x (hs hx)).filter_mono (nhdsWithin_mono x hs)

/-- Lemma 2.37 (pre:cover). Refine successively at the two endpoints
and apply the induction hypothesis in dimension m on the resulting
open base sets. -/
theorem whitney_base (hm : 0 < m) (hp : P.Finite) (hsub : frontier U ⊆ ⋃₀ P)
    (h : ∀ A ∈ P, S.DefSet A ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ A, LocalVertical A K z)
    (hd : S.DefSet D) (ho : IsOpen D) {f g : Point m → ℝ}
    (hf : S.DefScalar univ f) (hg : S.DefScalar univ g)
    (hcf : ContinuousOn f D) (hcg : ContinuousOn g D) {a b : Bool}
    (he : a = true → ∀ x ∈ D, concatenate x (singletonCoord (f x)) ∈ frontier U)
    (he' : b = true → ∀ x ∈ D, concatenate x (singletonCoord (g x)) ∈ frontier U)
    (ih : ∀ X : Set (Point m), S.DefSet X → IsOpen X →
      DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) X) :
    DensePieces (fun W ↦ S.DefSet W ∧ Whitney W ∧
      (a = true → ∃ K, 0 ≤ K ∧ LocalBound W f K) ∧
      (b = true → ∃ K, 0 ≤ K ∧ LocalBound W g K)) D := by
  refine (bound_interiors hm hp hsub h hd ho hf hcf he).bind ?_
  rintro X hx ⟨hdx,hox,hfx⟩
  refine (bound_interiors hm hp hsub h hdx hox hg (hcg.mono hx)
    (a := b) (fun hb y hy ↦ he' hb y (hx hy))).bind ?_
  rintro Y hy ⟨hdy,hoy,hgy⟩
  obtain ⟨T,hT,hsub',hdense⟩ := ih Y hdy hoy
  refine ⟨T,hT,?_,hdense⟩
  intro Z hz
  obtain ⟨hz', hdz, hw⟩ := hsub' Z hz
  refine ⟨hz',hdz,hw,?_,?_⟩
  · intro ha
    obtain ⟨K,hk,hh⟩ := hfx ha
    exact ⟨K,hk,hh.mono (hz'.trans hy)⟩
  · intro hb
    obtain ⟨K,hk,hh⟩ := hgy hb
    exact ⟨K,hk,hh.mono hz'⟩

#print axioms LocalBound.mono
#print axioms whitney_base
#print axioms bound_interiors
#print axioms whitney_bands

end DefinableGradient.Cover
