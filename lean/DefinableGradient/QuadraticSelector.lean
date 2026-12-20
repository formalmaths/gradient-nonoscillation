module

public import DefinableGradient.QuadraticSelectGerm

/-! # The selector over the interior of the bad set in Lemma 2.55 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula

/-- Lemma 2.55 (nri:s2:quadratic), equations nri:s2:bad through
nri:s2:selector-limit. This construction uses the actual domain of the
minimum-norm selector and yields the full right-hand limit at each base. -/
theorem quadratic_selector {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)}
    {D : Set (Point (m + k.val))} {width ε : Point m → ℝ} {H : Point (m + k.val) → ℝ}
    {p : Point (m + k.val) → Point k} (hU : S.DefSet U) (hw : S.DefScalar U width)
    (he : S.DefScalar U ε) (hepos : ∀ b ∈ U, 0 < ε b) (hwpos : ∀ b ∈ U, 0 < width b)
    (hball : ∀ b ∈ U, ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D)
    (hH : S.DefScalar D H) (hp : S.DefMap D p) (hHC : ContinuousOn H D) (hpC : ContinuousOn p D)
    (h0 : ∀ b ∈ U, H (concatenate b 0) = 0) :
    let E := bad U width ε H p
    let W := interior E
    let F := selectorDomain W width ε H p
    let Y := fun z : Point (m + 1) ↦ selectorFiber width ε H p (fstCoord m 1 z) (last m 1 z 0)
    S.DefSet E ∧ S.DefSet W ∧ S.DefSet F ∧ ∃ u : Point (m + 1) → Point k,
      S.DefMap F u ∧ (∀ z ∈ F, u z ∈ Y z ∧ ∀ y ∈ Y z, ‖u z‖ ≤ ‖y‖) ∧
      ∀ b ∈ W, (∃ α > (0 : ℝ), ∀ s ∈ Ioo 0 α, concatenate b (singletonCoord s) ∈ F) ∧
        Tendsto (fun s : ℝ ↦ s⁻¹ * ‖u (concatenate b (singletonCoord s))‖) (𝓝[>] 0) (𝓝 0) := by
  intro E W F Y
  obtain ⟨hdE,hdW⟩ := bad_def k.pos hU hw he hH hp hwpos hball
  have hWU : W ⊆ U := fun _ hx ↦ (interior_subset hx : _ ∈ E).1
  obtain ⟨hdF,u,hu,hmin⟩ := select_min_norm k.pos hw he hH hp hwpos hball hHC hpC hdW hWU
  refine ⟨hdE,hdW,hdF,u,hu,hmin,?_⟩
  intro b hb
  have hbU := hWU hb
  apply selector_germ k.pos hdF hu (fun z hz ↦ hz.2.1) b
  intro γ hγ
  have wit := small_witness k.pos (interior_subset hb) (hwpos _ hbU) (hball _ hbU) hHC hpC
    (h0 _ hbU) hγ
  obtain ⟨_,s,hs,_,_,hF,hle,hlt⟩ := small_scale hb (hepos _ hbU) (fun z hz ↦ (hmin z hz).2) hγ wit
  exact ⟨s,hs,hF,hle.trans_lt hlt⟩

#print axioms quadratic_selector

end DefinableGradient.Barrier
