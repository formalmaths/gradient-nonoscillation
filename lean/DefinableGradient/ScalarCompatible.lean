module

public import DefinableGradient.ScalarCompatibleBands

/-! # Cylindrical decomposition for scalar alternation -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula OMinimal Minimum

variable {S : OMinimal} {m p : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b : ℝ → Point m} {U : Set (Point m)} {h : Fin p → Point m → ℝ}
    {A : Set (Point (m + 1))}

/-- Lemma 2.39 (lem:scalar-crossing), compatibility in the cylindrical
decomposition used for eq:scalar-signs. Restrict to a common open base
on which each section and each open band has fixed incidence with A.
The argument works also for the point base. -/
theorem compatible_stack (ht : Time.IsTimeFilter J 𝓓) (hb : CompleteOpenType S J 𝓓 J b)
    (hd : S.DefSet A) (hu : S.DefSet U) (hl : J ∩ b ⁻¹' U ∈ 𝓓)
    (hh : ∀ i, S.DefScalar U (h i)) (hm : ∀ x ∈ U, StrictMono (fun i ↦ h i x))
    (hf : ∀ x ∈ U, ∀ v ∈ frontier {t : ℝ | concatenate x (singletonCoord t) ∈ A},
      ∃ i, h i x = v) :
    ∃ V ⊆ U, IsOpen V ∧ S.DefSet V ∧ J ∩ b ⁻¹' V ∈ 𝓓 ∧ StackCompatible V h A := by
  let sections (i : Fin p) := {x ∈ U | concatenate x (singletonCoord (h i x)) ∈ A}
  let bands (k : Fin (p + 1)) :=
    {x ∈ U | ∃ v, InBand h k x v ∧ concatenate x (singletonCoord v) ∈ A}
  let test := Sum.elim sections bands
  have htest (a) : S.DefSet (test a) := by
    cases a with
    | inl i => exact section_incidence_def hd hh i
    | inr k => exact band_incidence_def hd hu hh k
  obtain ⟨V,hV,ho,hdef,hlate,hc⟩ := stack_fixed_tests ht hb hu hl test htest
  refine ⟨V,hV,ho,hdef,hlate,?_,?_⟩
  · intro i
    rcases hc (.inl i) with hi | hi
    · left
      rintro _ ⟨u,hU,rfl⟩
      exact (hi hU).2
    · right
      apply Set.disjoint_left.mpr
      rintro _ ⟨u,hU,rfl⟩ hz
      exact hi.le_bot ⟨hU,hV hU,hz⟩
  · intro k
    rcases hc (.inr k) with hk | hk
    · left
      rintro _ ⟨u,hU,v,hv,rfl⟩
      obtain ⟨w,hw,hwA⟩ := (hk hU).2
      exact (band_constancy (hm _ (hV hU)) (hf _ (hV hU)) hw hv).mp hwA
    · right
      apply Set.disjoint_left.mpr
      rintro _ ⟨u,hU,v,hv,rfl⟩ hz
      exact hk.le_bot ⟨hU,hV hU,v,hv,hz⟩

#print axioms compatible_stack

end DefinableGradient.ScalarCounts
