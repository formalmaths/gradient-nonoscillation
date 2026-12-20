module

public import DefinableGradient.ObservationOriginalAC
public import DefinableGradient.ObservationOriginalSplit
import Mathlib.Tactic.Linarith

/-! # The finite ambient partition and signed monotonicity on all its time pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Pieces
open Matrix OMinimal Formula Minimum NormalChart Blocks

variable {n q : ℕ} {S : OMinimal} {D U V : Set (Point n)}
    {k f : Point n → Point q} {Y : Point n → Point n}

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-split and part (i)).
Adjoin the complement of D, remove empty sign cells, and recover the
extension and the signed derivative bounds on any piece meeting D. -/
theorem partition (hn : 0 < n) (hq : 0 < q) (hD : S.DefSet D) (hf : S.DefMap D f)
    (hY : S.DefMap D Y) :
    ∃ 𝓐 ∈ Blocks.Part (univ : Set (Point n)), 𝓐.Finite ∧ (∀ A ∈ 𝓐, S.DefSet A) ∧
      ∀ A ∈ 𝓐, (A ∩ D).Nonempty → ∃ V : Set (Point n), ∃ k : Point n → Point q,
        ∃ σ : Fin q → ℝ, IsOpen V ∧ A ⊆ V ∧ ContDiffOn ℝ 1 k V ∧ EqOn k f A ∧
          (∀ i, σ i = -1 ∨ σ i = 1) ∧ ∀ w ∈ A, ∀ i, 0 ≤ σ i * fderiv ℝ k w (Y w) i := by
  classical
  obtain ⟨F, hp, hfin, hh⟩ := charts hn hq hD hf
  choose V k ho _hv hu hk hc he using fun u : F ↦ (hh _ u.property).2
  have : Finite F := hfin.to_subtype
  let Δ := fun a : F × (Fin q → Bool) ↦ split a.1.val (k a.1) Y a.2
  let 𝓐 := {A ∈ insert Dᶜ (Set.range Δ) | A.Nonempty}
  have hs (a : F × (Fin q → Bool)) : Δ a ⊆ a.1.val := fun _ h ↦ h.1
  have hd (a : F × (Fin q → Bool)) : Δ a ⊆ D := (hs a).trans (hp.1 _ a.1.property).1
  refine ⟨𝓐, ⟨fun A ha ↦ ⟨subset_univ A, ha.2⟩, ?_⟩,
    ((finite_range Δ).insert _).subset (fun _ h ↦ h.1), ?_, ?_⟩
  · intro x _
    by_cases hx : x ∈ D
    · obtain ⟨U, ⟨hU, hxu⟩, huq⟩ := hp.2 x hx
      let u : F := ⟨U, hU⟩
      obtain ⟨η, hη, hηu⟩ := split_unique hxu (k u) Y
      refine ⟨Δ (u, η), ⟨⟨Or.inr ⟨_, rfl⟩, x, hη⟩, hη⟩, ?_⟩
      rintro _ ⟨⟨(rfl | ⟨⟨w, σ⟩, rfl⟩), _⟩, hw⟩
      · exact (hw hx).elim
      have hw' : w = u := Subtype.ext (huq _ ⟨w.property, hw.1⟩)
      subst w
      rw [hηu σ hw]
    · refine ⟨Dᶜ, ⟨⟨Or.inl rfl, x, hx⟩, hx⟩, ?_⟩
      rintro _ ⟨⟨(rfl | ⟨a, rfl⟩), _⟩, hw⟩
      · rfl
      · exact (hx (hd a hw)).elim
  · rintro _ ⟨(rfl | ⟨a, rfl⟩), _⟩
    · exact S.complement hD
    have hu' := (hh _ a.1.property).1
    exact split_def hn hq hu' (S.defMap_subset hn hn hY hu' (hp.1 _ a.1.property).1)
      (ho _) (hu _) (hk _) (hc _) _
  · rintro _ ⟨(rfl | ⟨a, rfl⟩), _⟩ ⟨x, hx, hxD⟩
    · exact (hx hxD).elim
    obtain ⟨σ, hσ, hm⟩ := split_sign a.1.val (k a.1) Y a.2
    exact ⟨_, _, σ, ho a.1, (hs a).trans (hu _), hc _, (he _).mono (hs a), hσ, hm⟩

/-- Lemma 8.4 (lem:obs-pieces, part (ii)).
On a nonempty K the occupied piece meets D, so one choice of signs
works for the entire convex time piece. The empty case is vacuous. -/
theorem signed {I K : Set ℝ} {x : ℝ → Point n} {α : ℝ → ℝ}
    (hx : LocAC x I) (ha : ∀ t ∈ I, 0 ≤ α t)
    (hder : ∀ᵐ t : ℝ, t ∈ interior I → t ∈ I ∩ x ⁻¹' D →
      HasDerivAt x (α t • Y (x t)) t)
    (hA : (U ∩ D).Nonempty → ∃ V : Set (Point n), ∃ k : Point n → Point q,
      ∃ σ : Fin q → ℝ, IsOpen V ∧ U ⊆ V ∧ ContDiffOn ℝ 1 k V ∧ EqOn k f U ∧
        (∀ i, σ i = -1 ∨ σ i = 1) ∧ ∀ w ∈ U, ∀ i, 0 ≤ σ i * fderiv ℝ k w (Y w) i)
    (hs : K ⊆ I ∩ x ⁻¹' D) (hK : Convex ℝ K) (hm : x '' K ⊆ U) :
    SignedMonotone (f ∘ x) K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun _ _ hu ↦ False.elim hu⟩
  have hu : MapsTo x K U := fun _ ht ↦ hm (mem_image_of_mem _ ht)
  obtain ⟨V, k, σ, ho, hv, hc, he, hσ, hd⟩ := hA ⟨x t, hu ht, (hs ht).2⟩
  have hi : K ⊆ I := hs.trans inter_subset_left
  have hv' := hu.mono_right hv
  have he' : EqOn (f ∘ x) (k ∘ x) K := fun _ ht ↦ (he (hu ht)).symm
  have hac := locAC hx hi hK ho hc hv' he'
  have hd' : ∀ᵐ t : ℝ, t ∈ interior K → HasDerivAt x (α t • Y (x t)) t := by
    filter_upwards [hder] with t ht
    exact fun h ↦ ht (interior_mono hi h) (hs (interior_subset h))
  have hsg := sign ho hc hv' he' (fun t ht ↦ ha t (hi ht)) hd' (fun _ ht ↦ hd _ (hu ht))
  apply integrate hK hac hσ
  intro i
  filter_upwards [hsg i] with t ht
  exact fun h ↦ (ht h).2

#print axioms partition
#print axioms signed

end DefinableGradient.Observations.Pieces
