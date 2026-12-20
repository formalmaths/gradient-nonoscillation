module

public import DefinableGradient.VariationLocal
public import DefinableGradient.ClockOriginal

/-! # One-sided incidence near interior times -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

variable (C : Clock) {A : Set (Point C.n)} {l η : ℝ}

/-- Corollary 8.5 (nri:variation).
Use the actual restriction to O with its original nonnegative clock and
a single translation chart. Apply 8.2(ii) at the interior time. -/
theorem interior_decision (ha : A ⊆ C.U) (hA : C.S.DefSet A) (hm : C.S.DefMatrix C.U C.M)
    (hlip : LocallyLipschitzOn C.U C.M) (hl : l ∈ interior C.I) (hη : IsSign η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
      ∀ t ∈ interior C.I, 0 < η * (l - t) → η * (l - t) < γ →
        (t ∈ C.I ∩ C.θ ⁻¹' A ↔ e = 1) := by
  let O := interior C.I ∩ (fun t ↦ η * t) ⁻¹' Iio (η * l)
  obtain ⟨hn, ho, hcv, he, _, hlow⟩ := at_interior C hl hη
  obtain ⟨δ, hδ, L, hL, _, hc, hd, hmet, hann⟩ := at_metric C hl hm hlip
  obtain ⟨ω, hω, _⟩ := approach_tail hl hη (V := univ) univ_mem
  have hsub : O ⊆ C.I := inter_subset_left.trans interior_subset
  have hi : interior O ⊆ interior C.I := interior_mono hsub
  let D : Clock := {
    C with
    I := O
    hI := ⟨hcv, ho.interior_eq.symm ▸ hn⟩
    hrate := ⟨fun t h ↦ C.hrate.1 _ (hi h),
      C.hrate.2.mono_measure (Measure.restrict_mono hi le_rfl)⟩
    hθ := ⟨C.hθ.1.mono_left hsub, fun s hs t ht ↦ C.hθ.2 s (hsub hs) t (hsub ht)⟩
    flow := C.flow.mono fun _ h hr ↦ h (hi hr)
    Z := {η}
    hZ := ⟨singleton_nonempty _, fun _ h ↦ (mem_singleton_iff.mp h).symm ▸ hη⟩
    p := fun _ ↦ C.θ l
    v := fun _ ↦ 1
    T := fun _ ↦ ω
    L := fun _ ↦ L
    ε := fun _ ↦ δ
    β := fun _ ↦ 1
    N := fun _ y ↦ C.M (C.θ l + y)
    parameters := by
      rintro _ (rfl : _ = η)
      exact ⟨Or.inr rfl, he.symm ▸ hω, hL, hδ, one_pos, le_rfl⟩
    charts := fun _ _ ↦ ⟨hc, hd, hmet, hann⟩
    normalize := by
      intro _ _ y _
      simp [chartQ, phi]
    admissible := fun _ _ _ _ ↦ Or.inl rfl
    lower := by
      rintro _ (rfl : _ = η)
      exact hlow }
  obtain ⟨κ, hκ, e, he', h⟩ := (clocks_original D η rfl).2.1 A ha hA
  have hk : κ ∈ approach C.I l η := he ▸ (show κ ∈ oriented O η from hκ)
  refine ⟨η*l-κ, sub_pos.mpr hk.2, e, he', ?_⟩
  intro t ht ht₀ htγ
  rw [mul_sub] at ht₀ htγ
  have hκt : κ < η*t := (sub_lt_sub_iff_left _).mp htγ
  have ht' : η*t ∈ oriented O η := by
    rw [he]
    exact ⟨show η * (η*t) ∈ interior C.I from (sign_twice hη t).symm ▸ ht, sub_pos.mp ht₀⟩
  have hhit : hit (turn C.θ η) A (η*t) = e := h _ ⟨ht', hκt⟩
  have heq : hit C.θ A t = e := by
    simpa only [hit, turn, sign_twice hη] using hhit
  exact (mem_target (interior_subset ht)).trans (by rw [heq])

#print axioms interior_decision

end Observations

end DefinableGradient
