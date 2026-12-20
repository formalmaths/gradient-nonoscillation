module

public import DefinableGradient.ReturnCentralChoiceClear
import Mathlib.Tactic.Linarith

/-! # Lemma 6.4 (nri:central), exclusion of the exceptional parameter set -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum WithLp NormalChart Cover NormalChart.Rows

variable (C : Anchored) {E : Set (Point C.m)}
  {A G : Set (Point C.m × Point 2)}
  {F : Point C.m × Point 2 → Point (C.k.val + 1)} {ν τ : ℝ}

open Filter Topology

/-- Lemma 6.4 (nri:central), eq:central-exception through eq:central-clear.
With F = Υ, A the implicit domain and G the derivative tests, exclude
the exceptional set by the chain rule on an open family member. -/
theorem choice_clear (he : E ∈ C.family) (_ho : IsOpen E) (_hs : E ⊆ C.W)
    {p : ℕ+} {ψ : Point C.m → Point p} (hψ : ContDiffOn ℝ 1 ψ E)
    (hbψ : Bornology.IsBounded (ψ '' E)) (hdψ : C.S.DefMap E ψ)
    (hν : 0 < ν) (hτ : 0 < τ) (ha : IsOpen A) (hb : Bornology.IsBounded (F '' A))
    (hc : ContDiffOn ℝ 1 F A) (hf : DefPairMap C.S A F) (hsub : G ⊆ A)
    (hg : C.S.DefSet ((fun z ↦ concatenate z.1 z.2) '' G))
    (hz : ∀ z ∈ G, z.1 ∈ E ∧ ‖z.2‖ ≤ 3 ∧
      ‖fderiv ℝ (fun w ↦ F (z.1, w)) z.2‖ ≤ 2 + 4 * (C.k.val : ℝ)) :
    ∃ B ∈ C.family, B ⊆ E ∧ (∀ y ∈ B, C.a y * ‖fderiv ℝ ψ y‖ ≤ τ) ∧
      ∀ z ∈ G, z.1 ∈ B → C.a z.1 * ‖fderiv ℝ (fun x ↦ F (x, z.2)) z.1‖ ≤ ν := by
  let X := {y ∈ E | (candidates C G F ν y).Nonempty}
  obtain ⟨hd,φ,ϑ,hφ,hbφ,hϑ,hbϑ,hsel⟩ :=
    choose_maps C he ha hb hc hf hsub hg (fun z h ↦ ⟨(hz z h).1,(hz z h).2.1⟩) ν
  obtain ⟨V,hv,hopen,hve,hi,hcφ,hcϑ⟩ :=
    smooth_base C he (X := X) (fun _ h ↦ h.1) hd hφ hϑ
  let K := 2 + 4 * (C.k.val : ℝ)
  have hK : 0 ≤ K := by unfold K; positivity
  have contradiction (y) (hy : y ∈ X ∩ V) :
      ν < C.a y * ‖horizontal F y (φ y)‖ ∧
      C.a y * ‖horizontal F y (φ y)‖ ≤ C.a y * (‖fderiv ℝ ϑ y‖ + K * ‖fderiv ℝ φ y‖) := by
    have hG := (hsel y hy.1).1.1
    have heq : ϑ =ᶠ[𝓝 y] fun x ↦ F (x,φ x) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hi hy)] with x hx
      exact (hsel x hx).2
    have hF := (hc.contDiffAt (ha.mem_nhds (hsub hG))).differentiableAt one_ne_zero
    have hφ' := (hcφ.contDiffAt (hopen.mem_nhds hy.2)).differentiableAt one_ne_zero
    have hbound := selection_bound C hF hφ' heq (hz _ hG).2.2
    exact ⟨(hsel y hy.1).1.2,mul_le_mul_of_nonneg_left hbound (C.width.2.1 y (he.1 hy.1.1)).le⟩
  obtain ⟨B,hB,hbv,hψ',hmax⟩ :=
    clear_three C hv hopen hve hφ hbφ hcφ hϑ hbϑ hcϑ hψ hbψ hdψ hν hτ
  have avoid (y) (hy : y ∈ B) : y ∉ X := by
    intro hx
    have hpos := C.width.2.1 _ (he.1 (hve (hbv hy)))
    let L := max ‖fderiv ℝ ϑ y‖ ‖fderiv ℝ φ y‖
    have hM : C.a y * L ≤ (1 + K)⁻¹ * ν := by
      rw [show 1 + K = 3 + 4 * (C.k.val : ℝ) by unfold K; ring]
      exact hmax y hy
    obtain ⟨hl,hr⟩ := contradiction y ⟨hx,hbv hy⟩
    apply (hl.trans_le hr).not_ge
    calc
      _ ≤ C.a y * (L + K * L) := mul_le_mul_of_nonneg_left
        (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)) hpos.le
      _ = (1 + K) * (C.a y * L) := by ring
      _ ≤ (1 + K) * ((1 + K)⁻¹ * ν) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = ν := mul_inv_cancel_left₀ (by positivity) _
  refine ⟨B,hB,hbv.trans hve,hψ',?_⟩
  intro z hG hy
  exact le_of_not_gt fun h ↦ avoid z.1 hy ⟨(hz z hG).1,z.2,hG,h⟩

#print axioms choice_clear

end DefinableGradient.Return.Central
