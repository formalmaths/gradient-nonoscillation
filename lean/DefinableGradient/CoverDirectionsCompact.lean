module

public import DefinableGradient.CoverPatch
public import DefinableGradient.FourthCoordinate
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Finitely many directions simultaneously separating two normal forms -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

variable {n : ℕ} {Ω : Set (Point n)}

/-- Lemma 2.37 (pre:cover). A nonzero functional cannot vanish throughout
a nonempty open set. This follows by differentiating an alleged identity. -/
theorem off_kernel (ho : IsOpen Ω) (hn : Ω.Nonempty) (L : Point n →L[ℝ] ℝ)
    (hl : ‖L‖ = 1) : ∃ x ∈ Ω, L x ≠ 0 := by
  by_contra! h
  obtain ⟨x,hx⟩ := hn
  have he : L =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ho.mem_nhds hx] with y hy using h y hy
  have hz : L = 0 :=
    L.hasFDerivAt.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he)
  simp [hz] at hl

/-- Lemma 2.37 (pre:cover). On the compact product of the two dual unit
spheres, the strict separation inequalities define an open cover. Retain
finitely many test directions in the prescribed open set and a common
positive lower bound. -/
theorem directions_compact (ho : IsOpen Ω) (hn : Ω.Nonempty) :
    ∃ (P : Set (Point n)) (δ : ℝ), P.Finite ∧ P ⊆ Ω ∧ 0 < δ ∧
      ∀ L M : Point n →L[ℝ] ℝ, ‖L‖ = 1 → ‖M‖ = 1 →
        ∃ v ∈ P, δ ≤ ‖L v‖ ∧ δ ≤ ‖M v‖ := by
  let T := Metric.sphere (0 : Point n →L[ℝ] ℝ) 1
  let A := {p : Point n × ℝ | p.1 ∈ Ω ∧ 0 < p.2}
  let W := fun p : Point n × ℝ ↦
    {q : (Point n →L[ℝ] ℝ) × (Point n →L[ℝ] ℝ) |
      p.2 < ‖q.1 p.1‖ ∧ p.2 < ‖q.2 p.1‖}
  have hW (p : Point n × ℝ) : IsOpen (W p) :=
    (isOpen_lt continuous_const (continuous_fst.clm_apply continuous_const).norm).inter
      (isOpen_lt continuous_const (continuous_snd.clm_apply continuous_const).norm)
  have hcover : T ×ˢ T ⊆ ⋃ p ∈ A, W p := by
    rintro ⟨L,M⟩ ⟨hL,hM⟩
    have h₁ : ‖L‖ = 1 := by simpa [T,Metric.mem_sphere] using hL
    have h₂ : ‖M‖ = 1 := by simpa [T,Metric.mem_sphere] using hM
    obtain ⟨v,hv,hv'⟩ := off_kernel ho hn L h₁
    have hU : IsOpen (Ω ∩ {u | L u ≠ 0}) :=
      ho.inter (isOpen_ne_fun L.continuous continuous_const)
    obtain ⟨w,⟨hw,hLw⟩,hMw⟩ := off_kernel hU ⟨v,hv,hv'⟩ M h₂
    obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min (norm_pos_iff.mpr hLw) (norm_pos_iff.mpr hMw))
    exact mem_iUnion₂.mpr ⟨(w,δ),⟨hw,hδ⟩,lt_min_iff.mp hd⟩
  have hc : IsCompact T := isCompact_sphere _ _
  obtain ⟨Q,hQ,hfin,hcov⟩ :=
    (hc.prod hc).elim_finite_subcover_image (c := W) (fun p _ ↦ hW p) hcover
  obtain ⟨C,hC⟩ := (hfin.image (fun p ↦ p.2⁻¹)).bddAbove
  have hpos : (0 : ℝ) < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Prod.fst '' Q,(max 1 C)⁻¹,hfin.image _,?_,inv_pos.mpr hpos,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hQ hp).1
  intro L M hL hM
  have hmem : (L,M) ∈ T ×ˢ T := by simp [T,hL,hM]
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (hcov hmem)
  have hle : (max 1 C)⁻¹ ≤ p.2 := by
    have hinv : p.2⁻¹ ≤ C := hC (mem_image_of_mem (fun p ↦ p.2⁻¹) hp)
    exact (inv_le_iff_one_le_mul₀ hpos).mpr (by
      rw [mul_comm,← inv_le_iff_one_le_mul₀ (hQ hp).2]
      exact hinv.trans (le_max_right _ _))
  exact ⟨p.1,mem_image_of_mem _ hp,hle.trans h.1.le,hle.trans h.2.le⟩

#print axioms off_kernel
#print axioms directions_compact

end DefinableGradient.Cover
