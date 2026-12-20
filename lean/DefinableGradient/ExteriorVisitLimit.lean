module

public import DefinableGradient.ExteriorVisitSmooth
public import DefinableGradient.Recurrence

/-! # Convergence if an accessed profile is bounded on a late set -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a : Point C.m → ℝ} {W O : Set (Point C.m)}
    {K : ℝ} {u : ℝ → Point C.k}

/-- Lemma 4.2 (lem:exterior-visits, eq:exterior-bounded).
Use ordered recurrence for two events in 2.33 on the intersection
of G with the late set of definition of the bounded work. -/
theorem bounded_limit {B₁ G : Set ℝ} {w : ℝ → ℝ} (h₁ : B₁ ∈ C.𝓓)
    (hw : Bornology.IsBounded (w '' (G ∩ B₁)))
    (hu : Bornology.IsBounded (u '' (G ∩ B₁)))
    (hcost : ∀ ε : ℝ, 0 < ε → ∃ B₂ ∈ C.𝓓, B₂ ⊆ B₁ ∧
      ∀ s ∈ G ∩ B₂, ∀ t ∈ G ∩ B₂, s ≤ t → Icc s t ⊆ G ∩ B₂ →
        w t - w s ≤ ε - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t))
    (hG : G ∈ C.𝓓) :
    ∃ v : Point C.k, HasLimit C.𝓓 (G ∩ B₁) u v := by
  have h : MaximalTimeFilter (d := dim C.m C.k) C.J C.𝓓 C.x C.A :=
    ⟨C.time,C.alternation,C.maximal⟩
  have hv : ∀ D ∈ C.𝓓, ∀ E₁ ⊆ C.J, ∀ E₂ ⊆ C.J, Recurrent C.J C.𝓓 E₁ →
      Recurrent C.J C.𝓓 E₂ → ∃ s ∈ D, ∃ t ∈ D, s < t ∧ Icc s t ⊆ D ∧ s ∈ E₁ ∧ t ∈ E₂ := by
    intro D hd E hE F hF he hf
    let A (i : Fin 2) := if i = 0 then E else F
    have hs (i) : A i ⊆ C.J := by unfold A; split <;> assumption
    have hr (i) : Recurrent C.J C.𝓓 (A i) := by unfold A; split <;> assumption
    obtain ⟨I,⟨a,_,b,_,_,rfl⟩,hi,t,ht,hm⟩ := ordered_visits h hd (by decide : 0 < 2) A hs hr
    exact ⟨_,hi (ht 0).1,_,hi (ht 1).1,hm (by decide : (0 : Fin 2) < 1),
      (Icc_subset_Icc (ht 0).1.1 (ht 1).1.2).trans hi,(ht 0).2,(ht 1).2⟩
  have hlate := C.time.inter hG h₁
  obtain ⟨_,v,_,hl⟩ := block_limit (q := C.k) C.time hlate
    (show (0 : ℝ) ≤ 16⁻¹ by norm_num) w u hw hu hv (fun ε hε ↦ by
      obtain ⟨D,hd,hs,hc⟩ := hcost ε hε
      exact ⟨_,C.time.inter hG hd,fun _ h ↦ ⟨h.1,hs h.2⟩,hc⟩)
  refine ⟨(16 : ℝ) • v,?_⟩
  intro ε hε
  refine C.time.upward (hl (ε / 16) (by positivity)) ?_
    (fun _ ht ↦ C.time.domain hlate ht.1)
  rintro t ⟨ht,hs⟩
  refine ⟨ht,?_⟩
  have he : u t - (16 : ℝ) • v = (16 : ℝ) • ((16 : ℝ)⁻¹ • u t - v) := by
    rw [smul_sub,smul_inv_smul₀ (by norm_num : (16 : ℝ) ≠ 0)]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  linarith only [hs]

#print axioms bounded_limit

end DefinableGradient.Excursions.WidthVisits
