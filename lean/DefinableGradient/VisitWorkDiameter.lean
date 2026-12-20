module

public import DefinableGradient.VisitWorkTransfer

/-! # The final diameter inequality from the chosen work label -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}
  {l : Point C.m → Point p} {w : Point C.m × ℝ → ℝ} {R : ℝ}

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-diameter). The final use of
Proposition 3.40 with the increment from eq:s3-work-choice. -/
theorem diameter (hp : previous C.toWidth) (hr : 0 < R)
    (hE : E ∈ C.family) (ho : IsOpen E) (hs : E ⊆ C.W)
    (hl : ContDiffOn ℝ 2 l E) (hb : Bornology.IsBounded (l '' E)) (hd : C.S.DefMap E l)
    (h : ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.𝓓,
      ∀ s ∈ C.Ldisk ∩ C.y ⁻¹' E, ∀ t ∈ C.Ldisk ∩ C.y ⁻¹' E, s ≤ t →
      Icc s t ⊆ (C.Ldisk ∩ C.y ⁻¹' E) ∩ B →
      w (C.y t,C.energyAt t) - w (C.y s,C.energyAt s) ≤ min τ
        (R * (∫ v in s..t, ‖fderiv ℝ l (C.y v) (deriv C.y v)‖) -
          (16 : ℝ)⁻¹ * (∫ v in s..t, ‖deriv C.z v‖))) :
    ∀ ε : ℝ, 0 < ε → ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ C.times ∩ C.y ⁻¹' E ∧
      ∀ s ∈ B ∩ C.Ldisk, ∀ t ∈ B ∩ C.Ldisk, s ≤ t → Icc s t ⊆ B ∩ C.Ldisk →
        w (C.y t,C.energyAt t) - w (C.y s,C.energyAt s) ≤
          ε - (16 : ℝ)⁻¹ * displacement C.toWidth C.z s t := by
  intro ε hε
  obtain ⟨B,hB,hsub,hw⟩ := toll_original C hp p R hr E hE ho hs l (hl.of_le (by norm_num))
    hb hd (fun t ↦ w (C.y t,C.energyAt t)) h ε hε
  refine ⟨B,hB,?_,?_⟩
  · intro t ht
    have hL := ht.2
    rw [C.inDisk] at hL
    exact ⟨hL.1,(hsub ht).2⟩
  · intro s hs t ht hst hi
    exact hw s (hsub hs) t (hsub ht) hst (fun _ hx ↦ ⟨hsub (hi hx),(hi hx).1⟩)

#print axioms diameter

end DefinableGradient.Visits.DiskWork
