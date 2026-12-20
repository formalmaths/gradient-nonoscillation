module

public import DefinableGradient.VisitWorkComparison

/-! # Transfer of the two trajectory estimates to the physical energy -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}
  {l : Point C.m → Point p} {w : Point C.m × ℝ → ℝ} {R : ℝ}

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-choice), transfer just the two
trajectory inequalities of Theorem 3.32; see `work_original` in `VisitWorkOriginal`.
The case of a singleton interval is handled before invoking either one. -/
theorem transfer_inequalities (hs : E ⊆ U) (ho : IsOpen E) (hl : ContDiffOn ℝ 2 l E)
    (hwork : ∀ a b : ℝ, a < b → ∀ γ,
        ProfileTrajectory (m := ⟨C.m,C.positiveDim⟩) (k := C.k)
          (domain C U ∩ (U ×ˢ C.Sdisk)) (fun w ↦ (pulled C w).1)
          (fun w ↦ (pulled C w).2) E a b γ →
        w ((γ b).1,C.H (γ b)) - w ((γ a).1,C.H (γ a)) ≤
          -(1/16) * (∫ t in a..b, ‖deriv (Prod.snd ∘ γ) t‖) +
            R * (∫ t in a..b, ‖deriv (l ∘ Prod.fst ∘ γ) t‖))
    (hup : ∀ ε : ℝ, 0 < ε → ∃ V ∈ C.family, V ⊆ E ∧
      ∀ a b : ℝ, a < b → ∀ γ,
        ProfileTrajectory (m := ⟨C.m,C.positiveDim⟩) (k := C.k)
          (domain C U ∩ (U ×ˢ C.Sdisk)) (fun w ↦ (pulled C w).1)
          (fun w ↦ (pulled C w).2) V a b γ →
        w ((γ b).1,C.H (γ b)) - w ((γ a).1,C.H (γ a)) ≤ ε) :
    ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.𝓓,
      ∀ s ∈ C.Ldisk ∩ C.y ⁻¹' E, ∀ t ∈ C.Ldisk ∩ C.y ⁻¹' E, s ≤ t →
      Icc s t ⊆ (C.Ldisk ∩ C.y ⁻¹' E) ∩ B →
      w (C.y t,C.energyAt t) - w (C.y s,C.energyAt s) ≤ min τ
        (R * (∫ v in s..t, ‖fderiv ℝ l (C.y v) (deriv C.y v)‖) -
          (16 : ℝ)⁻¹ * (∫ v in s..t, ‖deriv C.z v‖)) := by
  intro τ ht
  obtain ⟨V,hV,hVE,h⟩ := hup _ ht
  obtain ⟨B,hB,hsub⟩ := transfer_base C hV
  refine ⟨B,hB,?_⟩
  intro s hs' t ht' hst hi
  rcases hst.eq_or_lt with he|hlt
  · subst t
    simp [ht.le]
  have hI : Icc s t ⊆ C.Ldisk ∩ C.y ⁻¹' E := hi.trans inter_subset_left
  have hJ : Icc s t ⊆ C.Ldisk ∩ C.y ⁻¹' V :=
    fun _ hx ↦ ⟨(hi hx).1.1,(hsub ⟨(hi hx).2,(hi hx).1.1⟩).2⟩
  have hvisit (b) (hb : b ∈ C.Ldisk ∩ C.y ⁻¹' E) : b ∈ C.times := by
    rw [C.inDisk] at hb
    exact hb.1.1
  rw [(disk_identities C _ (hvisit t ht')).2.2.2,(disk_identities C _ (hvisit s hs')).2.2.2]
  refine le_min (h _ _ hlt _ (trajectory C (hVE.trans hs) hJ)) ?_
  have he : (∫ v in s..t, ‖fderiv ℝ l (C.y v) (deriv C.y v)‖) =
      ∫ v in s..t, ‖deriv (l ∘ C.y) v‖ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro v hv
    have hm := hvisit v (hI hv)
    have hy := ((disk_open C).2.2.fst.contDiffAt
      ((disk_open C).1.mem_nhds hm)).differentiableAt one_ne_zero
    have hd := (hl.contDiffAt (ho.mem_nhds (hI hv).2)).differentiableAt (by norm_num)
    exact congrArg norm (hd.hasFDerivAt.comp_hasDerivAt v hy.hasDerivAt).deriv.symm
  rw [he,sub_eq_add_neg (R * _),add_comm (R * _),← neg_mul,← one_div]
  exact hwork _ _ hlt _ (trajectory C hs hI)

#print axioms transfer_inequalities

end DefinableGradient.Visits.DiskWork
