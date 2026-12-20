module

public import DefinableGradient.PolarItineraryStopping

/-! # An arbitrarily short angular itinerary with a fixed number of pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

variable {𝓐 𝓒 : Set (Set (Point (dim C.m C.k)))}
  {f : Point (dim C.m C.k) → Point p}

variable {v : Point C.k}

variable {G : Set (Set ℝ)}

variable {D : Set ℝ} {m : ℕ+}

variable {s t R κ δ α : ℝ} {W : ℝ → ℝ} {a : Point p}

/-- Theorem 4.8 (nri:polar, eq:polar-small). The continuous integral
cannot reach κ for the first time, since even equality would imply
the estimate κ/2 on the corresponding initial subinterval. -/
theorem below (hi : Icc s t ⊆ C.positiveTimes) (hst : s ≤ t) (hk : 0 < κ)
    (h : ∀ b ∈ Icc s t, (∫ r in s..b, ‖deriv C.ω r‖) ≤ κ →
      (∫ r in s..b, ‖deriv C.ω r‖) ≤ κ / 2) :
    (∫ r in s..t, ‖deriv C.ω r‖) < κ := by
  obtain ⟨ho,_,hc⟩ := Comparison.path_smooth C
  have hw : ContDiffOn ℝ 1 C.ω C.positiveTimes := hc.snd
  have hu : uIcc s t ⊆ C.positiveTimes := by rwa [uIcc_of_le hst]
  have hint : IntervalIntegrable (fun b ↦ ‖deriv C.ω b‖) volume s t :=
    ((hw.continuousOn_deriv_of_isOpen ho le_rfl).norm.mono hu).intervalIntegrable
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hst] at hcont
  by_contra! hn
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc hst hcont
    (show κ ∈ Icc (∫ r in s..s, ‖deriv C.ω r‖) (∫ r in s..t, ‖deriv C.ω r‖)
      from ⟨by simpa using hk.le,hn⟩)
  exact (half_lt_self hk).not_ge (he.symm.trans_le (h b hb he.le))

set_option maxHeartbeats 650000 in
-- The same angular cover and count must work for all subsequent tolerances.
/-- Theorem 4.8(v) (nri:polar, it:polar-itinerary). Choose the count
for the sign refinement before ε, apply eq:polar-stop and pass back
to the given partition. -/
theorem itinerary (hE : E ∈ family C) (ho : IsOpen E)
    (hb : Bornology.IsBounded (l '' E)) (hd : C.S.DefMap E l) (hl : ContDiffOn ℝ 2 l E)
    (hR : 1 ≤ R) (hW : HasLimit C.exterior (times C E) W α)
    (hw : ∀ s ∈ times C E, ∀ t ∈ times C E, s ≤ t → Icc s t ⊆ times C E →
      W t - W s ≤ -(16 : ℝ)⁻¹ * (∫ b in s..t, ‖deriv C.ω b‖) +
        R * (∫ b in s..t, ‖deriv (l ∘ C.Q) b‖)) :
    ∀ 𝓐 ∈ Blocks.Part (univ : Set (Point (dim C.m C.k))), 𝓐.Finite → 0 < 𝓐.ncard →
      (∀ A ∈ 𝓐, C.S.DefSet A) → ∃ m : ℕ+, ∀ ε : ℝ, 0 < ε →
      ∃ B ∈ C.exterior, B ⊆ times C E ∧ ∀ s ∈ B, ∀ t ∈ B, s ≤ t → Icc s t ⊆ B →
        Icc s t ∈ PieceBlocks (d := dim C.m C.k) C.J C.x 𝓐 m ∧
          (∫ b in s..t, ‖deriv C.ω b‖) < ε := by
  intro A hA hf _ hdef
  have hl' := hl.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨g,hg,hvel,_⟩ := signs C hE ho hl' hd
  obtain ⟨ha,hfin,hdef',href,_⟩ := partition C hA hf hdef hg
  obtain ⟨B,hB,hs,m',σ,hσ,hshort⟩ := short C hE ha hfin hdef'
  obtain ⟨b,hb'⟩ := observation_limit C hE hb hd
  refine ⟨m',?_⟩
  intro ε hε
  let k := min ε σ
  let T := 64 * (1 + R * m'.val * p.val)
  have hk : 0 < k := lt_min hε hσ
  have hR' := zero_lt_one.trans_le hR
  have hT : 0 < T := by unfold T; positivity
  let ϱ := T⁻¹ * k
  have hϱ : 0 < ϱ := mul_pos (inv_pos.mpr hT) hk
  have hk' : T * ϱ = k := mul_inv_cancel_left₀ hT.ne' _
  let F := {t ∈ B | ‖W t - α‖ + ‖(l ∘ C.Q) t - b‖ < ϱ}
  have ht := (exterior_original C).1.1
  have hF : F ∈ C.exterior := by
    refine ht.upward (ht.inter hB (ht.inter (hW _ (half_pos hϱ)) (hb' _ (half_pos hϱ)))) ?_
      ((sep_subset _ _).trans (ht.domain hB))
    exact fun t h ↦ ⟨h.1,(add_lt_add h.2.1.2 h.2.2.2).trans_eq (add_halves _)⟩
  refine ⟨F,hF,(sep_subset _ _).trans hs,?_⟩
  intro s _ t _ hst hi
  have hsub : Icc s t ⊆ B := hi.trans (sep_subset _ _)
  have hlen := below C ((hsub.trans hs).trans inter_subset_left) hst hk (by
    intro r hr hle
    have hsr : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hr.2
    have hp := hshort s r hr.1 (hsr.trans hsub) (hle.trans (min_le_right _ _))
    exact stop C ho hl' hvel hR hw hr.1 (hsr.trans (hsub.trans hs)) hϱ hk'
      (fun _ h ↦ (hi (hsr h)).2) hp)
  obtain ⟨h₁,h₂,P,hP,hPf,hPc,hconv,hcell⟩ :=
    hshort s t hst hsub (hlen.le.trans (min_le_right _ _))
  refine ⟨⟨h₁,h₂,P,hP,hPf,hPc,hconv,?_⟩,hlen.trans_le (min_le_left _ _)⟩
  intro Z hZ
  obtain ⟨Y,hY,hy⟩ := hcell Z hZ
  obtain ⟨X,hX,hsub'⟩ := href Y hY
  exact ⟨X,hX,hy.trans hsub'⟩

#print axioms below
#print axioms itinerary

end DefinableGradient.Polar.Height
