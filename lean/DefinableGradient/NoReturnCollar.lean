module

public import DefinableGradient.NoReturnCurve
public import DefinableGradient.BarrierOriginal

/-! # No completed excursion over the punctured base -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn), the application of Lemma 2.58 on O
followed by the minimum of μ and λ on A. -/
theorem inner_collar :
    ∃ A ⊆ base C, IsOpen A ∧ C.S.DefSet A ∧ dimension (base C \ A) < (C.m : EReal) ∧
    ∃ κ, Positive C.S A κ ∧
      ∀ I ⊆ C.𝓙 ∩ C.B ⁻¹' A, IsCompact I → Convex ℝ I →
        (∀ t ∈ I, ‖C.n t‖ < κ (C.B t)) → Convex ℝ {t ∈ I | C.n t = 0} := by
  obtain ⟨hv,hvc,hv₁⟩ := speed_data C
  obtain ⟨hk,hkc,hk₁⟩ := err_data C
  obtain ⟨A,ha,ho,hd,μ,hμ,hsmall,hbar⟩ := barrier_original C.S _ _ _ _ _
    (potential_data C) (speed C) (err C) hv hvc (fun b hb ↦ (hv₁ b hb).1) hk hkc hk₁
  obtain ⟨hr,hrc,hrp⟩ := radius_positive C
  refine ⟨A,ha,ho,hd,hsmall,fun b ↦ min (μ b) (radius C b),
    ⟨min_def hμ.1 (restrict one_pos hr hd ha),hμ.2.1.inf (hrc.mono ha),
      fun b hb ↦ lt_min (hμ.2.2 b hb) (hrp b (ha hb))⟩,?_⟩
  intro I hI _ hcv hwidth
  rw [convex_iff_ordConnected,ordConnected_iff]
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · simpa only [Icc_self,singleton_subset_iff] using hs
  have hi := hcv.ordConnected.out hs.1 ht.1
  have hj : Icc s t ⊆ C.𝓙 := fun _ hu ↦ (hI (hi hu)).1
  have hb : MapsTo C.B (Icc s t) A := fun _ hu ↦ (hI (hi hu)).2
  have hy (u) (hu : u ∈ Icc s t) := lt_min_iff.mp (hwidth u (hi hu))
  have hc := (visits_data C).2.mono hj
  have hz := hbar s t hlt C.B C.n hc.fst hc.snd
    (fun u hu ↦ (radius_ball C _ (ha (hb hu)) _ (hy u hu).2.le).1) hb
    (fun u hu ↦ ⟨(hy u hu).1,velocity_bounds C hlt hu (hj hu) (ha (hb hu)) (hy u hu).2.le⟩)
  have hz' := hz.ordConnected.out (show s ∈ {u ∈ Icc s t | C.n u = 0} from
    ⟨left_mem_Icc.mpr hlt.le,hs.2⟩) (show t ∈ {u ∈ Icc s t | C.n u = 0} from
    ⟨right_mem_Icc.mpr hlt.le,ht.2⟩)
  exact fun _ hu ↦ ⟨hi hu,(hz' hu).2⟩

#print axioms inner_collar

end DefinableGradient.Barrier.NoReturn
