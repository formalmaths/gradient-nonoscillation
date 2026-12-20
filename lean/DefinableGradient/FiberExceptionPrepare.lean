module

public import DefinableGradient.FiberException

/-! # Definable choices on the positive lower-limit exceptional sets -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Unary
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {m : ℕ} {W : Set (Point m)} {O : Set (Point (m + 1))}
  {width : Point m → ℝ} {d : Point (m + 1) → ℝ}

/-- Lemma 2.53 (nri:s2:diff), replace the right-germ quantifier by
a positive finite interval, truncated by the ceiling of the strip. -/
theorem exceptional_iff_thresholds (hp : ∀ x ∈ W, 0 < width x)
    (hO : ∀ x ∈ W, ∀ s ∈ Ioo 0 (width x), concatenate x (singletonCoord s) ∈ O)
    (σ : ℝ) (x : Point m) :
    x ∈ exceptional W σ d ↔ ∃ v : Point 2, Thresholds W O width d σ x (v 0) (v 1) := by
  constructor
  · rintro ⟨hx,e,he,hh⟩
    obtain ⟨c,hc,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    refine ⟨toLp 2 ![e,min c (width x)],⟨hx,min_le_right _ _⟩,he,
      lt_min hc (hp x hx),?_⟩
    rintro s ⟨hs,hs'⟩
    exact ⟨hO x hx s ⟨hs,hs'.trans_le (min_le_right _ _)⟩,
      ht ⟨hs,hs'.trans_le (min_le_left _ _)⟩⟩
  · rintro ⟨v,hv⟩
    refine ⟨hv.1.1,v 0,hv.2.1,?_⟩
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨v 1,hv.2.2.1,fun s hs ↦ (hv.2.2.2 s hs).2⟩

/-- Lemma 2.53 (nri:s2:diff). Project the definable
threshold relation and use definable choice to select a pair on that
projection. The generic regularity conclusion of cell decomposition gives
a relatively dense open continuity locus inside its interior. -/
theorem exceptional_prepare (hm : 0 < m) (hwdef : S.DefScalar W width)
    (hp : ∀ x ∈ W, 0 < width x)
    (hO : ∀ x ∈ W, ∀ s ∈ Ioo 0 (width x), concatenate x (singletonCoord s) ∈ O)
    (hd : S.DefScalar O d) (σ : ℝ) :
    S.DefSet (exceptional W σ d) ∧ ∃ A ⊆ exceptional W σ d, IsOpen A ∧ S.DefSet A ∧
      dimension (exceptional W σ d \ A) < (m : EReal) ∧ ∃ ε γ : Point m → ℝ,
      S.DefScalar A ε ∧ S.DefScalar A γ ∧ ContinuousOn ε A ∧ ContinuousOn γ A ∧
      ∀ x ∈ A, 0 < ε x ∧ 0 < γ x ∧ ∀ s ∈ Ioo 0 (γ x),
        s < width x ∧ ε x ≤ σ * d (concatenate x (singletonCoord s)) := by
  let E := exceptional W σ d
  let P := fun x ↦ {v : Point 2 | Thresholds W O width d σ x (v 0) (v 1)}
  have hP : Fibers S P := thresholds_test hm (Nat.add_pos_left hm 2) hwdef hd σ
    (first m 2) (second m 2 0) (second m 2 1)
  have hE : S.DefSet E := iff_test (exists_point hm (by decide : 0 < 2)
    (P := fun x v ↦ v ∈ P x) hP) fun x ↦ (exceptional_iff_thresholds hp hO σ x).symm
  obtain ⟨v,hv,hsel⟩ := hP.choice hm (by decide) hE fun x hx ↦
    (exceptional_iff_thresholds hp hO σ x).mp hx
  have hint := S.interior_def hE
  obtain ⟨A,hA,hs⟩ := NormalChart.FrameSmooth.smooth hm (by decide : 0 < 2)
    isOpen_interior hint (S.defMap_subset hm (by decide) hv hint interior_subset) 1
  have hsub : A ⊆ E := hA.sub.trans interior_subset
  have hsmall : dimension (E \ A) < (m : EReal) := by
    apply Boundary.small_of_interior
    rw [Set.sdiff_eq,interior_inter,interior_compl]
    exact eq_empty_iff_forall_notMem.mpr fun _ hh ↦ hh.2 (hA.dense hh.1)
  have ha := S.defMap_subset hm (by decide : 0 < 2) hv hA.defSet hsub
  refine ⟨hE,A,hsub,hA.op,hA.defSet,hsmall,fun x ↦ v x 0,fun x ↦ v x 1,
    NormalChart.RankAux.coord_def hm (by decide) ha 0,
    NormalChart.RankAux.coord_def hm (by decide) ha 1,
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hs.continuousOn,
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hs.continuousOn,?_⟩
  intro x hx
  have hx' := hsel x (hsub hx)
  exact ⟨hx'.2.1,hx'.2.2.1,fun s hs' ↦ ⟨hs'.2.trans_le hx'.1.2,(hx'.2.2.2 s hs').2⟩⟩

#print axioms exceptional_iff_thresholds
#print axioms exceptional_prepare

end DefinableGradient.Unary
