module

public import DefinableGradient.WorkPrimitiveCauchy

/-! # Completeness in the uniform norm for the family of primitives -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-limit), use completeness
of the space of continuous functions on [0,1] for the image filter. -/
theorem complete (hT : CompleteOpenFamily S U T) (hv : V ∈ T)
    (hc : ContinuousOn D (V ×ˢ Icc 0 1))
    (h : ∀ ε : ℝ, 0 < ε → ∃ E ∈ T, E ⊆ V ∧
      ∀ y ∈ E, ∀ z ∈ E, ∀ s ∈ Icc (0 : ℝ) 1, |D (y,s) - D (z,s)| ≤ ε) :
    ∃ d : ℝ → ℝ, ContinuousOn d (Icc 0 1) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ E ∈ T, E ⊆ V ∧ ∀ y ∈ E, ∀ s ∈ Icc (0 : ℝ) 1, |D (y,s) - d s| ≤ ε := by
  classical
  let I := Icc (0 : ℝ) 1
  have hd (y : V) : ContinuousOn (fun s ↦ D (y.val,s)) I :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs ↦ ⟨y.property,hs⟩)
  let G : V → C(↥I,ℝ) := fun y ↦
    ⟨fun s ↦ D (y.val,s.val),continuousOn_iff_continuous_domRestrict.mp (hd y)⟩
  let B := fun E : Set (Point m) ↦ G '' {y : V | y.val ∈ E}
  let L : Filter C(↥I,ℝ) := {
    sets := {A | ∃ E ∈ T, B E ⊆ A}
    univ_sets := ⟨V,hv,subset_univ _⟩
    sets_of_superset := fun ⟨E,he,hs⟩ hs' ↦ ⟨E,he,hs.trans hs'⟩
    inter_sets := by
      rintro _ _ ⟨E,he,hs⟩ ⟨F,hf,ht⟩
      refine ⟨_,hT.inter_mem he hf,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨hs ⟨y,hy.1,rfl⟩,ht ⟨y,hy.2,rfl⟩⟩ }
  have hL : L.NeBot := by
    apply forall_mem_nonempty_iff_neBot.mp
    rintro _ ⟨E,he,hs⟩
    obtain ⟨y,hy,hE⟩ := hT.member_nonempty (hT.inter_mem hv he)
    exact ⟨_,hs ⟨⟨y,hy⟩,hE,rfl⟩⟩
  have hC : Cauchy L := by
    refine Metric.cauchy_iff.mpr ⟨hL,?_⟩
    intro ε hε
    obtain ⟨E,he,_,hh⟩ := h _ (half_pos hε)
    refine ⟨B E,⟨E,he,Subset.rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr ?_) (half_lt_self hε)
    intro s
    rw [Real.dist_eq]
    exact hh _ hy _ hz _ s.property
  obtain ⟨p,hp⟩ := CompleteSpace.complete hC
  let d := fun s ↦ if hs : s ∈ I then p ⟨s,hs⟩ else 0
  have he (s : I) : d s = p s := dite_eq_left s.property
  refine ⟨d,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · exact p.continuous.congr (fun s ↦ (he s).symm)
  intro ε hε
  obtain ⟨E,hE,hsub⟩ := hp (Metric.ball_mem_nhds p hε)
  refine ⟨_,hT.inter_mem hv hE,inter_subset_left,?_⟩
  intro y hy s hs
  have hu : dist (G ⟨y,hy.1⟩) p < ε := hsub ⟨⟨y,hy.1⟩,hy.2,rfl⟩
  have hh := (ContinuousMap.dist_le hε.le).mp hu.le ⟨s,hs⟩
  rw [Real.dist_eq,← he] at hh
  exact hh

#print axioms complete

end DefinableGradient.Levels.WorkPrimitive
