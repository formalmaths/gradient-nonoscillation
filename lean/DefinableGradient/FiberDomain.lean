module

public import DefinableGradient.FiberDomainRegular

/-! # The cylindrical smooth domain used in Lemma 2.53 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open Formula OMinimal Minimum Generic Cover ScalarCounts
variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)} {D : Set (Point (m + 1))}
    {f : Point (m + 1) → Point k} {h : Point m → Point k}

/-- Lemma 2.53 (nri:s2:diff), the full-dimensional cells of the
cylindrical construction above the zero section. The vertical band over
each selected base cell is an open C¹ cell on which f is C¹. -/
theorem smooth_fiber_cells (ho : IsOpen U) (hu : S.DefSet U) (hD : S.DefSet D)
    (hf : S.DefMap D f) (hh : S.DefMap U h)
    (hr : ∀ x ∈ U, ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo 0 η, concatenate x (singletonCoord s) ∈ D) :
    ∃ (T : Set (Set (Point m))) (g : Point m → ℝ), T.Finite ∧ Good S U (⋃₀ T) ∧
      S.DefScalar univ g ∧ (∀ x, 0 < g x) ∧ ContDiffOn ℝ 1 g (⋃₀ T) ∧
      ContDiffOn ℝ 1 h (⋃₀ T) ∧
      (∀ C ∈ T, OpenCellShape S C ∧ OpenCellShape S (band C true true (fun _ ↦ 0) g)) ∧
      band (⋃₀ T) true true (fun _ ↦ 0) g ⊆ D ∧
      ContDiffOn ℝ 1 f (band (⋃₀ T) true true (fun _ ↦ 0) g) := by
  obtain ⟨R,hRD,_,_,hfR,B,hB,g,hg,hpos,hstrip⟩ := regular_vertical_domain ho hu hD hf hr
  obtain ⟨V,hV,hhV⟩ := regular_base_map k.pos ho hu hh
  obtain ⟨L,hL,hgL⟩ := regular_ceiling ho hu hg
  have hbase := (hB.inter hV).inter hL
  obtain ⟨T,hT,hC,hunion⟩ := regular_base_cells hbase.op hbase.defSet
  have hs := hunion.sub
  have hgT : ContDiffOn ℝ 1 g (⋃₀ T) := hgL.mono (hs.trans inter_subset_right)
  have hhT : ContDiffOn ℝ 1 h (⋃₀ T) :=
    hhV.mono (hs.trans (inter_subset_left.trans inter_subset_right))
  have hband : band (⋃₀ T) true true (fun _ ↦ 0) g ⊆ R := by
    rintro _ ⟨x,hx,s,hlo,hhi,rfl⟩
    exact hstrip x (hs hx).1.1 s ⟨hlo rfl,hhi rfl⟩
  have hz : S.DefScalar univ (fun _ : Point m ↦ (0 : ℝ)) := by
    apply scalar_of_test
    exact (Test.true_test S _).conj ((second m 1 0).eq (Formula.const 0) S)
  refine ⟨T,g,hT,hbase.trans hunion,hg,hpos,hgT,hhT,?_,hband.trans hRD,hfR.mono hband⟩
  intro C hc
  have hcell := (hC C hc).2.2.2
  exact ⟨hcell,.strip hcell true true hz hg contDiffOn_const
    (hgT.mono (subset_sUnion_of_mem hc)) (fun _ _ x _ ↦ hpos x)⟩

/-- Lemma 2.53 (nri:s2:diff). Take the union of the
selected smooth base cells and of their first open positive bands. The
continuous ceiling is a single definable section on that union. -/
theorem smooth_fiber_domain (ho : IsOpen U) (hu : S.DefSet U) (hD : S.DefSet D)
    (hf : S.DefMap D f) (hh : S.DefMap U h)
    (hr : ∀ x ∈ U, ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo 0 η, concatenate x (singletonCoord s) ∈ D) :
    ∃ W ⊆ U, IsOpen W ∧ S.DefSet W ∧ ∃ O ⊆ D, IsOpen O ∧ S.DefSet O ∧
      dimension (U \ W) < (m : EReal) ∧ ContDiffOn ℝ 1 h W ∧ ContDiffOn ℝ 1 f O ∧
      ∃ g : Point m → ℝ, S.DefScalar W g ∧ ContinuousOn g W ∧ ∀ x ∈ W, 0 < g x ∧
        ∀ s ∈ Ioo 0 (g x), concatenate x (singletonCoord s) ∈ O := by
  obtain ⟨T,g,_,hW,hg,hpos,hgW,hhW,_,hD',hfO⟩ := smooth_fiber_cells ho hu hD hf hh hr
  have hg' := scalar_on_base hg hW.defSet
  exact ⟨_,hW.sub,hW.op,hW.defSet,_,hD',
    band_open hW.op true true continuousOn_const hgW.continuousOn,
    positive_band_def hg',hW.exceptional,hhW,hfO,g,hg',hgW.continuousOn,fun x hx ↦
    ⟨hpos x,fun s hs ↦ ⟨x,hx,s,fun _ ↦ hs.1,fun _ ↦ hs.2,rfl⟩⟩⟩

#print axioms smooth_fiber_cells
#print axioms smooth_fiber_domain
end DefinableGradient.Unary
