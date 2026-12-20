module

public import DefinableGradient.BandCellsDiscard

/-! # Exceptional graphs and open bands at a fixed parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, it:parameter-graph), composition on a
section of an exceptional graph with t held fixed. -/
theorem graph_section {t : Point p} {W : Set (Point m)}
    {A : Set (Point p × Point m × ℝ)} {g : Point m → ℝ}
    (hg : ContDiffOn ℝ 2 g W) (hf : ContDiffOn ℝ 2 f A)
    (ha : ∀ y ∈ W, (t, y, g y) ∈ A) :
    ContDiffOn ℝ 2 (fun y ↦ f (t, y, g y)) W :=
  hf.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk hg)) (fun y hy ↦ ha y hy)

/-- Lemma 3.24 (lem:band-cells, it:parameter-smooth, eq:parameter-slice),
restrict a definable band to the open fiber of the refined base. -/
theorem restrict_band {t : Point p} {W : Set (Point m)}
    {B : Set (Point p × Point m × ℝ)} {a c : Point m → ℝ}
    (hw : IsOpen W) (hd : S.DefSet W)
    (ha : ContDiffOn ℝ 2 a W) (hc : ContDiffOn ℝ 2 c W)
    (hB : S.DefSet (external '' B)) (hf : ContDiffOn ℝ 2 f B)
    (he : ∀ y ∈ W, ∀ E : ℝ, (t, y, E) ∈ B ↔ E ∈ Ioo (a y) (c y)) :
    ∃ A ⊆ W ×ˢ (univ : Set ℝ), IsOpen A ∧ S.DefSet (Cap.pair '' A) ∧
      A = {z | z.1 ∈ W ∧ z.2 ∈ Ioo (a z.1) (c z.1)} ∧ ContDiffOn ℝ 2 (fun z ↦ f (t, z)) A := by
  let A := {z : Point m × ℝ | z.1 ∈ W ∧ z.2 ∈ Ioo (a z.1) (c z.1)}
  have hA : MapsTo (fun z ↦ (t,z)) A B := fun z hz ↦ (he _ hz.1 _).mpr hz.2
  refine ⟨A,fun _ hz ↦ ⟨hz.1,mem_univ _⟩,?_,?_,rfl,
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hA⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro ⟨y,E⟩ ⟨hy,hl,hr⟩
    have h₁ := ha.continuousOn.continuousAt (hw.mem_nhds hy)
    have h₂ := hc.continuousOn.continuousAt (hw.mem_nhds hy)
    have hp : ContinuousAt (@Prod.fst (Point m) ℝ) (y,E) := continuousAt_fst
    have h0 : ∀ᶠ z in 𝓝 (y,E), z.1 ∈ W := hp (hw.mem_nhds hy)
    exact inter_mem h0
      (inter_mem (ContinuousAt.eventually_lt (h₁.comp hp) continuousAt_snd hl)
        (ContinuousAt.eventually_lt continuousAt_snd (h₂.comp hp) hr))
  · have ht : Tuple (fun _ : Point (m.val+1) ↦ t) := fun i ↦ Formula.const (t i)
    have h₁ := (first m.val 1).mem (Nat.succ_pos _) m.pos hd
    have h₂ := (ht.cat (Formula.identity _)).mem (Nat.succ_pos _) (Nat.add_pos_left p.pos _) hB
    apply iff_test (h₁.conj h₂)
    intro x
    constructor
    · rintro ⟨hy,⟨z,hz,heq⟩⟩
      have h := congrArg unpackExt heq
      rw [read_ext,unpackExt,fstCoord_concat,last_concat] at h
      subst z
      exact ⟨Choice.readPair x,⟨hy,(he _ hy _).mp hz⟩,Choice.pair_read x⟩
    · rintro ⟨⟨y,r⟩,hy,rfl⟩
      exact ⟨by rw [Cap.pair,fstCoord_concat]; exact hy.1,mem_image_of_mem _ (hA hy)⟩

#print axioms graph_section
#print axioms restrict_band

end DefinableGradient.Levels.BandCells
