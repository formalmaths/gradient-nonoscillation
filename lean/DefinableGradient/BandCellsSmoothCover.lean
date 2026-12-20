module

public import DefinableGradient.BandCellsStrata

/-! # Finite definable cover by sets of twice differentiable restriction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

variable {S : OMinimal} {n : ℕ}

/-- Lemma 3.24 (lem:band-cells). Proof of the finite regularity input to
the cited cylindrical C² decomposition. Cover the generic open set and
induct on dimension for all the remaining points. The cover need not yet
be disjoint, since the next incidence refinement separates all its sets. -/
theorem smooth_cover (hn : 0 < n) (S : OMinimal) (d : ℕ) :
    ∀ f : Point d → Point n, S.DefMap univ f →
      ∃ F : Set (Set (Point d)), F.Finite ∧ (∀ x, ∃ V ∈ F, x ∈ V) ∧
        ∀ V ∈ F, S.DefSet V ∧ ContDiffOn ℝ 2 f V := by
  induction d with
  | zero =>
    intro f _
    refine ⟨{univ},finite_singleton _,fun x ↦ ⟨univ,rfl,mem_univ _⟩,?_⟩
    rintro _ (rfl : _ = univ)
    exact ⟨S.all_zero _,(contDiffOn_const (c := f 0)).congr fun x _ ↦
      congrArg f (Subsingleton.elim x 0)⟩
  | succ d ih =>
    intro f hf
    obtain ⟨V,hv,hc⟩ := FrameSmooth.smooth (Nat.succ_pos d) hn isOpen_univ
      (Test.true_test S _) hf 2
    have he := S.difference (Test.true_test S _) hv.defSet
    obtain ⟨p,R,g,hg,hr⟩ := exceptional_graphs he (Boundary.small_interior _ hv.exceptional)
    let F := fun i u ↦ f ((R i).symm (concatenate u (g i u)))
    have hd (i) : S.DefMap univ (F i) :=
      RankAux.compose_def (Nat.succ_pos d)
        (rotate_defMap (RankAux.position_def (hg i) (fun _ ↦ rfl)) (R i).symm)
        hf (fun _ _ ↦ mem_univ _)
    choose G hG hcov hs using fun i ↦ ih (F i) (hd i)
    let W := fun i (D : Set (Point d)) ↦ (R i).symm '' ((fun u ↦ concatenate u (g i u)) '' D)
    refine ⟨insert V (⋃ i, W i '' G i),
      (finite_iUnion fun i ↦ (hG i).image (W i)).insert _,?_,?_⟩
    · intro x
      by_cases hx : x ∈ V
      · exact ⟨V,mem_insert _ _,hx⟩
      obtain ⟨i,u,hu⟩ := hr x ⟨mem_univ _,hx⟩
      obtain ⟨D,hD,hud⟩ := hcov i u
      exact ⟨W i D,Or.inr (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hD⟩),
        _,⟨u,hud,rfl⟩,by dsimp only; rw [← hu,(R i).symm_apply_apply]⟩
    · rintro D (rfl|hD)
      · exact ⟨hv.defSet,hc⟩
      obtain ⟨i,B,hB,rfl⟩ := mem_iUnion.mp hD
      have h := hs i B hB
      exact ⟨rotate_defSet (RankAux.restrict_def h.1 (hg i)) (R i).symm,
        smooth_on_graph (R i) (g i) h.2⟩

#print axioms smooth_cover

end DefinableGradient.Levels.BandCells
