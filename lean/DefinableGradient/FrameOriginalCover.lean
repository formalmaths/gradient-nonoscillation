module

public import DefinableGradient.BandCellsRefine

/-! # Smooth covers for cylindrical decomposition at any finite order -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart.FrameCells
open Time Formula Minimum OMinimal

open Levels.BandCells Cover Blocks
variable {S : OMinimal} {d n : ℕ} {U : Set (Point d)} {ι : Type} [Finite ι]
variable (p : ℕ)

/-- Lemma 2.46 (nri:s2:frame). Transfer the Cᵖ restriction on a graph
to its image by composing with the linear coordinate projection. -/
theorem graph_regular {f : Point (d + 1) → Point n}
    (R : Point (d + 1) ≃ₗᵢ[ℝ] Point (d + 1)) (g : Point d → Point 1)
    {V : Set (Point d)}
    (hf : ContDiffOn ℝ p (fun u ↦ f (R.symm (concatenate u (g u)))) V) :
    ContDiffOn ℝ p f (R.symm '' ((fun u ↦ concatenate u (g u)) '' V)) := by
  let π := fun x ↦ fstCoord d 1 (R x)
  have hp : ContDiff ℝ p π := (unpack d 1).contDiff.fst.comp R.contDiff
  have he (u) : π (R.symm (concatenate u (g u))) = u := by
    simp only [π,R.apply_symm_apply,fstCoord_concat]
  apply (hf.comp hp.contDiffOn _).congr
  · rintro _ ⟨_,⟨u,_,rfl⟩,rfl⟩
    rw [Function.comp_apply,he]
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [he]

/-- Lemma 2.46 (nri:s2:frame). The finite-order version of the
regularity cover used in cylindrical decomposition. Treat the
exceptional set recursively in one fewer variable. -/
theorem regular_cover (hn : 0 < n) (S : OMinimal) (d : ℕ) :
    ∀ f : Point d → Point n, S.DefMap univ f →
      ∃ F : Set (Set (Point d)), F.Finite ∧ (∀ x, ∃ V ∈ F, x ∈ V) ∧
        ∀ V ∈ F, S.DefSet V ∧ ContDiffOn ℝ p f V := by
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
      (Test.true_test S _) hf p
    have he := S.difference (Test.true_test S _) hv.defSet
    obtain ⟨_,R,g,hg,hr⟩ := exceptional_graphs he (Boundary.small_interior _ hv.exceptional)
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
        graph_regular p (R i) (g i) h.2⟩

/-- Lemma 2.46 (nri:s2:frame). Refine the covers for all specified
maps by their incidences, preserving Cᵖ on each resulting piece. -/
theorem regular_partition (hn : 0 < n) (hu : S.DefSet U)
    {f : ι → Point d → Point n} (hf : ∀ i, S.DefMap U (f i)) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∀ i, ContDiffOn ℝ p (f i) V := by
  classical
  choose g hg he using fun i ↦ total_map hu (hf i)
  choose G hG hc hd using fun i ↦ regular_cover p hn S d (g i) (hg i)
  have inst (i : ι) : Finite (G i) := (hG i).to_subtype
  obtain ⟨F,hF,hp,h⟩ := incidence_parts hu
    (fun a : Σ i, G i ↦ a.2.val) (fun a ↦ (hd _ _ a.2.property).1)
  refine ⟨F,hF,hp,fun V hv ↦ ⟨(h V hv).1,?_⟩⟩
  intro i
  obtain ⟨x,hx⟩ := (hp.1 _ hv).2
  obtain ⟨B,hB,hxb⟩ := hc i x
  have hs : V ⊆ B := ((h V hv).2 ⟨i,B,hB⟩).resolve_right
    (fun hd ↦ disjoint_left.mp hd hx hxb)
  exact ((hd i B hB).2.mono hs).congr (fun y hy ↦ (he i ((hp.1 _ hv).1 hy)).symm)

#print axioms graph_regular
#print axioms regular_cover
#print axioms regular_partition

end DefinableGradient.NormalChart.FrameCells
