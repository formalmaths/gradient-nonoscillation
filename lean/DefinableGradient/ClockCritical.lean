module

public import DefinableGradient.GradientDef
public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.CoverSeparated
public import DefinableGradient.BandCellsSmoothPartition
public import DefinableGradient.Observations

/-! # Finiteness of critical values of the oriented potential -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations.Clock
open OMinimal Formula Minimum Blocks

variable {n : ℕ+} {U : Set (Point n)} {G : Point n → ℝ}

/-- Corollary 8.2 (nri:clocks). Choose a point on
each critical level and take a finite smooth partition of its domain.
The identity on the values and the chain rule give opposite derivatives
on its interior outside the finite set of partition boundaries. -/
theorem critical_values (S : OMinimal) (ho : IsOpen U) (hc : ContDiffOn ℝ 1 G U)
    (hd : S.DefScalar U G) : (G '' {x ∈ U | gradient G x = 0}).Finite := by
  let E := {x ∈ U | gradient G x = 0}
  let P := fun u : Point 1 ↦ {x ∈ E | u 0 = G x}
  let A := singletonCoord '' (G '' E)
  have hg := gradient_def S ho hc hd
  have hp : Cover.Fibers S P := by
    have hh := Nat.add_pos_left one_pos n.val
    have hz : Tuple (fun _ : Point (1+n.val) ↦ (0 : Point n)) := fun _ ↦ Formula.const 0
    apply iff_test ((graph hg hh n.pos (second _ _) hz).conj
      (scalar hd hh n.pos (second _ _) (first 1 n.val 0)))
    intro z
    simp only [P, E, mem_ofPred_eq, eq_comm (a := (0 : Point n))]
    tauto
  have hA : S.DefSet A := by
    have ht : Test S (fun u : Point 1 ↦ ∃ x, x ∈ P u) := by
      apply exists_point one_pos n.pos
      exact hp
    apply iff_test ht
    intro u
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨_, ⟨x, hx, rfl⟩, PiLp.ext fun i ↦ ?_⟩
      rw [Fin.fin_one_eq_zero i]
      exact he.symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  obtain ⟨f, hf, hsel⟩ := hp.choice one_pos n.pos hA (by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩)
  let σ := f ∘ singletonCoord
  have he (t) (ht : t ∈ G '' E) : σ t ∈ E ∧ t = G (σ t) :=
    hsel _ (mem_image_of_mem _ ht)
  obtain ⟨F, hF, hpart, hsm⟩ := Levels.BandCells.smooth_partition n.pos hA
    (f := fun _ : Unit ↦ f) (fun _ ↦ hf)
  have hbad : {u ∈ interior (G '' E) | ¬ DifferentiableAt ℝ σ u}.Finite := by
    apply (hF.biUnion (fun V hv ↦ Cover.line_frontier (hsm V hv).1)).subset
    rintro u ⟨hu, hn⟩
    obtain ⟨V, ⟨hv, huV⟩, _⟩ := hpart.2 _ (mem_image_of_mem singletonCoord (interior_subset hu))
    refine mem_biUnion hv ⟨subset_closure huV, ?_⟩
    intro hi
    have h₁ : ContDiff ℝ 2 singletonCoord := contDiff_euclidean.mpr fun _ ↦ contDiff_id
    exact hn ((((hsm V hv).2 ()).differentiableOn (by norm_num)).differentiableAt
      (mem_interior_iff_mem_nhds.mp hi) |>.comp u (h₁.differentiable (by norm_num) u))
  have hthin : interior (G '' E) = ∅ := by
    have hfin : (interior (G '' E)).Finite := by
      apply hbad.subset
      intro u hu
      refine ⟨hu, fun hs ↦ ?_⟩
      have hmem := (he u (interior_subset hu)).1
      have hv : HasDerivAt (G ∘ σ) 1 u := by
        apply (hasDerivAt_id' u).congr_of_eventuallyEq
        filter_upwards [mem_interior_iff_mem_nhds.mp hu] with t ht
        exact (he t ht).2.symm
      have hg' := (hc.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hmem.1)
      have h : (1 : ℝ) = ⟪gradient G (σ u), deriv σ u⟫ :=
        hv.unique (hg'.hasGradientAt.hasFDerivAt.comp_hasDerivAt u hs.hasDerivAt)
      rw [hmem.2, inner_zero_left] at h
      exact one_ne_zero h
    by_contra hne
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hne
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    rw [Real.ball_eq_Ioo] at hs
    exact (Set.Ioo_infinite (sub_lt_self x hr |>.trans (lt_add_of_pos_right x hr)))
      (hfin.subset hs)
  have hct : Continuous singletonCoord :=
    (show ContDiff ℝ 1 singletonCoord from contDiff_euclidean.mpr fun _ ↦ contDiff_id).continuous
  apply (Cover.line_frontier hA).subset
  intro t ht
  refine ⟨subset_closure (mem_image_of_mem _ ht), ?_⟩
  intro hi
  have hm : t ∈ interior (G '' E) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hct.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)] with w hw
    obtain ⟨u, hu, he'⟩ := hw
    exact (show u = w from congrArg (fun a : Point 1 ↦ a 0) he') ▸ hu
  rwa [hthin] at hm

#print axioms critical_values

end Observations.Clock

end DefinableGradient
