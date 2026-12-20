module

public import DefinableGradient.CoverNormal
public import DefinableGradient.CoverVerticalTests
public import DefinableGradient.BlockRotateRank
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Positivity

/-! # Definable choice of local axes on a smooth graph -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open OMinimal

/-- Lemma 2.37 (pre:cover). A germ estimate on the base yields the
same estimate in the ambient topology on the rotated graph. -/
theorem axis_ambient {m : ℕ} {V : Set (Point m)} {f : Point m → ℝ}
    (x : Point m) (i : Fin (m + 1)) {K : ℝ}
    (h : ∀ᶠ y in 𝓝 x,
      let z := concatenate x (singletonCoord (f x))
      let w := concatenate y (singletonCoord (f y))
      ‖w - z‖ ≤ K * ‖fstCoord m 1 (axisSwap i (w - z))‖) :
    LocalVertical (axisSwap i '' ((fun u ↦ concatenate u (singletonCoord (f u))) '' V)) K
      (axisSwap i (concatenate x (singletonCoord (f x)))) := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  unfold LocalVertical Filter.Eventually
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨r,hr,?_⟩
  rintro _ ⟨hball,_,⟨y,_,rfl⟩,rfl⟩
  rw [Metric.mem_ball,dist_eq_norm,← map_sub,(axisSwap i).norm_map] at hball
  have hxy : dist y x < r := by
    rw [dist_eq_norm]
    rw [Fourth.cat_sub] at hball
    exact (Fourth.norm_first _ _).trans_lt hball
  simp only [mem_ofPred_eq,← map_sub,(axisSwap i).norm_map]
  exact hb hxy

/-- Lemma 2.37 (pre:cover). The rotated loci of valid local projections
are definable, have a common inverse estimate at each of their points,
and account for every point of the original graph. -/
theorem local_axes {S : OMinimal} {m : ℕ} {V : Set (Point m)} (hv : IsOpen V)
    {f : Point m → ℝ} (hf : S.DefScalar V f) (hc : ContDiffOn ℝ 1 f V) :
    let G := (fun x ↦ concatenate x (singletonCoord (f x))) '' V
    ∃ (A : Fin (m + 1) → Set (Point (m + 1))) (K : ℝ), 0 ≤ K ∧
      (∀ i, S.DefSet (A i) ∧ ∀ z ∈ A i, LocalVertical (A i) K z) ∧
      ∀ z ∈ G, ∃ i, axisSwap i z ∈ A i := by
  intro G
  let D := fun i : Fin (m + 1) ↦ axisSwap i '' G
  let K := 2 * ((m : ℝ) + 1)
  let A := fun i ↦ {z ∈ D i | LocalVertical (D i) K z}
  have hk : 0 ≤ K := by unfold K; positivity
  have hg : S.DefSet G := hf
  refine ⟨A,K,hk,?_,?_⟩
  · intro i
    refine ⟨local_vertical_def (rotate_defSet hg (axisSwap i)) hk,?_⟩
    intro z hz
    have hs : A i ⊆ D i := fun _ h ↦ h.1
    exact Filter.Eventually.filter_mono (nhdsWithin_mono z hs) hz.2
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := local_axis ((hc.differentiableOn one_ne_zero).differentiableAt
      (hv.mem_nhds hx))
    exact ⟨i,mem_image_of_mem _ (mem_image_of_mem _ hx),axis_ambient x i hi⟩

#print axioms axis_ambient
#print axioms local_axes

end DefinableGradient.Cover
