module

public import DefinableGradient.Observations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Absolute continuity and derivative signs on a convex time piece -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Pieces
open Blocks

variable {n q : ℕ} {I K : Set ℝ} {V : Set (Point n)}
    {x : ℝ → Point n} {g : ℝ → Point q} {k : Point n → Point q}
    {Y : Point n → Point n} {α : ℝ → ℝ} {σ : Fin q → ℝ}

/-- Lemma 8.4 (lem:obs-pieces, before eq:obs-sign).
On any closed time subinterval the image is compact. The smooth
extension is locally Lipschitz there and thus Lipschitz on that image. -/
theorem locAC (hx : LocAC x I) (hs : K ⊆ I) (hK : Convex ℝ K)
    (ho : IsOpen V) (hc : ContDiffOn ℝ 1 k V) (hm : MapsTo x K V)
    (he : EqOn g (k ∘ x) K) : LocAC g K := by
  intro a ha b hb hab
  have hu : uIcc a b ⊆ K := by
    rw [uIcc_of_le hab]
    exact (convex_iff_ordConnected.mp hK).out ha hb
  have hu' := hx a (hs ha) b (hs hb) hab
  have hl : LocallyLipschitzOn (x '' uIcc a b) k := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨C, T, hT, hL⟩ := (hc.contDiffAt (ho.mem_nhds (hm (hu ht)))).exists_lipschitzOnWith
    exact ⟨C, T, mem_nhdsWithin_of_mem_nhds hT, hL⟩
  obtain ⟨C, hC⟩ := hl.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hu'.continuousOn)
  exact (hC.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hu').congr
    (he.symm.mono hu)

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-sign).
The signed derivative is the nonnegative clock multiplied by the
signed field derivative, at almost every interior time of K. -/
theorem sign (ho : IsOpen V) (hc : ContDiffOn ℝ 1 k V) (hm : MapsTo x K V)
    (he : EqOn g (k ∘ x) K) (ha : ∀ t ∈ K, 0 ≤ α t)
    (hx : ∀ᵐ t : ℝ, t ∈ interior K → HasDerivAt x (α t • Y (x t)) t)
    (hσ : ∀ t ∈ K, ∀ i, 0 ≤ σ i * fderiv ℝ k (x t) (Y (x t)) i) :
    ∀ i, ∀ᵐ t : ℝ, t ∈ interior K →
      σ i * deriv (fun s ↦ g s i) t =
        α t * (σ i * fderiv ℝ k (x t) (Y (x t)) i) ∧
      0 ≤ deriv (fun s ↦ σ i * g s i) t := by
  intro i
  filter_upwards [hx] with t ht
  intro hit
  have hK := interior_subset hit
  have hd := (hc.contDiffAt (ho.mem_nhds (hm hK))).differentiableAt one_ne_zero
  have hh : HasDerivAt g (fderiv ℝ k (x t) (α t • Y (x t))) t :=
    (hd.hasFDerivAt.comp_hasDerivAt t (ht hit)).congr_of_eventuallyEq
      (eventually_of_mem (mem_interior_iff_mem_nhds.mp hit) fun _ hn ↦ he hn)
  let π : Point q →L[ℝ] ℝ := EuclideanSpace.proj i
  have hg : HasDerivAt (fun s ↦ g s i) (α t * fderiv ℝ k (x t) (Y (x t)) i) t := by
    rw [map_smul] at hh
    exact π.hasFDerivAt.comp_hasDerivAt t hh
  have heq : σ i * deriv (fun s ↦ g s i) t =
      α t * (σ i * fderiv ℝ k (x t) (Y (x t)) i) := by rw [hg.deriv]; ring
  refine ⟨heq, ?_⟩
  rw [(hg.const_mul (σ i)).deriv, mul_left_comm]
  exact mul_nonneg (ha t hK) (hσ t hK i)

/-- Lemma 8.4 (lem:obs-pieces, it:signs).
The fundamental theorem of calculus for absolutely continuous functions
on [a,b] integrates the derivative signs on the open interval. -/
theorem integrate (hK : Convex ℝ K) (hg : LocAC g K)
    (hs : ∀ i, σ i = -1 ∨ σ i = 1)
    (hd : ∀ i, ∀ᵐ t : ℝ, t ∈ interior K → 0 ≤ deriv (fun s ↦ σ i * g s i) t) :
    SignedMonotone g K := by
  refine ⟨σ, hs, ?_⟩
  intro i a ha b hb hab
  let f := fun t ↦ σ i * g t i
  let π : Point q →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc : AbsolutelyContinuousOnInterval f a b :=
    (π.lipschitzWith.comp_absolutelyContinuousOnInterval (hg a ha b hb hab)).const_mul (σ i)
  have hsub : Ioo a b ⊆ interior K :=
    interior_maximal (Ioo_subset_Icc_self.trans ((convex_iff_ordConnected.mp hK).out ha hb))
      isOpen_Ioo
  have h : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hd i] with t ht
    exact fun hx ↦ ht (hsub hx)
  have hi := intervalIntegral.integral_nonneg_of_ae_restrict hab h
  rw [hc.integral_deriv_eq_sub] at hi
  exact sub_nonneg.mp hi

#print axioms locAC
#print axioms sign
#print axioms integrate

end DefinableGradient.Observations.Pieces
