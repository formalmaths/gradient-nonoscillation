module

public import DefinableGradient.ComparisonOriginal
public import DefinableGradient.ReturnExclusionFieldConstants

/-! # Locating the matrix and weight observations in the lift list -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Connection

variable (C : Excursions.Data)
local notation "μ" => (C.m + 1)
local notation "d₀" => (dim C.m C.k : ℕ)

/-- Proposition 6.8 (prop:return, eq:return-input and eq:return-connection).
The matrix block begins immediately after the identity block. Choose
the columns of DP in the flattened frame, and the weighted coordinates
in the next block. -/
theorem list_entries {q : ℕ+} {j : Point μ → Point q} {a : Point C.m → ℝ}
    {Y : Set (Point μ)} {f : Point μ → Point (Lift.length C q + 1)}
    (hlist : ∀ y ∈ Y, f y = Lift.list C j a y) :
    ∃ (σ : Fin d₀ → Fin C.m → Fin (Lift.length C q + 1))
      (τ : Fin μ → Fin (Lift.length C q + 1)), ∀ y ∈ Y, ∀ i l r,
      f y (σ i l) = jacobian C.P (Lift.base y) i l ∧
      f y (τ r) = (‖y‖ ^ ((C.β : ℝ) - 1) • y : Point μ) r := by
  let σ := fun (i : Fin d₀) (l : Fin C.m) ↦
    ((((finProdFinEquiv (i, l.castAdd C.k.val)).natAdd μ).castAdd μ).castAdd q.val).castAdd 1
  let τ := fun (r : Fin μ) ↦ ((r.natAdd (μ + d₀ * d₀)).castAdd q.val).castAdd 1
  refine ⟨σ, τ, ?_⟩
  intro y hy i l r
  rw [hlist y hy]
  let K := Lift.frame C (Lift.base y)
  let w := (‖y‖ ^ ((C.β : ℝ) - 1)) • y
  let x := concatenate y (flatten K)
  let z := concatenate x w
  let u := concatenate z (j y)
  let h := Lift.last y / Real.sqrt ((Lift.last y)^2 + (a (Lift.base y))^2)
  have hz (t : Fin (μ + d₀ * d₀ + μ)) :
      Lift.list C j a y ((t.castAdd q.val).castAdd 1) = z t :=
    (congrArg (fun b ↦ b (t.castAdd q.val)) (fstCoord_concat u (singletonCoord h))).trans
      (congrArg (fun b ↦ b t) (fstCoord_concat z (j y)))
  let k : Fin (d₀ * d₀) := finProdFinEquiv (i, l.castAdd C.k.val)
  constructor
  · calc
      _ = z ((k.natAdd μ).castAdd μ) := hz _
      _ = x (k.natAdd μ) := congrArg (fun b ↦ b (k.natAdd μ)) (fstCoord_concat x w)
      _ = flatten K k := congrArg (fun b ↦ b k) (last_concat y (flatten K))
      _ = K i (l.castAdd C.k.val) := by
        simp only [flatten, k, Equiv.symm_apply_apply]
      _ = jacobian C.P (Lift.base y) i l := Fin.append_left _ _ _
  · exact (hz (r.natAdd (μ + d₀ * d₀))).trans
      (congrArg (fun b ↦ b r) (last_concat x w))

/-- Proposition 6.8 (prop:return, eq:exterior-chart and eq:return-connection).
Supply the sharper metric bound M to Lemma 4.12. The restricted base
avoids zero by the positive base dimension. -/
theorem metric {W : Set (Point C.m)} (hm : 1 ≤ C.m) (hW : W ∈ C.baseFamily)
    {M : ℝ} (hM : C.H ≤ M) (hb : ∀ x ∈ W, ‖C.M (C.P x)‖ ≤ M) :
    ∀ x ∈ W, max ‖fderiv ℝ C.P x‖ (max ‖C.M (C.P x)‖ ‖(C.g x)⁻¹‖) ≤ M ∧
      ‖fderiv ℝ (C.M ∘ C.P) x‖ ≤ M * ‖x‖ ^ ((C.β : ℝ) - 1) := by
  intro x hx
  have hu := hW.1 hx
  have hd : 0 < C.δ x := (C.distance x hu).1.1
  have hn : 0 ≤ C.δ x * (‖iteratedFDeriv ℝ 2 C.P x‖ + ‖fderiv ℝ C.N x‖) := by positivity
  have he := (C.chartBound x hu).trans hM
  have hx' : x ∉ ({0} : Set (Point C.m)) := fun h ↦
    C.originAvoidance hm ((mem_singleton_iff.mp h) ▸ hu)
  refine ⟨max_le ?_ (max_le (hb x hx) ?_), (C.metricBound x ⟨hu, hx'⟩).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))⟩
  · linarith only [he, hn, norm_nonneg (C.g x), norm_nonneg (C.g x)⁻¹, norm_nonneg (C.N x)]
  · linarith only [he, hn, norm_nonneg (C.g x), norm_nonneg (C.N x), norm_nonneg (fderiv ℝ C.P x)]

#print axioms list_entries
#print axioms metric

end DefinableGradient.Polar.Exclusion.Connection
