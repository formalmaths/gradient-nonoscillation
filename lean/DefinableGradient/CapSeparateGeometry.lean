module

public import DefinableGradient.CapSeparateMixedMu
public import DefinableGradient.CapDetectOriginal

/-! # Metric coefficients in the two-exit argument -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar Levels Choice EnergyBands FrameCalc FrameSmooth WithLp Barrier.NoReturn
variable (D : HessianData)
local notation "m₀" => D.C.m + 1
local notation "J₀" => (Set.prod D.O (Ioo (0 : ℝ) D.radius))
local notation "U₀" => (Cap.pair '' J₀)
local notation "G₀" => D.L.gbar
local notation "B₀" => (fun z : Point m₀ × ℝ ↦ D.tensor (Prod.fst z) (Prod.snd z))
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z,r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z,r))) (Prod.snd z))
local notation "μ₀" => (fun z : Point m₀ × ℝ ↦ D.mixed (Prod.fst z) (Prod.snd z))
local notation "E₀" => (fun i : Fin m₀ ↦ (EuclideanSpace.single i (1 : ℝ) : Point m₀))
local notation "Γ₀" => Lift.correction D.L.gbar

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
Subtraction of definable scalar coefficients on their common domain. -/
theorem sub_def {n : ℕ} {S : OMinimal} {A : Set (Point n)} {f g : Point n → ℝ}
    (hf : S.DefScalar A f) (hg : S.DefScalar A g) :
    S.DefScalar A (fun z ↦ f z - g z) :=
  Barrier.NoReturn.combine hf hg (fun a b t ↦ t = a - b)
    (fun a b t ↦ t.eq (a.sub b) S) (fun _ _ _ ↦ Iff.rfl)

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
Definability of the coordinate sums in matrix and covector actions. -/
theorem sum_coeff {n q : ℕ} {S : OMinimal} {A : Set (Point n)} {f : Fin (q + 1) → Point n → ℝ}
    (hf : ∀ i, S.DefScalar A (f i)) : S.DefScalar A (fun z ↦ ∑ i, f i z) := by
  suffices h : ∀ s : Finset (Fin (q + 1)), S.DefScalar A (fun z ↦ ∑ i ∈ s, f i z) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Barrier.NoReturn.const_def (hf 0) 0
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact sum_def (hf i) ih

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
Restrict the metric to O. Positive definiteness gives its definable,
continuous inverse, also on the entire O. -/
theorem metric_data :
    (ContDiffOn ℝ 2 G₀ D.O ∧ MDef D.C.S D.O G₀) ∧
    (ContDiffOn ℝ 2 (fun x ↦ (G₀ x)⁻¹) D.O ∧ MDef D.C.S D.O (fun x ↦ (G₀ x)⁻¹)) := by
  have hm := Nat.succ_pos D.C.m
  have hO := ((polar_tests_original D.C).1.members _ D.base.1).2
  have hi : D.O ⊆ D.C.polarDomain := fun _ h ↦ (D.base.2.2 h).1
  have ht := (Comparison.metric_smooth D.C D.L).mono hi
  have hd : MDef D.C.S D.O G₀ := D.C.S.defMap_subset hm (Nat.mul_pos hm hm)
    (Comparison.metric_def D.C D.L) hO hi
  have hp := fun x hx ↦ ((Comparison.metric_bounds D.C D.L).1 x (hi hx)).2
  exact ⟨⟨ht,hd⟩,((contDiffOn_infty.mp (inverse_matrix_smooth m₀) 2).comp ht hp),
    hd.inv hm hm (fun x hx ↦ (hp x hx).det_pos.ne')⟩

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
The entries of a matrix field are linear projections of its flattened array. -/
theorem entry_data {A : Point m₀ → Mat m₀} (h : ContDiffOn ℝ 2 A D.O ∧ MDef D.C.S D.O A)
    (i j : Fin m₀) :
    ContDiffOn ℝ 2 (fun y ↦ A y i j) D.O ∧ D.C.S.DefScalar D.O (fun y ↦ A y i j) := by
  have hm := Nat.succ_pos D.C.m
  let k := finProdFinEquiv (i,j)
  let L := (EuclideanSpace.proj k : Point (m₀ * m₀) →L[ℝ] ℝ).comp (pack m₀ m₀)
  have he : L ∘ A = fun y ↦ A y i j := by
    funext y
    change flatten (A y) (finProdFinEquiv (i,j)) = _
    simp only [flatten,Equiv.symm_apply_apply]
  rw [← he]
  exact ⟨L.contDiff.comp_contDiffOn h.1,RankAux.coord_def hm (Nat.mul_pos hm hm) h.2 k⟩

#print axioms sub_def
#print axioms sum_coeff
#print axioms metric_data
#print axioms entry_data

end DefinableGradient.Bands.Separation
