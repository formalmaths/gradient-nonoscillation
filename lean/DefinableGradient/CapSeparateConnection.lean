module

public import DefinableGradient.CapSeparateChristoffel

/-! # The Christoffel correction and horizontal derivatives -/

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
Apply the inverse metric to the Koszul coefficients. -/
theorem connection_data (i j k : Fin m₀) :
    ContinuousOn (fun y ↦ Γ₀ y (E₀ i) (E₀ j) k) D.O ∧
    D.C.S.DefScalar D.O (fun y ↦ Γ₀ y (E₀ i) (E₀ j) k) := by
  let d := fun x ↦ fderiv ℝ G₀ x
  let a := fun l x ↦ (toEuclideanLin (d x (E₀ i)) (E₀ j) l +
      toEuclideanLin (d x (E₀ j)) (E₀ i) l -
      ⟪E₀ i,toEuclideanLin (d x (E₀ l)) (E₀ j)⟫) / 2
  let f := fun l x ↦ (G₀ x)⁻¹ k l * a l x
  have h (l) : ContinuousOn (f l) D.O ∧ D.C.S.DefScalar D.O (f l) := by
    obtain ⟨hc,hd⟩ := entry_data D (metric_data D).2 k l
    obtain ⟨hc',hd'⟩ := christoffel_entry D i j l
    exact ⟨hc.continuousOn.mul hc',mul_def hd hd'⟩
  exact ⟨continuousOn_finsetSum (f := f) Finset.univ (fun l _ ↦ (h l).1),
    sum_coeff (f := f) (fun l ↦ (h l).2)⟩

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
Pull a base coefficient back along the first projection of the full cylinder. -/
theorem cylinder_coeff {f : Point m₀ → ℝ} (hf : D.C.S.DefScalar D.O f) :
    D.C.S.DefScalar U₀ (fun x ↦ f (readPair x).1) := by
  have hd := D.C.S.domain (graph_iff.mp D.regular.2.1)
  have hm := Nat.succ_pos D.C.m
  have hn := Nat.succ_pos m₀
  apply scalar_of_test
  apply iff_test (((first (m₀+1) 1).mem (Nat.succ_pos _) hn hd).conj
    (scalar hf (Nat.succ_pos _) hm ((first m₀ 1).lift 1) (second (m₀+1) 1 0)))
  intro x
  apply and_congr_right
  intro hx
  have hp : (readPair (fstCoord (m₀+1) 1 x)).1 ∈ D.O := by
    obtain ⟨z,hz,he⟩ := hx
    rw [← he,read_pair]
    exact hz.1
  exact and_iff_right hp

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
The horizontal partial derivative is C¹ and definable jointly. -/
theorem horizontal (v : Point m₀) :
    let f := fun z : Point m₀ × ℝ ↦ fderiv ℝ (fun y ↦ D.F (y,z.2)) z.1 v
    ContDiffOn ℝ 1 f J₀ ∧ Cap.DefGraph D.C.S J₀ (singletonCoord ∘ f) := by
  intro f
  have ho : IsOpen J₀ := D.base.2.1.prod isOpen_Ioo
  have he : EqOn f (fun z ↦ fderiv ℝ D.F z (v,0)) J₀ := fun _ hz ↦
    (at_fixed ((D.regular.1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)) v).symm
  have hc : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ D.F z (v,0)) J₀ :=
    (D.regular.1.fderiv_of_isOpen ho
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
  exact ⟨hc.congr he,graph_congr
    (partial_def ho (D.regular.1.of_le (by norm_num)) D.regular.2.1 (v,0)) he⟩

#print axioms connection_data
#print axioms cylinder_coeff
#print axioms horizontal

end DefinableGradient.Bands.Separation
