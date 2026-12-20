module

public import DefinableGradient.PolarOrderComparison
public import DefinableGradient.ThresholdOriginal

/-! # From the band labels to a time derivative at contact -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

open Levels
variable {E : Set (Point (C.m + 1))} {θ : Point (C.m + 1) × ℝ → ℝ} {u : ℝ}

/-- Theorem 4.8 (nri:polar, eq:polar-labels). Fix an interior
band coordinate to obtain a definable C¹ threshold on all of E. -/
theorem threshold (hE : E ∈ family C) (hθ : ContDiffOn ℝ 2 θ (E ×ˢ Ioo 0 1))
    (hd : Cap.DefGraph C.S (E ×ˢ Ioo 0 1) (singletonCoord ∘ θ)) (hu : u ∈ Ioo 0 1) :
    ContDiffOn ℝ 1 (fun y ↦ θ (y, u)) E ∧ C.S.DefScalar E (fun y ↦ θ (y, u)) := by
  let b := fun y : Point (C.m + 1) ↦ (y, u)
  have hm : MapsTo b E (E ×ˢ Ioo 0 1) := fun _ hy ↦ ⟨hy,hu⟩
  have hb : C.S.DefMap E (Cap.pair ∘ b) := by
    apply map_of_test
    exact ((first _ _).mem (Nat.succ_pos _) (Nat.succ_pos _) hE.1.2.1).conj
      ((second _ _).eq ((first _ _).cat (fun _ ↦ Formula.const u)) C.S)
  refine ⟨(hθ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
    (contDiffOn_id.prodMk contDiffOn_const) hm,?_⟩
  have h := RankAux.compose_def (Nat.succ_pos _) hb (EnergyBands.graph_iff.mp hd)
    (fun _ hy ↦ mem_image_of_mem Cap.pair (hm hy))
  simpa only [Function.comp_def,Choice.read_pair,DefScalar,b] using h

/-- Theorem 4.8 (nri:polar, eq:polar-derivative and eq:polar-barrier).
Identify the actual derivative at b with the contact expression of 3.30. -/
theorem contact_derivative (ho : IsOpen E) (hθ : ContDiffOn ℝ 1 (fun y ↦ θ (y, u)) E)
    (ht : t ∈ times C E) :
    deriv (fun b ↦ C.energy b - θ (C.Q b,u)) t =
      contact (comparison C L) θ (C.Q t,C.ω t) u := by
  have hd := (derivative C L ho hθ ht).deriv
  have he := Comparison.path_derivative C L ht.1
  have hq : deriv C.Q t = L.Y (C.Q t,C.ω t) := congrArg Prod.fst he
  rw [he,hq] at hd
  exact hd

#print axioms threshold
#print axioms contact_derivative

end DefinableGradient.Polar.ExteriorOrder
