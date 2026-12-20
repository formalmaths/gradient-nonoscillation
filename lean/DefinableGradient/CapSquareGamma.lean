module

public import DefinableGradient.CapTestOriginal
public import DefinableGradient.CapBounds

/-! # The triangle inequality for the derivative maximum -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Square
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s S : ℝ}
  {z w : Point D.C.k} {v : Point (D.C.m + 1)}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val

/-- Lemma 5.12 (lem:cap-square, eq:cap-derivatives). The maximum
is bounded iff all its entries are bounded, also when I is empty. -/
theorem gamma_le {c : ℝ} :
    D.Γ y s v ≤ c ↔
      ‖fderiv ℝ D.C.N (fstCoord D.C.m 1 y) (fstCoord D.C.m 1 v)‖ ≤ c ∧
      ‖y‖ ^ ((D.C.β : ℝ)-1) * ‖v‖ ≤ c ∧
      ‖fderiv ℝ (fun b ↦ D.σ (b,s)) y v‖ ≤ c ∧
      (∀ r ∈ ({0,D.radius} : Set ℝ), ‖fderiv ℝ (D.σEnd r) y v‖ ≤ c) ∧
      ∀ i ∈ D.I, |fderiv ℝ (D.α i) y v| ≤ c := by
  unfold Sections.Γ
  rw [csSup_le_iff]
  · simp only [mem_union,mem_image,mem_insert_iff,mem_singleton_iff,or_imp,forall_and,
      forall_exists_index,and_imp]
    aesop
  · apply Set.Finite.bddAbove
    exact ((((finite_singleton _).insert _).insert _).union
      (((finite_singleton _).insert _).image _)).union (D.finite.image _)
  · exact ⟨_,Or.inl (Or.inl (mem_insert _ _))⟩

/-- Lemma 5.12 (lem:cap-square, eq:cap-absorb). Triangle inequality
for Γ by linearity of the derivatives. -/
theorem gamma_add (y : Point μ) (s : ℝ) (u v : Point μ) :
    D.Γ y s (u + v) ≤ D.Γ y s u + D.Γ y s v := by
  obtain ⟨a,b,c,d,e⟩ := (gamma_le D (y := y) (s := s) (v := u)).mp le_rfl
  obtain ⟨f,g,h,i,j⟩ := (gamma_le D (y := y) (s := s) (v := v)).mp le_rfl
  apply (gamma_le D).mpr
  have hpr : fstCoord D.C.m 1 (u + v) = fstCoord D.C.m 1 u + fstCoord D.C.m 1 v := rfl
  refine ⟨?_,?_,?_,fun r hr ↦ ?_,fun l hl ↦ ?_⟩
  · rw [hpr,map_add]
    exact (norm_add_le _ _).trans (add_le_add a f)
  · exact (mul_le_mul_of_nonneg_left (norm_add_le u v) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add b g)
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add c h)
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (d r hr) (i r hr))
  · rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (e l hl) (j l hl))

#print axioms gamma_le
#print axioms gamma_add

end DefinableGradient.Bands.Square
