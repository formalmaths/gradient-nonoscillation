module

public import DefinableGradient.CapSignLoss

/-! # Interior contact on the full fiber and the common decision -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Downward
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "∂s" => deriv (fun r ↦ D.F (y,r)) s
local notation "Jσ" => jacobian (fun x ↦ D.σ (x,s)) y

/-- Lemma 5.13 (nri:cap:sign, eq:cap-contact).
Apply the chain rule to the graph on the interior section and use
its entry in Γ. -/
theorem contact (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hu : D.ratio y s ≤ 2 * D.b) {l : Point D.C.k → ℝ}
    (hl : ∀ z ∈ D.cap ∩ D.dirs y, ∂s * l z =
      D.rate y z - fderiv ℝ (fun x ↦ D.F (x, s)) y (D.L.Y (y, z)))
    {i : ℕ+} (hi : i ∈ D.I) (ha : D.α i y = s)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s)) :
    l z < fderiv ℝ (D.α i) y (D.L.Y (y,z)) ∧
    D.rate y z - fderiv ℝ (D.energyGraph i) y (D.L.Y (y,z)) =
      ∂s * (l z - fderiv ℝ (D.α i) y (D.L.Y (y,z))) ∧
    D.rate y z < fderiv ℝ (D.energyGraph i) y (D.L.Y (y,z)) := by
  have ho := (Square.domain D hy).1
  have hγ := ((Square.gamma_le D (y := y) (s := s) (v := D.L.Y (y,z))).mp le_rfl).2.2.2.2 i hi
  have hlt := (full_level D hy hs hu hl hz hf).1.trans_le
    ((neg_le_neg hγ).trans (neg_abs_le _))
  have hd := (((D.sections i hi).1.contDiffAt (D.base.2.1.mem_nhds ho)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hF : DifferentiableAt ℝ D.F (y,D.α i y) := by
    rw [ha]
    exact (D.regular.1.contDiffAt ((D.base.2.1.prod isOpen_Ioo).mem_nhds
      ⟨ho,hs⟩)).differentiableAt (by norm_num)
  have he : fderiv ℝ (D.energyGraph i) y (D.L.Y (y,z)) =
      fderiv ℝ D.F (y,D.α i y) (D.L.Y (y,z),fderiv ℝ (D.α i) y (D.L.Y (y,z))) :=
    DFunLike.congr_fun (hF.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hd)).fderiv _
  rw [ha,split D hy hs] at he
  have h₀ := mul_neg_of_pos_of_neg (slope D hy hs).1 (sub_neg.mpr hlt)
  refine ⟨hlt,?_,?_⟩
  · rw [he,mul_sub,hl z hz]
    ring
  · linarith only [he,h₀,hl z hz]

/-- Lemma 5.13 (nri:cap:sign, eq:cap-section-test).
Every direction of the fiber satisfies the strict test. The common
decision and membership of y force the entire retained set into Xᵢ. -/
theorem decided (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hu : D.ratio y s ≤ 2 * D.b) {l : Point D.C.k → ℝ}
    (hl : ∀ z ∈ D.cap ∩ D.dirs y, ∂s * l z =
      D.rate y z - fderiv ℝ (fun x ↦ D.F (x, s)) y (D.L.Y (y, z)))
    {i : ℕ+} (hi : i ∈ D.I) (ha : D.α i y = s) : D.W ⊆ D.X i := by
  have hx : y ∈ D.X i := by
    refine ⟨(Square.domain D hy).1,?_⟩
    rintro z ⟨hz,hf⟩
    rw [Sections.energyGraph,ha] at hf
    exact (contact D hy hs hu hl hi ha hz hf).2.2
  have ht : D.X i ∈ D.tests := Or.inl ⟨i,hi,rfl⟩
  rcases D.restriction.2.2.2 _ ht with h|h
  · exact h
  · exact False.elim ((Set.ne_empty_iff_nonempty.mpr
      (show (D.W ∩ D.X i).Nonempty from
        ⟨y,D.regularity.1 (D.regularity.2.2.2.1 hy),hx⟩)) h)

#print axioms contact
#print axioms decided

end DefinableGradient.Bands.Downward
