module

public import DefinableGradient.CapObserveFrame

/-! # Endpoint directions and scalar section coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

variable {V : Set (Point (B.C.m + 1))} {q : ℕ+} {f : Point (B.C.m + 1) → Point q}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations). Append the
two endpoint directions in increasing label order. -/
theorem end_blocks (hv : V ∈ B.C.polarFamily) (ho : IsOpen V) (hs : V ⊆ B.O)
    (hf : Bornology.IsBounded (f '' V) ∧ B.C.S.DefMap V f ∧ ContDiffOn ℝ 1 f V) :
    ∃ (p : ℕ+) (g : Point μ → Point p), p.val = q.val + 2 * κ ∧
      (Bornology.IsBounded (g '' V) ∧ B.C.S.DefMap V g ∧ ContDiffOn ℝ 1 g V) ∧
      ∀ y ∈ V, ∀ v, ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ g y v‖ ∧
        ∀ t ∈ ({0, B.radius} : Set ℝ), ‖fderiv ℝ (B.σEnd t) y v‖ ≤ ‖fderiv ℝ g y v‖ := by
  have ht (t) (h : t ∈ ({0, B.radius} : Set ℝ)) :
      Bornology.IsBounded (B.σEnd t '' V) ∧ B.C.S.DefMap V (B.σEnd t) ∧
        ContDiffOn ℝ 1 (B.σEnd t) V := by
    obtain ⟨_,_,hc,hd,hm,_⟩ := B.ends t h
    refine ⟨?_,B.C.S.defMap_subset (Nat.succ_pos _) B.C.k.pos hd
      ((polar_tests_original B.C).1.members _ hv).2 hs,(hc.mono hs).of_le (by norm_num)⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hm (hs hy)).1.le
  have h₀ := ht 0 (by simp)
  have h₁ := ht B.radius (by simp)
  have h₂ := concat_data (Nat.succ_pos _) h₀ h₁
  have h₃ := concat_data (Nat.succ_pos _) hf h₂
  refine ⟨⟨_,Nat.add_pos_left q.pos (κ + κ)⟩,_,?_,h₃,fun y hy v ↦ ?_⟩
  · change q.val + (κ + κ) = _
    rw [two_mul]
  have h (u : Point μ → Point κ) (hu : ContDiffOn ℝ 1 u V) :=
    (hu.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero
  have ha := DiskMetric.concat_derivative (h _ h₀.2.2) (h _ h₁.2.2) v
  have hb := DiskMetric.concat_derivative
    ((hf.2.2.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero)
    ((h₂.2.2.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero) v
  refine ⟨hb.1,?_⟩
  rintro t (rfl|ht')
  · exact ha.1.trans hb.2
  rw [mem_singleton_iff.mp ht']
  exact ha.2.trans hb.2

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations). Each interior
section as a single Euclidean coordinate, on the restricted base. -/
theorem alpha_data (hv : V ∈ B.C.polarFamily) (ho : IsOpen V) (hs : V ⊆ B.O)
    {i} (hi : i ∈ B.I) :
    let a := fun y ↦ singletonCoord (B.α i y)
    (Bornology.IsBounded (a '' V) ∧ B.C.S.DefMap V a ∧ ContDiffOn ℝ 1 a V) ∧
    ∀ y ∈ V, ∀ v, ‖fderiv ℝ a y v‖ = |fderiv ℝ (B.α i) y v| := by
  intro a
  obtain ⟨hc,hm,hd⟩ := B.sections i hi
  let R := Barrier.scalarIsometry
  refine ⟨⟨?_,B.C.S.defMap_subset (Nat.succ_pos _) one_pos hd
    ((polar_tests_original B.C).1.members _ hv).2 hs,
    R.toContinuousLinearMap.contDiff.comp_contDiffOn (hc.mono hs)⟩,?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨B.radius,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have h := hm (hs hy)
    exact (R.norm_map _).trans_le ((Real.norm_of_nonneg h.1.le).trans_le h.2.le)
  · intro y hy v
    have h := ((hc.mono hs).contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero
    have he := (R.toContinuousLinearMap.hasFDerivAt.comp y h.hasFDerivAt).fderiv
    rw [show fderiv ℝ a y = _ from he]
    exact (R.norm_map _).trans (Real.norm_eq_abs _)

#print axioms end_blocks
#print axioms alpha_data

end DefinableGradient.Bands.Control
