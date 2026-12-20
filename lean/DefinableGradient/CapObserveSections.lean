module

public import DefinableGradient.CapObserveEnds

/-! # Adding all the sections in the derivative maximum -/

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
finite family of interior sections. There may be no such sections. -/
theorem section_blocks (hv : V ∈ B.C.polarFamily) (ho : IsOpen V) (hs : V ⊆ B.O)
    (hf : Bornology.IsBounded (f '' V) ∧ B.C.S.DefMap V f ∧ ContDiffOn ℝ 1 f V) :
    ∃ (p : ℕ+) (g : Point μ → Point p), p.val = q.val + B.I.ncard ∧
      (Bornology.IsBounded (g '' V) ∧ B.C.S.DefMap V g ∧ ContDiffOn ℝ 1 g V) ∧
      ∀ y ∈ V, ∀ v, ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ g y v‖ ∧
        ∀ i ∈ B.I, |fderiv ℝ (B.α i) y v| ≤ ‖fderiv ℝ g y v‖ := by
  let : Fintype B.I := B.finite.fintype
  let e := (Fintype.equivFin B.I).symm
  let a := fun i y ↦ singletonCoord (B.α (e i) y)
  have ha (i) := alpha_data B hv ho hs (e i).property
  obtain ⟨p,g,hp,hg,he⟩ := append_blocks (p := q) (Nat.succ_pos _) ho hf
    (fun _ ↦ (1 : ℕ+)) a (fun i ↦ (ha i).1)
  refine ⟨p,g,?_,hg,fun y hy v ↦ ?_⟩
  · simpa only [PNat.val_ofNat,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_fin] using hp
  have hh := he y hy v
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hh]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have hj' := (ha j).2 y hy v
    rw [hj] at hj'
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hh]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    have hl : ‖fderiv ℝ (a j) y v‖ = |fderiv ℝ (B.α i) y v| := by
      unfold a
      rw [hj]
      exact hj'
    rw [← hl]
    exact Finset.single_le_sum (f := fun l ↦ ‖fderiv ℝ (a l) y v‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observed). The first five
blocks dominate the entire supremum defining Γ. -/
theorem gamma_blocks (hv : V ∈ B.C.polarFamily) (ho : IsOpen V) (hs : V ⊆ B.O)
    (hf : Bornology.IsBounded (f '' V) ∧ B.C.S.DefMap V f ∧ ContDiffOn ℝ 1 f V)
    (hh : ∀ y ∈ V, ∀ s ∈ Ioo 0 B.radius, ∀ v : Point μ,
      ‖fderiv ℝ B.C.N (fstCoord B.C.m 1 y) (fstCoord B.C.m 1 v)‖ ≤ ‖fderiv ℝ f y v‖ ∧
      ‖y‖ ^ ((B.C.β : ℝ)-1) * ‖v‖ ≤ ‖fderiv ℝ f y v‖ ∧
      ‖fderiv ℝ (fun b ↦ B.σ (b,s)) y v‖ ≤ ‖fderiv ℝ f y v‖) :
    ∃ (p : ℕ+) (g : Point μ → Point p), p.val = q.val + 2 * κ + B.I.ncard ∧
      (Bornology.IsBounded (g '' V) ∧ B.C.S.DefMap V g ∧ ContDiffOn ℝ 1 g V) ∧
      ∀ y ∈ V, ∀ s ∈ Ioo 0 B.radius, ∀ v, B.Γ y s v ≤ ‖fderiv ℝ g y v‖ := by
  obtain ⟨d,u,hd,hu,he⟩ := end_blocks B (q := q) hv ho hs hf
  obtain ⟨p,g,hp,hg,hj⟩ := section_blocks B (q := d) hv ho hs hu
  refine ⟨p,g,hp.trans (by rw [hd]),hg,fun y hy s ht v ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hh y hy s ht v
  obtain ⟨h₄,h₅⟩ := he y hy v
  obtain ⟨h₆,h₇⟩ := hj y hy v
  unfold Sections.Γ
  apply csSup_le
  · exact ⟨_,Or.inl (Or.inl (mem_insert _ _))⟩
  rintro b ((h|⟨t,ht,rfl⟩)|⟨i,hi,rfl⟩)
  · refine le_trans ?_ (h₄.trans h₆)
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
  · exact (h₅ t ht).trans h₆
  · exact h₇ i hi

#print axioms section_blocks
#print axioms gamma_blocks

end DefinableGradient.Bands.Control
