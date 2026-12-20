module

public import DefinableGradient.CapObserveSmall

/-! # Small derivatives on the common open intersection -/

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

variable {V : Set (Point (B.C.m + 1))} {n : ℕ+}
    {j : Point (B.C.m + 1) → Point n} {ζ : ℝ}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-small-j). Take the finite
intersection of the E_i and restrict the very same observation. -/
theorem small_observation (hv : V ∈ B.C.polarFamily) (ho : IsOpen V)
    (hj : Packet (m := ℓ) (p := n) B.C.S V j) (hz : 0 < ζ) :
    ∃ U ∈ B.C.polarFamily, IsOpen U ∧ U ⊆ V ∧ Packet (m := ℓ) (p := n) B.C.S U j ∧
      ∀ y ∈ U, ∀ i, B.L.a y * ‖fderiv ℝ (fun b ↦ j b i) y‖ ≤ ζ := by
  let E := fun i ↦ {y ∈ V | B.L.a y * ‖fderiv ℝ (fun b ↦ j b i) y‖ < ζ}
  let D := fun s : Finset (Fin n) ↦ {y ∈ V | ∀ i ∈ s, y ∈ E i}
  have hT := (polar_tests_original B.C).1
  have h (s) : D s ∈ B.C.polarFamily ∧ IsOpen (D s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : D ∅ = V := by ext; simp [D]
      rw [he]
      exact ⟨hv,ho⟩
    | @insert i s _ ih =>
      have he : D (insert i s) = D s ∩ E i := by
        ext y
        simp only [D,mem_ofPred_eq,Finset.forall_mem_insert,mem_inter_iff]
        exact ⟨fun h ↦ ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h ↦ ⟨h.1.1,h.2,h.1.2⟩⟩
      rw [he]
      obtain ⟨hi,hio⟩ := small_entry B (n := n) hv ho hj hz i
      exact ⟨hT.inter_mem ih.1 hi,ih.2.inter hio⟩
  obtain ⟨hu,huo⟩ := h Finset.univ
  have hs : D Finset.univ ⊆ V := fun _ h ↦ h.1
  exact ⟨_,hu,huo,hs,⟨hj.1.subset (image_mono hs),hj.2.1.mono hs,
    B.C.S.defMap_subset (Nat.succ_pos _) n.pos hj.2.2 (hT.members _ hu).2 hs⟩,
    fun _ hy i ↦ (hy.2 i (Finset.mem_univ _)).2.le⟩

/-- Lemma 5.8 (lem:cap-controls, eq:cap-lifted). Combine the small
operator norm and the given lift bound on the same coordinate. -/
theorem lifted {y : Point μ} (hy : y ∈ B.C.polarDomain) {v : Point μ} {x l : ℝ}
    (hl : 0 ≤ l) (hs : ∀ i, B.L.a y * ‖fderiv ℝ (fun b ↦ j b i) y‖ ≤ ζ)
    (hx : ∃ i, x ≤ |fderiv ℝ (fun z ↦ j z i) y v|)
    (hj : ∀ i, B.L.a y * |fderiv ℝ (fun z ↦ j z i) y v| ≤
      16 * Real.sqrt (B.C.m + 1 : ℝ) * l) :
    B.L.a y * x ≤ min (ζ * ‖v‖) (B.K₁ * l) := by
  obtain ⟨i,hi⟩ := hx
  have ha := (Polar.Comparison.radius_data B.C B.L).2.1 y hy
  refine (mul_le_mul_of_nonneg_left hi ha.le).trans (le_min ?_ ((hj i).trans ?_))
  · rw [← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((fderiv ℝ (fun z ↦ j z i) y).le_opNorm v) ha.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _))
  · unfold Sections.K₁
    gcongr
    norm_num

#print axioms small_observation
#print axioms lifted

end DefinableGradient.Bands.Control
