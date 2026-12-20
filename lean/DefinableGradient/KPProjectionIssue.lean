module

public import DefinableGradient.KPCells

/-! # The full inverse images in KP Lemma 1.16(2), p. 150

This checks the literal projection formula in the external argument cited
at Lemma 2.37. It concerns the auxiliary formula only. No assertion about
the validity of KP Proposition 1.4 follows from this obstruction.
-/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {n : ℕ} {ι : Type*}

/-- Lemma 2.37 (pre:cover), external KP Lemma 1.16(2), p. 150.
A union of full inverse images contains the entire fiber over each
of its projected points. -/
theorem mem_cylinder_union {D : ι → Set (Point n)} {J : Set ι}
    {x y : Point (n + 1)} (hx : x ∈ ⋃ i ∈ J, fstCoord n 1 ⁻¹' D i)
    (he : fstCoord n 1 x = fstCoord n 1 y) :
    y ∈ ⋃ i ∈ J, fstCoord n 1 ⁻¹' D i := by
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
  change fstCoord n 1 y ∈ D i
  rw [← he]
  exact h

/-- Lemma 2.37 (pre:cover), external KP Lemma 1.16(2), p. 150.
For a singleton, changing just the final coordinate contradicts the
printed inverse-image equality. The index set can even be infinite. -/
theorem singleton_no_cylinders (x : Point (n + 1)) (J : Set ι) (D : ι → Set (Point n)) :
    ({x} : Set (Point (n + 1))) ≠ ⋃ i ∈ J, fstCoord n 1 ⁻¹' D i := by
  intro h
  let t := last n 1 x 0
  let y := concatenate (fstCoord n 1 x) (singletonCoord (t + 1))
  have hxy : fstCoord n 1 x = fstCoord n 1 y := (fstCoord_concat _ _).symm
  have hx : x ∈ ⋃ i ∈ J, fstCoord n 1 ⁻¹' D i := h ▸ mem_singleton x
  have hy : y ∈ ({x} : Set (Point (n + 1))) := by
    rw [h]
    exact mem_cylinder_union hx hxy
  have hz := congrArg (fun z ↦ last n 1 z 0) (mem_singleton_iff.mp hy)
  dsimp only [y] at hz
  rw [last_concat] at hz
  exact (ne_of_gt (lt_add_one t)) hz

/-- Lemma 2.37 (pre:cover), external KP Lemma 1.16(2), p. 150.
Choosing any orthogonal coordinate system before projecting cannot
remove this obstruction for a singleton. -/
theorem rotated_singleton_no_cylinders (R : Point (n + 1) ≃ₗᵢ[ℝ] Point (n + 1))
    (x : Point (n + 1)) (J : Set ι) (D : ι → Set (Point n)) :
    R '' ({x} : Set (Point (n + 1))) ≠ ⋃ i ∈ J, fstCoord n 1 ⁻¹' D i := by
  rw [image_singleton]
  exact singleton_no_cylinders _ _ _

/-- Lemma 2.37 (pre:cover), external KP Lemma 1.16(2), p. 150.
The example in dimension one is a definable nonopen standard cell
for every bound, given by a constant graph over the point. -/
theorem singleton_cell (S : OMinimal) (C : ℝ≥0) (x : Point 1) :
    S.DefSet {x} ∧ ¬ IsOpen ({x} : Set (Point 1)) ∧
    Standard C ({x} : Set (Point 1)) 0 ∧ LRegular C ({x} : Set (Point 1)) := by
  have hd : S.DefSet {x} := (Formula.identity 1).eq
    (show Tuple (fun _ : Point 1 ↦ x) from fun i ↦ Formula.const (x i)) S
  have hf : Height C (univ : Set (Point 0)) (fun _ ↦ x 0) :=
    ⟨contDiffOn_const, fun y _ ↦ ⟨0, (hasFDerivAt_const (x 0) y).hasFDerivWithinAt,
      by simp⟩⟩
  have hs := Standard.graph Standard.point hf
  have hy (y : Point 0) : concatenate y (singletonCoord (x 0)) = x := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have he : (fun y : Point 0 ↦ concatenate y (singletonCoord (x 0))) '' univ = {x} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, _, rfl⟩
      exact mem_singleton_iff.mpr (hy y)
    · exact singleton_subset_iff.mpr ⟨0, mem_univ _, hy 0⟩
  rw [he] at hs
  refine ⟨hd, not_isOpen_singleton _, hs, Or.inr ⟨LinearIsometryEquiv.refl ℝ _, 0, ?_⟩⟩
  rw [image_singleton]
  exact hs

/-- Lemma 2.37 (pre:cover), obstruction to KP Lemma 1.16(2) as printed.
Compatibility with the singleton forces one of the pieces to be that
singleton, even if the partition can otherwise be chosen arbitrarily. -/
theorem forced_piece {κ : Type*} (x : Point (n + 1))
    (B : κ → Set (Point (n + 1))) (K : Set κ) (h : {x} = ⋃ k ∈ K, B k) :
    ∃ k ∈ K, B k = {x} ∧ ¬ IsOpen (B k) ∧
      ∀ (R : Point (n + 1) ≃ₗᵢ[ℝ] Point (n + 1)) (q : ℕ)
        (J : Set (Fin q)) (D : Fin q → Set (Point n)),
        R '' B k ≠ ⋃ i ∈ J, fstCoord n 1 ⁻¹' D i := by
  obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp (h ▸ mem_singleton x :
    x ∈ ⋃ k ∈ K, B k)
  have he : B k = {x} := by
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
    intro y hy
    rw [h]
    exact mem_iUnion₂.mpr ⟨k,hk,hy⟩
  refine ⟨k,hk,he,?_⟩
  rw [he]
  exact ⟨not_isOpen_singleton _, fun R _ J D ↦ rotated_singleton_no_cylinders R x J D⟩

#print axioms forced_piece
#print axioms mem_cylinder_union
#print axioms singleton_no_cylinders
#print axioms rotated_singleton_no_cylinders
#print axioms singleton_cell

end DefinableGradient.KP
