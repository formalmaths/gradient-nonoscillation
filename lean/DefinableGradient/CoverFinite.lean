module

public import DefinableGradient.GraphStatements
public import DefinableGradient.Quantifiers

/-! # The finite and zero-dimensional cases of the finite Lipschitz graph cover -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover). The image of each individual coordinate is
a finite union of convex subsets of the line, by Definition 1.4(v). -/
theorem coordinate_union {S : OMinimal} {n : ℕ} {E : Set (Point n)} (hd : S.DefSet E)
    (i : Fin n) : FiniteConvexUnion ((fun x : Point n ↦ x i) '' E) := by
  have ha : Test S (fun z : Point 1 ↦ ∃ x ∈ E, x i = z 0) :=
    exists_point one_pos i.pos (P := fun z x ↦ x ∈ E ∧ x i = z 0)
      (((second 1 n).mem (Nat.add_pos_left one_pos n) i.pos hd).conj
        (((second 1 n) i).eq ((first 1 n) 0) S))
  exact S.line ((S.defSet_pos one_pos _).mp ha)

/-- Lemma 2.37 (pre:cover). An interval of values in a coordinate image
would witness dimension at least one in Definition 2.2. -/
theorem coordinate_finite {S : OMinimal} {n : ℕ} {E : Set (Point n)}
    (hd : S.DefSet E) (he : dimension E ≤ 0) (i : Fin n) :
    ((fun x : Point n ↦ x i) '' E).Finite := by
  obtain ⟨P, hp, hc, hP⟩ := coordinate_union hd i
  rw [← hP]
  apply hp.sUnion
  intro A hA
  have ha : A ⊆ (fun x : Point n ↦ x i) '' E :=
    hP ▸ subset_sUnion_of_mem hA
  have hlt {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) : False := by
    let f : Point 1 → ℝ := fun z ↦ z 0
    let U := f ⁻¹' Ioo x y
    have ho : IsOpen U := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
    let e : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, Function.injective_of_subsingleton _⟩
    let π : Point n → Point 1 := fun z ↦ toLp 2 fun a ↦ z (e a)
    have hs : U ⊆ π '' E := by
      intro v hv
      obtain ⟨z, hz, hzv⟩ := ha ((hc A hA).ordConnected.out hx hy
        (Ioo_subset_Icc_self (show f v ∈ Ioo x y from hv)))
      refine ⟨z, hz, ?_⟩
      ext a
      rw [Fin.fin_one_eq_zero a]
      exact hzv
    obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hxy
    have hd1 : (1 : EReal) ≤ dimension E := by
      apply le_sSup
      exact ⟨1, e, by simp, singletonCoord t, interior_maximal hs ho ht⟩
    exact one_pos.not_ge (hd1.trans he)
  exact Set.Subsingleton.finite (fun _ hx _ hy ↦
    le_antisymm (le_of_not_gt (hlt hy hx)) (le_of_not_gt (hlt hx hy)))

/-- Lemma 2.37 (pre:cover), alternative proof for j = 0. Every point
belongs to the product of the finite coordinate images. -/
theorem dimension_zero_finite {S : OMinimal} {n : ℕ} {E : Set (Point n)}
    (hd : S.DefSet E) (he : dimension E ≤ 0) : E.Finite := by
  let A := fun i : Fin n ↦ (fun x : Point n ↦ x i) '' E
  let (i : Fin n) : Fintype (A i) := (coordinate_finite hd he i).fintype
  let rep : ((i : Fin n) → A i) → Point n := fun v ↦ toLp 2 fun i ↦ (v i).val
  exact (finite_range rep).subset fun x hx ↦ ⟨fun i ↦ ⟨x i, x, hx, rfl⟩, rfl⟩

#print axioms coordinate_union
#print axioms coordinate_finite
#print axioms dimension_zero_finite

/-- Lemma 2.37 (pre:cover), finite sets in any allowed dimension.
Use the identity rotation and a constant height for every point of
the set enlarged by the origin. This also yields p > 0 for the empty set. -/
theorem finite_cover {S : OMinimal} {n j : ℕ} {E : Set (Point n)}
    (hj : j < n) (hE : E.Finite) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n)
      (h : Fin p → Point j → Point (n - j)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) := by
  let A := insert (0 : Point n) E
  let _ : Fintype A := (hE.insert 0).fintype
  let _ : Nonempty A := ⟨⟨0, mem_insert _ _⟩⟩
  let p : ℕ+ := ⟨Fintype.card A, Fintype.card_pos⟩
  let e : A ≃ Fin p := Fintype.equivFin A
  have hn := Nat.add_sub_of_le hj.le
  let P : Point n → Point (j + (n - j)) := fun x ↦ toLp 2 fun i ↦ x (i.cast hn)
  let v : Fin p → Point (n - j) := fun i ↦ last j (n - j) (P (e.symm i).val)
  refine ⟨p, fun _ ↦ LinearIsometryEquiv.refl ℝ _, fun i _ ↦ v i, ?_, ?_⟩
  · intro i
    refine ⟨map_of_test ?_, 0, LipschitzWith.const (v i)⟩
    have hc : Tuple (fun _ : Point (j + (n - j)) ↦ v i) := fun a ↦ Formula.const _
    exact (Test.true_test S _).conj ((second _ _).eq hc S)
  · intro x hx
    let z : A := ⟨x, mem_insert_of_mem _ hx⟩
    refine ⟨e z, fstCoord j (n - j) (P x), hn.symm, ?_⟩
    intro i l hil
    have hv : v (e z) = last j (n - j) (P x) := by
      unfold v
      rw [e.symm_apply_apply]
    change x i = concatenate (fstCoord j (n - j) (P x)) (v (e z)) l
    rw [hv, split_coords]
    exact congrArg (fun a ↦ x a) (show i = l.cast hn from Fin.ext hil)

/-- Lemma 2.37 (pre:cover), the full conclusion in base dimension zero. -/
theorem zero_cover {S : OMinimal} {n : ℕ+} {E : Set (Point n)}
    (hd : S.DefSet E) (he : dimension E ≤ 0) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n)
      (h : Fin p → Point 0 → Point (n.val - 0)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) :=
  finite_cover n.pos (dimension_zero_finite hd he)

#print axioms finite_cover
#print axioms zero_cover
end DefinableGradient.Cover
