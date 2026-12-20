module

public import DefinableGradient.RowsPolynomial

/-! # The definable graph of an individual normalized row -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp
variable {S : OMinimal} {m n q : ℕ} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ}

def vector (f : Point m × Point n → Point q) (θ : Point m × Point n → ℝ)
    (i : Fin q) (y : Point m) (z : Point n) :=
  (InnerProductSpace.toDual ℝ (Point m)).symm (row f θ i y z)

/-- Lemma 3.10 (lem:rows), coordinate equation for a normalized row. -/
theorem vector_iff {y : Point m} {z : Point n} {v : Point m} (i : Fin q)
    (hc : DifferentiableAt ℝ f (y, z)) (ht : 1 ≤ θ (y, z)) :
    v = vector f θ i y z ↔ ∀ j : Fin m, θ (y, z) * v j =
      toEuclideanLin (jacobian (joint f) (concatenate y z))
        (concatenate (EuclideanSpace.basisFun (Fin m) ℝ j) (0 : Point n)) i := by
  have hd : DifferentiableAt ℝ (joint f) (concatenate y z) := by
    have h : DifferentiableAt ℝ f (unpack m n (concatenate y z)) := by rwa [unpack_cat]
    exact h.comp _ (unpack m n).differentiableAt
  have hh (j : Fin m) : v j = vector f θ i y z j ↔ θ (y, z) * v j =
      toEuclideanLin (jacobian (joint f) (concatenate y z))
        (concatenate (EuclideanSpace.basisFun (Fin m) ℝ j) (0 : Point n)) i := by
    rw [horizontal_action _ hd,fstCoord_concat,last_concat,vector,coordinates,row_apply hc,
      eq_inv_mul_iff_mul_eq₀ (zero_lt_one.trans_le ht).ne']
  exact ⟨fun h j ↦ (hh j).mp (by rw [h]),fun h ↦ by ext j; exact (hh j).mpr (h j)⟩

set_option maxHeartbeats 800000 in
-- The nested projections quantify over a matrix and the scalar majorant.
/-- Lemma 3.10 (lem:rows), a graph test for the row with specified index
and specified auxiliary point. -/
theorem vector_test (hm : 0 < m) (hq : 0 < q) (ho : IsOpen D) (hd : U ×ˢ Z ⊆ D)
    (hc : ContDiffOn ℝ 1 f D) (hf : DefPairMap S D f)
    (ht : DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ)) (hθ : ∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y, z))
    {k : ℕ} (hk : 0 < k) {y : Point k → Point m} {z : Point k → Point n}
    {v : Point k → Point m} (hy : Tuple y) (hz : Tuple z) (hv : Tuple v) (i : Fin q) :
    Test S (fun x ↦ y x ∈ U ∧ z x ∈ Z ∧ v x = vector f θ i (y x) (z x)) := by
  have hmn := Nat.add_pos_left hm n
  have hop : IsOpen (packed D) := ho.preimage (unpack m n).continuous
  have hcp : ContDiffOn ℝ 1 (joint f) (packed D) :=
    hc.comp (unpack m n).contDiff.contDiffOn (fun _ hx ↦ hx)
  have hj := RankAux.jacobian_def hq hop (packed_def hf) hcp
  have ha : S.DefScalar (packed (U ×ˢ Z)) (θ ∘ unpack m n) := packed_def ht
  let d := q * (m+n)
  let u (j : Fin m) := concatenate (EuclideanSpace.basisFun (Fin m) ℝ j) (0 : Point n)
  have h : Test S (fun x ↦ ∃ a : ℝ,
      (concatenate (y x) (z x) ∈ packed (U ×ˢ Z) ∧
        a = θ (unpack m n (concatenate (y x) (z x)))) ∧
      ∃ p : Point d, (concatenate (y x) (z x) ∈ packed D ∧
        p = flatten (jacobian (joint f) (concatenate (y x) (z x)))) ∧
      ∀ j, a * v x j = toEuclideanLin (unflat q (m+n) p) (u j) i) := by
    apply exists_real hk
    refine Test.conj (ScalarCounts.value_test (Nat.succ_pos _) ha
      ((hy.cat hz).lift _) (second _ 1 0)) ?_
    apply exists_point (Nat.succ_pos _) (Nat.mul_pos hq hmn)
    refine Test.conj (graph hj (Nat.add_pos_left (Nat.succ_pos _) _) hmn
      (((hy.cat hz).lift 1).lift _) (second _ _)) (Test.all _ ?_)
    intro j
    have hu : Tuple (fun _ : Point (k+1+d) ↦ u j) := fun _ ↦ Formula.const _
    exact (((second k 1 0).lift d).mul (((hv j).lift 1).lift d)).eq
      (action_terms (a := q) (b := m+n) (second _ _) hu i) S
  apply iff_test h
  intro x
  simp only [packed,mem_preimage,unpack_cat,mem_prod]
  have hh (hu : y x ∈ U) (hz' : z x ∈ Z) : DifferentiableAt ℝ f (y x, z x) :=
    (hc.contDiffAt (ho.mem_nhds (hd ⟨hu,hz'⟩))).differentiableAt one_ne_zero
  constructor
  · rintro ⟨_,⟨⟨hu,hz'⟩,rfl⟩,_,⟨_,rfl⟩,he⟩
    rw [unflat_flatten] at he
    exact ⟨hu,hz',(vector_iff i (hh hu hz') (hθ _ hu _ hz')).mpr he⟩
  · rintro ⟨hu,hz',he⟩
    refine ⟨_,⟨⟨hu,hz'⟩,rfl⟩,_,⟨hd ⟨hu,hz'⟩,rfl⟩,?_⟩
    rw [unflat_flatten]
    exact (vector_iff i (hh hu hz') (hθ _ hu _ hz')).mp he

#print axioms vector
#print axioms vector_iff
#print axioms vector_test

end DefinableGradient.NormalChart.Rows
