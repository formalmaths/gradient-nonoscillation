module

public import DefinableGradient.LiftCholeskyUnique

/-! # Definability of the positive triangular factor -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Cholesky
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace FrameCalc
variable {m p : ℕ} {A B : Mat p} {S : OMinimal} {U : Set (Point m)}
    {Y : Point m → Mat p}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). The triangular shape and
strict positivity of the diagonal are finite systems of polynomial tests. -/
theorem shape_test {k : ℕ} {D : Point k → Mat p} (hd : Terms D) (S : OMinimal) :
    Test S (fun z ↦ (D z).IsUpperTriangular ∧ ∀ i, 0 < D z i i) := by
  refine Test.conj ?_ (Test.all _ fun i ↦ (Formula.const 0).lt (hd i i) S)
  change Test S (fun z ↦ ∀ i j, j < i → D z i j = 0)
  refine Test.all _ fun i ↦ Test.all _ fun j ↦ ?_
  by_cases h : j < i
  · exact iff_test ((hd i j).eq (Formula.const 0) S) (fun _ ↦ (imp_iff_right h).symm)
  exact iff_test (Test.true_test S k) (fun _ ↦ iff_of_true trivial (fun hh ↦ (h hh).elim))

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Project the graph of Y
together with the polynomial Gram equations. Uniqueness identifies the
resulting graph with that of the positive Cholesky factor. -/
theorem definable (hm : 0 < m) (hp : 0 < p) (hd : S.DefMap U (flatten ∘ Y))
    (hu : ∀ b ∈ U, (Y b).det ≠ 0) : S.DefMap U (flatten ∘ factor ∘ Y) := by
  let d := p*p
  let x := fstCoord m d
  let w := Formula.last m d
  let B := fun z ↦ unflat p p (w z)
  have hk := Nat.add_pos_left hm d
  have ht : Test S (fun z ↦ ((B z).IsUpperTriangular ∧ ∀ i, 0 < B z i i) ∧
      ∃ v : Point d, (x z ∈ U ∧ v = flatten (Y (x z))) ∧
        (B z)ᵀ * B z = (unflat p p v)ᵀ * unflat p p v) := by
    refine Test.conj (shape_test (Terms.unpack (second m d)) S) ?_
    apply exists_point hk (Nat.mul_pos hp hp)
    apply Test.conj (graph hd (Nat.add_pos_left hk d) hm ((first m d).lift _) (second _ _))
    have hy := Terms.unpack (a := p) (b := p) (second (m+d) d)
    have hb := Terms.unpack (a := p) (b := p) ((second m d).lift d)
    exact (hb.tr.mul hb).eq (hy.tr.mul hy) S
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨⟨hb,hb'⟩,_,⟨hz,rfl⟩,he⟩
    rw [unflat_flatten] at he
    have h := hu _ hz
    have ha := triangular h
    have heq := unique hb hb' ha.1 ha.2 (he.trans (gram h).symm)
    exact ⟨hz,(flatten_decode (a := p) (b := p) (w z)).symm.trans (congrArg flatten heq)⟩
  rintro ⟨hz,he⟩
  change w z = flatten (factor (Y (x z))) at he
  unfold B
  rw [he,unflat_flatten]
  have h := hu _ hz
  exact ⟨triangular h,_,⟨hz,rfl⟩,by rw [unflat_flatten]; exact gram h⟩

#print axioms shape_test
#print axioms definable

end DefinableGradient.Lift.Cholesky
