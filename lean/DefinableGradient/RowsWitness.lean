module

public import DefinableGradient.RowsHorizontal
public import DefinableGradient.CoverSectionChoice

/-! # Choice of a witness to unbounded horizontal derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {S : OMinimal} {m n q : ℕ} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ}

/-- Lemma 3.10 (lem:rows), test the two scaled quantities using the graphs
of the partial operator norm and the given majorant. -/
theorem large_test (hm : 0 < m) (hq : 0 < q) (ho : IsOpen D) (hd : U ×ˢ Z ⊆ D)
    (hc : ContDiffOn ℝ 1 f D) (hf : DefPairMap S D f)
    (ht : DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ))
    {k : ℕ} (hk : 0 < k) {y : Point k → Point m} {z : Point k → Point n}
    {p r : Point k → ℝ} (hy : Tuple y) (hz : Tuple z) (hp : Term p) (hr : Term r) :
    Test S (fun w ↦ y w ∈ U ∧ z w ∈ Z ∧
      p w * θ (y w, z w) < r w * ‖horizontal f (y w) (z w)‖) := by
  have ha : S.DefScalar (packed (U ×ˢ Z)) (θ ∘ unpack m n) := packed_def ht
  have hb := horizontal_norm hm hq ho hc hf
  let x := hy.cat hz
  let a := second k 2 0
  let b := second k 2 1
  have h := exists_point hk (by decide : 0 < 2) (P := fun w v ↦
    (concatenate (y w) (z w) ∈ packed (U ×ˢ Z) ∧
      v 0 = θ (unpack m n (concatenate (y w) (z w)))) ∧
    (concatenate (y w) (z w) ∈ packed D ∧ v 1 =
      ‖horizontal f (fstCoord m n (concatenate (y w) (z w)))
        (last m n (concatenate (y w) (z w)))‖) ∧
    p w * v 0 < r w * v 1)
    ((ScalarCounts.value_test (Nat.add_pos_left hk _) ha (x.lift _) a).conj
      ((ScalarCounts.value_test (Nat.add_pos_left hk _) hb (x.lift _) b).conj
        (((hp.lift _).mul a).lt ((hr.lift _).mul b) S)))
  apply iff_test h
  intro w
  simp only [packed,mem_preimage,unpack_cat,fstCoord_concat,last_concat,mem_prod]
  constructor
  · rintro ⟨v,⟨⟨hu,hz'⟩,he⟩,⟨_,he'⟩,hl⟩
    exact ⟨hu,hz',by rwa [he,he'] at hl⟩
  · rintro ⟨hu,hz',hl⟩
    exact ⟨WithLp.toLp 2 ![θ (y w, z w),‖horizontal f (y w) (z w)‖],
      ⟨⟨hu,hz'⟩,rfl⟩,⟨hd ⟨hu,hz'⟩,rfl⟩,hl⟩

/-- Lemma 3.10 (lem:rows), definability of E by arbitrarily high thresholds. -/
theorem exceptional_def (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (hu : S.DefSet U)
    (ho : IsOpen D) (hd : U ×ˢ Z ⊆ D) (hc : ContDiffOn ℝ 1 f D) (hf : DefPairMap S D f)
    (ht : DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ)) (hθ : ∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y, z)) :
    S.DefSet (exceptional f θ U Z) := by
  have h : Test S (fun y ↦ ∀ B : ℝ, 0 < B → ∃ z : Point n, y ∈ U ∧ z ∈ Z ∧
      B * θ (y, z) < 1 * ‖horizontal f y z‖) := by
    apply all_reals hm
    refine both ((Formula.const 0).lt (second _ 1 0) S) ?_
    apply exists_point (Nat.succ_pos _) hn
    exact large_test hm hq ho hd hc hf ht (Nat.add_pos_right _ hn)
      ((first m 1).lift n) (second _ _) ((second m 1 0).lift n) (Formula.const 1)
  apply iff_test (Test.conj (P := fun y ↦ y ∈ U) hu h)
  intro y
  by_cases hy : y ∈ U
  · have hdf (z) (hz : z ∈ Z) : DifferentiableAt ℝ f (y, z) :=
      (hc.contDiffAt (ho.mem_nhds (hd ⟨hy,hz⟩))).differentiableAt one_ne_zero
    refine Iff.trans ?_ (exceptional_iff hy hdf (hθ y hy)).symm
    simp only [hy,true_and,one_mul]
  exact iff_of_false (fun he ↦ hy he.1) (fun he ↦ hy he.1)

/-- Lemma 3.10 (lem:rows), the product of a parameter set and (0,1). -/
def strip (A : Set (Point m)) := {x : Point (m+1) | fstCoord m 1 x ∈ A ∧
  last m 1 x 0 ∈ Ioo (0 : ℝ) 1}

theorem strip_def (hm : 0 < m) (hu : S.DefSet U) : S.DefSet (strip U) :=
  ((first m 1).mem (Nat.succ_pos _) hm hu).conj
    (((Formula.const 0).lt (second _ 1 0) S).conj ((second _ 1 0).lt (Formula.const 1) S))

/-- Lemma 3.10 (lem:rows, eq:row-witness), definable choice of the witnesses
on the full strip over the interior of E. -/
theorem witness (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (hu : S.DefSet U)
    (hb : Bornology.IsBounded Z) (ho : IsOpen D) (hd : U ×ˢ Z ⊆ D)
    (hc : ContDiffOn ℝ 1 f D) (hf : DefPairMap S D f)
    (ht : DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ)) (hθ : ∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y, z)) :
    let E := exceptional f θ U Z
    S.DefSet E ∧ ∃ v : Point (m+1) → Point n, S.DefMap (strip (interior E)) v ∧
      ∀ x ∈ strip (interior E), v x ∈ Z ∧ (last m 1 x 0)⁻¹ * θ (fstCoord m 1 x, v x) <
        ‖horizontal f (fstCoord m 1 x) (v x)‖ := by
  intro E
  have he := exceptional_def hm hn hq hu ho hd hc hf ht hθ
  let P := fun x : Point (m+1) ↦ {z | fstCoord m 1 x ∈ U ∧ z ∈ Z ∧
    1 * θ (fstCoord m 1 x, z) < last m 1 x 0 * ‖horizontal f (fstCoord m 1 x) z‖}
  have hp : Cover.Fibers S P :=
    large_test hm hq ho hd hc hf ht (Nat.add_pos_right _ hn)
      ((first _ 1).lift _) (second _ _) (Formula.const 1) ((second _ 1 0).lift _)
  have hne (x) (hx : x ∈ strip (interior E)) : (P x).Nonempty := by
    have hy : fstCoord m 1 x ∈ E := interior_subset hx.1
    have hdf (z) (hz : z ∈ Z) : DifferentiableAt ℝ f (fstCoord m 1 x, z) :=
      (hc.contDiffAt (ho.mem_nhds (hd ⟨hy.1,hz⟩))).differentiableAt one_ne_zero
    obtain ⟨z,hz,hl⟩ := (exceptional_iff hy.1 hdf (hθ _ hy.1)).mp hy _ (inv_pos.mpr hx.2.1)
    exact ⟨z,hy.1,hz,by rw [one_mul]; exact (inv_mul_lt_iff₀ hx.2.1).mp hl⟩
  obtain ⟨v,hv,h⟩ := hp.bounded_choice (Nat.succ_pos _) hn
    (strip_def hm (S.interior_def he)) hne (fun _ _ ↦ hb.subset (fun _ hz ↦ hz.2.1))
  refine ⟨he,v,hv,fun x hx ↦ ⟨(h x hx).2.1,?_⟩⟩
  exact (inv_mul_lt_iff₀ hx.2.1).mpr ((one_mul _).symm.trans_lt (h x hx).2.2)

#print axioms large_test
#print axioms exceptional_def
#print axioms strip
#print axioms strip_def
#print axioms witness

end DefinableGradient.NormalChart.Rows
