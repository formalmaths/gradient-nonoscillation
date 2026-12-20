module

public import DefinableGradient.RowsIncidence

/-! # Definable rank strata in a complete open family -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp FrameCalc
variable {S : OMinimal} {m n q : ℕ} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ}
variable {k r : ℕ}

/-- Lemma 3.10 (lem:rows), row graphs on the full product. -/
theorem vector_map (hm : 0 < m) (hq : 0 < q) (ho : IsOpen D) (hd : U ×ˢ Z ⊆ D)
    (hc : ContDiffOn ℝ 1 f D) (hf : DefPairMap S D f)
    (ht : DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ)) (hθ : ∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y, z))
    (i : Fin q) :
    S.DefMap (packed (U ×ˢ Z)) (fun p ↦ vector f θ i (fstCoord m n p) (last m n p)) := by
  apply map_of_test
  apply iff_test (vector_test hm hq ho hd hc hf ht hθ (Nat.add_pos_right (m+n) hm)
    ((first m n).lift _) ((second m n).lift _) (second _ _) i)
  intro x
  exact and_assoc.symm

variable (hv : ∀ i, S.DefMap (packed (U ×ˢ Z))
  (fun p ↦ vector f θ i (fstCoord m n p) (last m n p)))

include hv in
/-- Lemma 3.10 (lem:rows), testing membership of a full ordered tuple
in the r-fold product of L_y at bases belonging to U. -/
theorem tuple_test (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    {y : Point k → Point m} (hy : Tuple y) {A : Point k → Matrix (Fin r) (Fin m) ℝ}
    (ha : Terms A) (hu : S.DefSet U) :
    Test S (fun x ↦ y x ∈ U ∧ A x ∈ tuples (vectors f θ Z (y x)) r) := by
  have h : Test S (fun x ↦ ∀ l : Fin r, ∃ i : Fin q, ∃ z : Point n,
      concatenate (y x) z ∈ packed (U ×ˢ Z) ∧
      (toLp 2 (A x l) : Point m) = vector f θ i (fstCoord m n (concatenate (y x) z))
        (last m n (concatenate (y x) z))) := by
    refine Test.all _ (fun l ↦ Test.ex _ (fun i ↦ ?_))
    apply exists_point hk hn
    have hr : Tuple (fun x ↦ (toLp 2 (A x l) : Point m)) := ha l
    exact graph (hv i) (Nat.add_pos_right _ hn) (Nat.add_pos_left hm _)
      ((hy.lift _).cat (second _ _)) (hr.lift _)
  apply iff_test ((hy.mem hk hm hu).conj h)
  intro x
  simp only [packed,mem_preimage,unpack_cat,mem_prod,fstCoord_concat,last_concat]
  apply and_congr_right
  intro hbase
  constructor
  · intro hs l
    obtain ⟨i,z,⟨_,hz⟩,he⟩ := hs l
    exact ⟨_,⟨i,z,hz,rfl⟩,he.symm⟩
  · intro hs l
    obtain ⟨_,⟨i,z,hz,rfl⟩,he⟩ := hs l
    exact ⟨i,z,⟨hbase,hz⟩,he.symm⟩

include hv in
/-- Lemma 3.10 (lem:rows), definable rank thresholds, including rank zero. -/
theorem rank_test (hm : 0 < m) (hn : 0 < n) (hu : S.DefSet U) (r : ℕ) :
    Test S (fun y ↦ y ∈ U ∧ r ≤ Module.finrank ℝ (Submodule.span ℝ (vectors f θ Z y))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact iff_test (show Test S (fun y ↦ y ∈ U) from hu)
      (fun _ ↦ (and_iff_left (Nat.zero_le _)).symm)
  let d := r*m
  have h := exists_point hm (Nat.mul_pos hr hm) (P := fun y p ↦
    (y ∈ U ∧ unflat r m p ∈ tuples (vectors f θ Z y) r) ∧ 0 < volume (unflat r m p))
    ((tuple_test hv hm hn (Nat.add_pos_left hm d) (first m d)
      (Terms.unpack (second m d)) hu).conj (positive_test (Terms.unpack (second m d)) S))
  apply iff_test h
  intro y
  rw [rank_iff]
  constructor
  · rintro ⟨p,⟨hy,ha⟩,hp⟩
    exact ⟨hy,_,ha,hp⟩
  · rintro ⟨hy,A,ha,hp⟩
    exact ⟨flatten A,by rw [unflat_flatten]; exact ⟨⟨hy,ha⟩,hp⟩⟩

/-- Lemma 3.10 (lem:rows), finite choice of one definable case on the family. -/
theorem finite_case {m : ℕ+} {U E : Set (Point m)} {𝓣 : Set (Set (Point m))}
    (hT : CompleteOpenFamily (m := m) S U 𝓣) (he : E ∈ 𝓣) {ι : Type} [Finite ι]
    {A : ι → Set (Point m)} (hs : ∀ i, A i ⊆ U) (hd : ∀ i, S.DefSet (A i))
    (hc : ∀ y ∈ E, ∃ i, y ∈ A i) : ∃ i, A i ∈ 𝓣 := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  by_contra! hn
  have h (s : Finset ι) : ∃ V ∈ 𝓣, V ⊆ E ∧ ∀ y ∈ V, ∀ i ∈ s, y ∉ A i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,he,Subset.rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨V,hv,hsub,ha⟩ := ih
      have hh := (hT.choice _ (hs i) (hd i)).resolve_left (hn i)
      refine ⟨_,hT.inter_mem hv hh,inter_subset_left.trans hsub,?_⟩
      rintro y ⟨hy,_,hy'⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hy'
      exact ha _ hy _ hj
  obtain ⟨V,hv,hsub,ha⟩ := h Finset.univ
  obtain ⟨y,hy⟩ := hT.member_nonempty hv
  obtain ⟨i,hi⟩ := hc y (hsub hy)
  exact ha _ hy _ (Finset.mem_univ i) hi

#print axioms vector_map
#print axioms tuple_test
#print axioms rank_test
#print axioms finite_case

end DefinableGradient.NormalChart.Rows
