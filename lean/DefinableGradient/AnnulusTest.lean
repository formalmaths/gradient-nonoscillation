module

public import DefinableGradient.AnnulusList

/-! # The strict annulus tests and the buffered cut -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}
    {V : Set (Point (C.m + 1))} {l : ℕ} {φ : Point (C.m + 1) → Point l}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-test). The scalar test
is definable via the graph of the Euclidean gradient. Apply the polar
gradient conclusion of 4.4 with a strict margin. -/
theorem test_one (hV : V ∈ C.polarFamily) (ho : IsOpen V)
    (hb : Bornology.IsBounded (φ '' V)) (hd : C.S.DefMap V φ) (hc : ContDiffOn ℝ 1 φ V)
    (i : Fin l) :
    {y ∈ V | Lift.last y * ‖dObs φ i y‖ < 1 / 2} ∈ C.polarFamily := by
  let p := C.m + 1
  have hp : 0 < p := Nat.succ_pos _
  let g := fun y ↦ φ y i
  have gd : C.S.DefScalar V g := RankAux.coord_def hp i.pos hd i
  have gc : ContDiffOn ℝ 1 g V := contDiffOn_euclidean.mp hc i
  have gb : Bornology.IsBounded (g '' V) := by
    obtain ⟨K,hK⟩ := hb.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (PiLp.norm_apply_le _ i).trans (hK _ (mem_image_of_mem φ hz))
  obtain ⟨U,hU,hu⟩ := (polar_tests_original C).2.2 V hV ho g gb gd gc (1/4) (by norm_num)
  refine (polar_tests_original C).1.supersets V hV U hU _ (fun _ hy ↦ hV.1 hy.1) ?_ ?_
  · have hg := gradient_def C.S (n := ⟨p,hp⟩) ho gc gd
    have ht := exists_point hp hp (P := fun y w ↦ (y ∈ V ∧ w = gradient g y) ∧
      (Lift.last y)^2 * ‖w‖^2 < (1/2 : ℝ)^2)
      ((graph hg (Nat.add_pos_left hp p) hp (first p p) (second p p)).conj
        ((((first p p (Fin.last C.m)).sq.mul (second p p).sq).lt
          (Formula.const ((1/2 : ℝ)^2)) C.S)))
    apply iff_test ht
    intro y
    have he : ‖gradient g y‖ = ‖dObs φ i y‖ := by
      rw [← (InnerProductSpace.toDual ℝ (Point p)).norm_map, toDual_gradient]
      rfl
    simp only [and_assoc, exists_and_left, exists_eq_left, he, ← mul_pow]
    exact and_congr_right fun hy ↦ sq_lt_sq₀
      (mul_nonneg (show 0 ≤ Lift.last y from (hV.1 hy).2.le) (norm_nonneg _)) (by norm_num)
  · rintro y ⟨hy,hy'⟩
    have h := hu y hy hy'
    change ‖Lift.last y • dObs φ i y‖ ≤ (1 / 4 : ℝ) * 1 at h
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ Lift.last y from (hV.1 hy).2.le)] at h
    exact ⟨hy,h.trans_lt (by norm_num)⟩

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-test). Impose every
component test at once, retaining the prescribed set E. -/
theorem tests (hE : E ∈ C.polarFamily) (hV : V ∈ C.polarFamily) (ho : IsOpen V)
    (hb : Bornology.IsBounded (φ '' V)) (hd : C.S.DefMap V φ) (hc : ContDiffOn ℝ 1 φ V) :
    {y ∈ E ∩ V | ∀ i, Lift.last y * ‖dObs φ i y‖ < 1 / 2} ∈ C.polarFamily := by
  have ht := (polar_tests_original C).1
  have h (F : Finset (Fin l)) :
      {y ∈ E ∩ V | ∀ i ∈ F, Lift.last y * ‖dObs φ i y‖ < 1 / 2} ∈ C.polarFamily := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
      exact ht.inter_mem hE hV
    | @insert i F _ ih =>
      suffices he : {y ∈ E ∩ V | ∀ k ∈ insert i F, Lift.last y * ‖dObs φ k y‖ < 1 / 2} =
          {y ∈ E ∩ V | ∀ k ∈ F, Lift.last y * ‖dObs φ k y‖ < 1 / 2} ∩
          {y ∈ V | Lift.last y * ‖dObs φ i y‖ < 1 / 2} by
        rw [he]
        exact ht.inter_mem ih (test_one C hV ho hb hd hc i)
      ext y
      simp only [mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      tauto
  simpa using h Finset.univ

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-buffer). Use 4.3 for
the intersection of D with the pullback of the tests. -/
theorem buffer (hD : D ∈ C.exterior) (hZ : Z ∈ C.polarFamily) :
    ∃ a ∈ C.accessed, ∃ G ∈ C.𝓓, G ∩ C.cut a (1/8) ⊆ D ∩ C.Q ⁻¹' Z ∧
      Recurrent C.J C.𝓓 (C.J \ C.cut a (1/16)) := by
  have h := exterior_original C
  obtain ⟨a,ha,G,hG,hs,hr⟩ := h.2.2.2 _ (h.1.1.inter hD hZ.2.2) (1/8)
    (by norm_num) (access C).1
  exact ⟨a,ha,G,hG,fun _ ht ↦ ⟨(hs ht).1,(hs ht).2.2⟩,hr⟩

#print axioms test_one
#print axioms tests
#print axioms buffer

end DefinableGradient.Lift.Annulus
