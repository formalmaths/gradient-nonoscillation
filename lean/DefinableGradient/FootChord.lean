module

public import DefinableGradient.FootRegular

/-! # Definability of the parameter box and the scaled chord -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {n : ℕ} {y s : Point n → Point C.m} {z : Point n → Point C.k}
  {w : Point n → Point (dim C.m C.k)}

/-- Lemma 3.13 (nri:glorder:dual), graph tests on the open parameter box. -/
theorem box_test (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) (hs : Tuple s) :
    Test C.S (fun x ↦ ((y x, z x), s x) ∈ box C) := by
  have hp : 0 < C.K + 2 := by linarith [C.hK]
  have hz' : Test C.S (fun x ↦ z x ∈ enlarged C) := by
    apply iff_test (hz.sq.lt (Formula.const ((C.K + 2) ^ 2)) C.S)
    intro x
    rw [enlarged,Metric.mem_ball,dist_zero_right,sq_lt_sq₀ (norm_nonneg _) hp.le]
  have hs' : Test C.S (fun x ↦ s x ∈ displacements C) := by
    apply iff_test (hs.sq.lt (Formula.const ((2 : ℝ) ^ 2)) C.S)
    intro x
    rw [displacements,Metric.mem_ball,dist_zero_right,sq_lt_sq₀ (norm_nonneg _) zero_le_two]
  exact ((hy.mem hn C.positiveDim (domain C).1.2.1).conj hz').conj hs'

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jet), the chord equation after
clearing the positive width denominator. -/
theorem chord_test
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) (hs : Tuple s) (hw : Tuple w) :
    Test C.S (fun x ↦ ((y x, z x), s x) ∈ box C ∧ w x = chord C ι ((y x, z x), s x)) := by
  let d := (dim C.m C.k).val
  have hd : 0 < d := (dim C.m C.k).pos
  have hP := (Barrier.NoReturn.position C.toNormal).2
  have he : Test C.S (fun x ↦ ∃ r : ℝ, (y x ∈ C.U ∧ r = C.a (y x)) ∧
      ∃ p : Point d, (y x ∈ C.U ∧ p = C.P (y x)) ∧
      ∃ q : Point d, (y x + r • s x ∈ C.U ∧ q = C.P (y x + r • s x)) ∧
      r • w x = q - p) := by
    apply exists_real hn
    have h₁ := Nat.succ_pos n
    apply (scalar C.width.2.2 h₁ C.positiveDim (hy.lift 1) (second n 1 0)).conj
    apply exists_point h₁ hd
    have h₂ := Nat.add_pos_left h₁ d
    apply (graph hP h₂ C.positiveDim ((hy.lift 1).lift d) (second _ d)).conj
    apply exists_point h₂ hd
    have h₃ := Nat.add_pos_left h₂ d
    have hr := ((second n 1 0).lift d).lift d
    apply (graph hP h₃ C.positiveDim _ (second _ d)).conj
    · apply Tuple.eq _ ((second _ d).sub ((second _ d).lift d))
      intro i
      exact hr.mul ((((hw i).lift 1).lift d).lift d)
    · intro i
      exact ((((hy i).lift 1).lift d).lift d).add (hr.mul ((((hs i).lift 1).lift d).lift d))
  apply iff_test ((box_test C hn hy hz hs).conj he)
  intro x
  apply and_congr_right
  intro hx
  have hu := (domain C).2.2 _ hx.1.1 _ hx.2
  have ha := (C.width.2.1 _ hx.1.1.1).ne'
  rw [(equations C ι hi hx).1]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,heq⟩
    exact (inv_smul_smul₀ ha (w x)).symm.trans (congrArg ((C.a (y x))⁻¹ • ·) heq)
  · intro heq
    exact ⟨_,⟨hx.1.1.1,rfl⟩,_,⟨hx.1.1.1,rfl⟩,_,⟨hu,rfl⟩,
      by rw [heq,smul_inv_smul₀ ha]; rfl⟩

#print axioms box_test
#print axioms chord_test

end DefinableGradient.NormalChart.Foot
