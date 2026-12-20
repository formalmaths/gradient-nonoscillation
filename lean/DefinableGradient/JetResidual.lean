module

public import DefinableGradient.JetChord

/-! # The graph of the jet residual -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)
variable {n : ℕ} {y u p : Point n → Point C.m} {r : Point n → ℝ}
    {z : Point n → Point C.k} {w : Point n → Point (dim C.m C.k)}

/-- Lemma 3.15(i) (lem:disk-jet), definable dependence on the
independent p, Jacobian and frozen matrix in eq:disk:jet. -/
theorem rhs_test {g : Point n → Point C.m} (hn : 0 < n) (hy : Tuple y)
    (hp : Tuple p) (hz : Tuple z) (hw : Tuple w) (hg : Tuple g) :
    Test C.S (fun x ↦ y x ∈ C.U ∧
      g x = chartAction (jacobian C.P (y x))ᵀ (chartAction ((C.M ∘ C.P) (y x)) (w x)) -
       ((2 : ℝ)⁻¹ * (1 - ‖z x‖ ^ 2 - ⟪w x, chartAction ((C.M ∘ C.P) (y x)) (w x)⟫)) •
        p x) := by
  let d := (dim C.m C.k).val
  have hd := (dim C.m C.k).pos
  have hP := (Barrier.NoReturn.position C.toNormal).2
  have hJ := RankAux.jacobian_def hd C.base.1 hP
    ((Foot.graph_regular C).1.of_le (by norm_num))
  have hM : C.S.DefMap C.U (flatten ∘ (C.M ∘ C.P)) :=
    RankAux.compose_def hd hP (F := flatten ∘ C.M) C.flow.definableM C.position.1
  let a := d * C.m
  let b := d * d
  have he : Test C.S (fun x ↦ ∃ j : Point a, (y x ∈ C.U ∧ j = flatten (jacobian C.P (y x))) ∧
      ∃ m : Point b, (y x ∈ C.U ∧ m = flatten ((C.M ∘ C.P) (y x))) ∧
      g x = chartAction (unflat d C.m j)ᵀ (chartAction (unflat d d m) (w x)) -
        ((2 : ℝ)⁻¹ * (1 - ‖z x‖ ^ 2 - ⟪w x, chartAction (unflat d d m) (w x)⟫)) • p x) := by
    apply exists_point hn (Nat.mul_pos hd C.positiveDim)
    have h₁ := Nat.add_pos_left hn a
    apply (graph hJ h₁ C.positiveDim (hy.lift a) (second _ _)).conj
    apply exists_point h₁ (Nat.mul_pos hd hd)
    have h₂ := Nat.add_pos_left h₁ b
    apply (graph hM h₂ C.positiveDim ((hy.lift a).lift b) (second _ _)).conj
    exact ((hg.lift a).lift b).eq (Foot.residual_terms (d := d)
      ((second n a).lift b) (second _ b) ((hw.lift a).lift b)
      ((hz.lift a).lift b) ((hp.lift a).lift b)) C.S
  apply iff_test he
  intro x
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,_,⟨_,rfl⟩,heq⟩
    rw [unflat_flatten,unflat_flatten] at heq
    exact ⟨hx,heq⟩
  · rintro ⟨hx,heq⟩
    exact ⟨_,⟨hx,rfl⟩,_,⟨hx,rfl⟩,by rw [unflat_flatten,unflat_flatten]; exact heq⟩

/-- Lemma 3.15(i) (lem:disk-jet), combine the graph tests to
obtain the full residual before substituting the width jet. -/
theorem residual_test {g : Point n → Point C.m}
    (hn : 0 < n) (hy : Tuple y) (hr : Term r) (hp : Tuple p)
    (hz : Tuple z) (hu : Tuple u) (hg : Tuple g) :
    Test C.S (fun x ↦ (y x, r x, p x, z x, u x) ∈ C.𝓥 ∧
      g x = C.𝓡 (y x, r x, p x, z x, u x)) := by
  let d := (dim C.m C.k).val
  have hd := (dim C.m C.k).pos
  have ht : Test C.S (fun x ↦ ∃ a : Point d, ((y x,r x,p x,z x,u x) ∈ C.𝓥 ∧
      a = C.𝓦 (y x,r x,p x,z x,u x)) ∧ y x ∈ C.U ∧
      g x = chartAction (jacobian C.P (y x))ᵀ (chartAction ((C.M ∘ C.P) (y x)) a) -
       ((2 : ℝ)⁻¹ * (1 - ‖z x‖ ^ 2 - ⟪a, chartAction ((C.M ∘ C.P) (y x)) a⟫)) • p x) := by
    apply exists_point hn hd
    have h := Nat.add_pos_left hn d
    exact (chord_test C h (hy.lift d) (hr.lift d) (hu.lift d)
      (second _ d) (p ∘ fstCoord _ d) (z ∘ fstCoord _ d)).conj
        (rhs_test C h (hy.lift d) (hp.lift d) (hz.lift d) (second _ d) (hg.lift d))
  apply iff_test ht
  intro x
  constructor
  · rintro ⟨_,⟨h,rfl⟩,_,he⟩
    exact ⟨h,he.trans (equations C h).2.symm⟩
  · rintro ⟨h,he⟩
    refine ⟨_,⟨h,rfl⟩,?_,he.trans (equations C h).2⟩
    rw [C.jetDomain] at h
    exact h.1

#print axioms rhs_test
#print axioms residual_test

end DefinableGradient.NormalChart.ProfileJet
