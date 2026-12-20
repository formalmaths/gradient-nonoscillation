module

public import DefinableGradient.FootChord

/-! # Polynomial and graph tests for the rescaled residual -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jet), polynomial expression
for the residual in the entries of the Jacobian, metric, chord and gradient. -/
theorem residual_terms {m k d n : ℕ} {J : Point n → Point (d * m)}
    {M : Point n → Point (d * d)} {w : Point n → Point d} {z : Point n → Point k}
    {p : Point n → Point m} (hj : Tuple J) (hm : Tuple M) (hw : Tuple w)
    (hz : Tuple z) (hp : Tuple p) :
    Tuple (fun x ↦ chartAction (unflat d m (J x))ᵀ (chartAction (unflat d d (M x)) (w x)) -
      ((2 : ℝ)⁻¹ * (1 - ‖z x‖ ^ 2 - ⟪w x, chartAction (unflat d d (M x)) (w x)⟫)) • p x) := by
  let V := fun x ↦ chartAction (unflat d d (M x)) (w x)
  have hv : Tuple V := action_terms hm hw
  have ht : Tuple (fun x ↦ chartAction (unflat d m (J x))ᵀ (V x)) := by
    intro i
    exact Term.sum (p := fun l x ↦ J x (finProdFinEquiv (l,i)) * V x l)
      (fun l ↦ (hj _).mul (hv l))
  have hi : Term (fun x ↦ ⟪w x, V x⟫) := by
    simp only [PiLp.inner_apply,Real.inner_apply]
    exact Term.sum (p := fun i x ↦ w x i * V x i) (fun i ↦ (hw i).mul (hv i))
  apply ht.sub
  intro i
  exact ((Formula.const ((2 : ℝ)⁻¹)).mul (((Formula.const 1).sub hz.sq).sub hi)).mul (hp i)

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {n : ℕ} {y s : Point n → Point C.m} {z : Point n → Point C.k}
  {w : Point n → Point (dim C.m C.k)}

/-- Lemma 3.13 (nri:glorder:dual), graph of the right side after
substitution of the definable coefficient functions. -/
theorem rhs_test {g : Point n → Point C.m} (hn : 0 < n)
    (hy : Tuple y) (hz : Tuple z) (hw : Tuple w) (hg : Tuple g) :
    Test C.S (fun x ↦ y x ∈ C.U ∧
      g x = chartAction (jacobian C.P (y x))ᵀ (chartAction ((C.M ∘ C.P) (y x)) (w x)) -
       ((2 : ℝ)⁻¹ * (1 - ‖z x‖ ^ 2 - ⟪w x, chartAction ((C.M ∘ C.P) (y x)) (w x)⟫)) •
        gradient C.a (y x)) := by
  let d := (dim C.m C.k).val
  have hd : 0 < d := (dim C.m C.k).pos
  have hP := (Barrier.NoReturn.position C.toNormal).2
  have hJ := RankAux.jacobian_def hd C.base.1 hP
    ((graph_regular C).1.of_le (by norm_num))
  have hM : C.S.DefMap C.U (flatten ∘ (C.M ∘ C.P)) :=
    RankAux.compose_def hd hP (F := flatten ∘ C.M) C.flow.definableM C.position.1
  have hG := gradient_def C.S (n := ⟨C.m,C.positiveDim⟩) C.base.1
    (C.width.1.of_le (by norm_num)) C.width.2.2
  let a := d * C.m
  let b := d * d
  have he : Test C.S (fun x ↦ ∃ j : Point a, (y x ∈ C.U ∧ j = flatten (jacobian C.P (y x))) ∧
      ∃ r : Point b, (y x ∈ C.U ∧ r = flatten ((C.M ∘ C.P) (y x))) ∧
      ∃ p : Point C.m, (y x ∈ C.U ∧ p = gradient C.a (y x)) ∧
      g x = chartAction (unflat d C.m j)ᵀ (chartAction (unflat d d r) (w x)) -
        ((2 : ℝ)⁻¹ * (1 - ‖z x‖ ^ 2 - ⟪w x, chartAction (unflat d d r) (w x)⟫)) • p) := by
    apply exists_point hn (Nat.mul_pos hd C.positiveDim)
    have h₁ := Nat.add_pos_left hn a
    apply (graph hJ h₁ C.positiveDim (hy.lift a) (second _ _)).conj
    apply exists_point h₁ (Nat.mul_pos hd hd)
    have h₂ := Nat.add_pos_left h₁ b
    apply (graph hM h₂ C.positiveDim ((hy.lift a).lift b) (second _ _)).conj
    apply exists_point h₂ C.positiveDim
    have h₃ := Nat.add_pos_left h₂ C.m
    apply (graph hG h₃ C.positiveDim (((hy.lift a).lift b).lift C.m) (second _ _)).conj
    exact (((hg.lift a).lift b).lift C.m).eq (residual_terms (d := d)
      (((second n a).lift b).lift C.m) ((second _ b).lift C.m) (((hw.lift a).lift b).lift C.m)
      (((hz.lift a).lift b).lift C.m) (second _ C.m)) C.S
  apply iff_test he
  intro x
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,heq⟩
    rw [unflat_flatten,unflat_flatten] at heq
    exact ⟨hx,heq⟩
  · rintro ⟨hx,heq⟩
    exact ⟨_,⟨hx,rfl⟩,_,⟨hx,rfl⟩,_,⟨hx,rfl⟩,by rw [unflat_flatten,unflat_flatten]; exact heq⟩

#print axioms residual_terms
#print axioms rhs_test

end DefinableGradient.NormalChart.Foot
