module

public import DefinableGradient.ReturnExclusionRootData
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), definability of the root equation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

variable {n : ℕ} {ξ p x : Point n → Point C.m} {h R : Point n → ℝ}
    {w : Point n → Point (dim C.m C.k)}

/-- Proposition 6.8 (prop:return), eq:return-root. Quantify over the
two graph positions and clear the positive scale in the chord. -/
theorem chord_test (hm : 1 ≤ C.m) (hn : 0 < n)
    (hξ : Tuple ξ) (hh : Term h) (hx : Tuple x) (hw : Tuple w) (p : Point n → Point C.m) :
    Test C.S (fun t ↦ (ξ t, h t, p t) ∈ rootParameters C ∧
      x t ∈ C.U ∧ w t = rootChord C (ξ t, h t, p t) (x t)) := by
  let d := (dim C.m C.k).val
  have hd := (dim C.m C.k).pos
  have hP := (Barrier.NoReturn.position C.toNormal).2
  have ht : Test C.S (fun t ↦ ∃ u : Point d, (ξ t ∈ C.U ∧ u = C.P (ξ t)) ∧
      ∃ v : Point d, (x t ∈ C.U ∧ v = C.P (x t)) ∧ h t • w t = v - u) := by
    apply exists_point hn hd
    have h₁ := Nat.add_pos_left hn d
    apply (graph hP h₁ hm (hξ.lift d) (second _ d)).conj
    apply exists_point h₁ hd
    have h₂ := Nat.add_pos_left h₁ d
    apply (graph hP h₂ hm ((hx.lift d).lift d) (second _ d)).conj
    apply Tuple.eq _ ((second _ d).sub ((second _ d).lift d))
    exact fun i ↦ ((hh.lift d).lift d).mul (((hw i).lift d).lift d)
  apply iff_test (((Formula.const 0).lt hh C.S).conj ht)
  intro t
  constructor
  · rintro ⟨hp,_,⟨hy,rfl⟩,_,⟨hu,rfl⟩,he⟩
    exact ⟨⟨hy,hp,mem_univ _⟩,hu,(eq_inv_smul_iff₀ hp.ne').mpr he⟩
  · rintro ⟨⟨hy,hp,_⟩,hu,he⟩
    exact ⟨hp,_,⟨hy,rfl⟩,_,⟨hu,rfl⟩,(eq_inv_smul_iff₀ (show 0 < h t from hp).ne').mp he⟩

#print axioms chord_test

/-- Proposition 6.8 (prop:return), eq:return-root. Each coordinate
of the displayed vector is polynomial in the flattened Jacobian,
metric, scaled chord, radius and last parameter. -/
theorem residual_terms {m d : ℕ} {J : Point n → Point (d * m)}
    {M : Point n → Point (d * d)} {v : Point n → Point d} {u : Point n → Point m}
    (hj : Tuple J) (hM : Tuple M) (hv : Tuple v) (hr : Term R) (hu : Tuple u) :
    Tuple (fun t ↦ (2 : ℝ) • toEuclideanLin (unflat d m (J t))ᵀ
        (toEuclideanLin (unflat d d (M t)) (v t)) -
      (1 - R t ^ 2 - ⟪v t, toEuclideanLin (unflat d d (M t)) (v t)⟫) • u t) := by
  let a := fun t ↦ toEuclideanLin (unflat d d (M t)) (v t)
  have ha : Tuple a := action_terms hM hv
  have ht : Tuple (fun t ↦ toEuclideanLin (unflat d m (J t))ᵀ (a t)) := by
    intro i
    exact Term.sum (p := fun l t ↦ J t (finProdFinEquiv (l,i)) * a t l)
      (fun l ↦ (hj _).mul (ha l))
  have hb := ((Formula.const 1).sub hr.sq).sub (ProfileJet.inner_term hv ha)
  exact fun i ↦ ((Formula.const 2).mul (ht i)).sub (hb.mul (hu i))

#print axioms residual_terms

/-- Proposition 6.8 (prop:return), eq:return-root. Substitute the
definable Jacobian and the metric at the base position. -/
theorem equation_test (hm : 1 ≤ C.m) (hn : 0 < n) (hξ : Tuple ξ)
    (hp : Tuple p) (hr : Term R) (hw : Tuple w) :
    Test C.S (fun t ↦ ξ t ∈ C.U ∧
      (2 : ℝ) • toEuclideanLin (jacobian C.P (ξ t))ᵀ
        (toEuclideanLin (C.M (C.P (ξ t))) (w t)) -
      (1 - R t ^ 2 - ⟪w t,toEuclideanLin (C.M (C.P (ξ t))) (w t)⟫) • p t = 0) := by
  let d := (dim C.m C.k).val
  let a := d * C.m
  let b := d * d
  have hd := (dim C.m C.k).pos
  obtain ⟨hc,hP⟩ := Barrier.NoReturn.position C.toNormal
  have hJ := RankAux.jacobian_def hd C.base.1 hP (hc.of_le (by decide))
  have hM : C.S.DefMap C.U (flatten ∘ (C.M ∘ C.P)) :=
    RankAux.compose_def hd hP (F := flatten ∘ C.M) C.flow.definableM C.position.1
  have ht : Test C.S (fun t ↦ ∃ j : Point a, (ξ t ∈ C.U ∧ j = flatten (jacobian C.P (ξ t))) ∧
      ∃ m : Point b, (ξ t ∈ C.U ∧ m = flatten (C.M (C.P (ξ t)))) ∧
        (2 : ℝ) • toEuclideanLin (unflat d C.m j)ᵀ (toEuclideanLin (unflat d d m) (w t)) -
        (1 - R t ^ 2 - ⟪w t,toEuclideanLin (unflat d d m) (w t)⟫) • p t = 0) := by
    apply exists_point hn (Nat.mul_pos hd hm)
    have h₁ := Nat.add_pos_left hn a
    apply (graph hJ h₁ hm (hξ.lift a) (second _ _)).conj
    apply exists_point h₁ (Nat.mul_pos hd hd)
    have h₂ := Nat.add_pos_left h₁ b
    apply (graph hM h₂ hm ((hξ.lift a).lift b) (second _ _)).conj
    exact (residual_terms (m := C.m) (d := d) ((second n a).lift b) (second _ b)
      ((hw.lift a).lift b) ((hr.lift a).lift b) ((hp.lift a).lift b)).eq
        (fun _ ↦ Formula.const 0) C.S
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,_,⟨_,rfl⟩,he⟩
    rw [unflat_flatten,unflat_flatten] at he
    exact ⟨hx,he⟩
  · rintro ⟨hx,he⟩
    exact ⟨_,⟨hx,rfl⟩,_,⟨hx,rfl⟩,by rw [unflat_flatten,unflat_flatten]; exact he⟩

#print axioms equation_test

/-- Proposition 6.8 (prop:return), the full root relation including
the strict distance bound and both base memberships. -/
theorem root_set_test (hm : 1 ≤ C.m) (hn : 0 < n) (hξ : Tuple ξ)
    (hh : Term h) (hp : Tuple p) (hr : Term R) (hx : Tuple x) :
    Test C.S (fun t ↦ (ξ t, h t, p t) ∈ rootParameters C ∧
      x t ∈ rootSet C (ξ t, h t, p t) (R t)) := by
  let d := (dim C.m C.k).val
  have ht : Test C.S (fun t ↦ ∃ u : Point d,
      ((ξ t,h t,p t) ∈ rootParameters C ∧ x t ∈ C.U ∧
        u = rootChord C (ξ t,h t,p t) (x t)) ∧ ξ t ∈ C.U ∧
      (2 : ℝ) • toEuclideanLin (jacobian C.P (ξ t))ᵀ (toEuclideanLin (C.M (C.P (ξ t))) u) -
        (1 - R t ^ 2 - ⟪u,toEuclideanLin (C.M (C.P (ξ t))) u⟫) • p t = 0) := by
    apply exists_point hn (dim C.m C.k).pos
    have hl := Nat.add_pos_left hn d
    exact (chord_test C hm hl (hξ.lift d) (hh.lift d) (hx.lift d) (second n d)
      (fun t ↦ p (fstCoord n d t))).conj
      (equation_test C hm hl (hξ.lift d) (hp.lift d) (hr.lift d) (second n d))
  apply iff_test ((InverseGraph.norm_lt_test hh (hx.sub hξ) C.S).conj ht)
  intro t
  constructor
  · rintro ⟨h₀,_,⟨hu,hx',rfl⟩,_,he⟩
    exact ⟨hu,hx',h₀,he⟩
  · rintro ⟨hu,hx',h₀,he⟩
    exact ⟨h₀,_,⟨hu,hx',rfl⟩,hu.1,he⟩

#print axioms root_set_test

end DefinableGradient.Polar.Exclusion

