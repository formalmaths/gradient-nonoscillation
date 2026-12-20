module

public import DefinableGradient.NoReturnSpeed
public import DefinableGradient.NoReturnDN

/-! # The exact error factor on the base -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable {S : OMinimal} {m : ℕ} {U : Set (Point m)} {f g : Point m → ℝ}

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-error), products in K. -/
theorem mul_def (hf : S.DefScalar U f) (hg : S.DefScalar U g) :
    S.DefScalar U (fun x ↦ f x * g x) :=
  combine hf hg (fun a b t ↦ t = a * b) (fun a b t ↦ t.eq (a.mul b) S) (fun _ _ _ ↦ Iff.rfl)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-error), natural powers in the polynomial test. -/
theorem pow_term {x : Point m → ℝ} (hx : Term x) (n : ℕ) : Term (fun z ↦ x z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Formula.const (k := m) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hx

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-error). For positive a the desired t is determined
by t a ≥ 0 and (t a)^den = a^num. -/
theorem rational_def (hf : S.DefScalar U f) (hp : ∀ x ∈ U, 0 < f x)
    (β : ℚ) (hβ : 0 < β) : S.DefScalar U (fun x ↦ f x ^ ((β : ℝ) - 1)) := by
  apply combine hf hf (fun a _ t ↦ 0 ≤ t * a ∧ (t * a) ^ β.den = a ^ β.num.toNat)
    (fun a _ t ↦ ((Formula.const 0).le (t.mul a) S).conj
      ((pow_term (t.mul a) β.den).eq (pow_term a β.num.toNat) S))
  intro x hx t
  have ha := hp x hx
  have he : (β : ℝ) * β.den = β.num.toNat := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr β.den_ne_zero)]
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hβ.le)).symm
  have hr : (f x ^ (β : ℝ)) ^ β.den = f x ^ β.num.toNat := by
    rw [← Real.rpow_mul_natCast ha.le,he,Real.rpow_natCast]
  rw [Real.rpow_sub_one ha.ne',eq_div_iff ha.ne',← hr]
  have hn := Real.rpow_nonneg ha.le (β : ℝ)
  exact ⟨fun ⟨hl,h⟩ ↦ (pow_left_inj₀ hl hn β.den_ne_zero).mp h,
    fun h ↦ ⟨hn.trans_eq h.symm,congrArg (· ^ β.den) h⟩⟩

variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-error), exactly the function K of the manuscript. -/
def err (b : Point C.m) :=
  1 + speed C b * ‖C.N b‖ * (C.L * ‖C.P b‖ ^ ((C.β : ℝ)-1) * ‖C.N b‖ * speed C b +
    ‖C.M (C.P b)‖ * ‖fderiv ℝ C.N b‖)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-error), regularity and lower bound on O. -/
theorem err_data : C.S.DefScalar (base C) (err C) ∧ ContinuousOn (err C) (base C) ∧
    ∀ b ∈ base C, 1 ≤ err C b := by
  obtain ⟨hv,hvc,hv₁⟩ := speed_data C
  have hd := (dim C.m C.k).pos
  have ho := (domain C).2.1
  have hs : base C ⊆ C.U := inter_subset_left
  have hp : ∀ b ∈ base C, 0 < ‖C.P b‖ := fun _ h ↦ norm_pos_iff.mpr h.2.2
  refine ⟨?_,?_,?_⟩
  · have hn := restrict one_pos (op_def hd C.k.pos C.frame.2) ho hs
    have hr := rational_def (restrict one_pos (length_def hd (position C).2) ho hs)
      hp C.β C.flow.hβ.1
    have hm : C.S.DefScalar (base C) (fun b ↦ ‖C.M (C.P b)‖) :=
      restrict one_pos (op_def (N := C.M ∘ C.P) hd hd
        (RankAux.compose_def hd (position C).2 C.flow.definableM C.position.1)) ho hs
    have hj := restrict one_pos (dn_def hd C.k.pos C.base.1 C.frame.1 C.frame.2) ho hs
    exact sum_def (const_def hv 1) (mul_def (mul_def hv hn)
      (sum_def (mul_def (mul_def (mul_def (const_def hv C.L) hr) hn) hv) (mul_def hm hj)))
  · have hn := (C.frame.1.continuousOn.mono hs).norm
    have hj := ((C.frame.1.continuousOn_fderiv_of_isOpen C.base.1 le_rfl).mono hs).norm
    have hm := ((C.flow.continuousM.comp (position C).1.continuousOn C.position.1).mono hs).norm
    have hr := ((position C).1.continuousOn.mono hs).norm.rpow_const
      (p := (C.β : ℝ)-1) (fun b hb ↦ Or.inl (hp b hb).ne')
    exact continuousOn_const.add ((hvc.mul hn).mul
      ((((continuousOn_const.mul hr).mul hn).mul hvc).add (hm.mul hj)))
  intro b hb
  have hV := zero_le_one.trans (hv₁ b hb).1
  have hL := C.flow.hL
  unfold err
  exact le_add_of_nonneg_right (by positivity)

#print axioms mul_def
#print axioms pow_term
#print axioms rational_def
#print axioms err
#print axioms err_data

end DefinableGradient.Barrier.NoReturn
