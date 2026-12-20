module

public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.FrameSmooth
public import DefinableGradient.Frontier

/-! # Positive lower limits of signed fiberwise derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Unary
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {m k : ℕ} {W : Set (Point m)} {O : Set (Point (m + 1))}
  {width : Point m → ℝ} {d : Point (m + 1) → ℝ}

/-- Lemma 2.53 (nri:s2:diff), the set in equation nri:s2:exception,
written using the positive lower threshold of the right germ. -/
def exceptional (W : Set (Point m)) (σ : ℝ) (d : Point (m + 1) → ℝ) : Set (Point m) :=
  {x ∈ W | ∃ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ε ≤ σ * d (concatenate x (singletonCoord s))}

/-- Lemma 2.53 (nri:s2:diff), comparison with the original extended-real
liminf, including a signed derivative tending to positive infinity. -/
theorem exceptional_iff_liminf {x : Point m} {σ : ℝ} :
    x ∈ exceptional W σ d ↔ x ∈ W ∧ (0 : EReal) <
      liminf (fun s : ℝ ↦ ((σ * d (concatenate x (singletonCoord s)) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e,he,h⟩
    exact (EReal.coe_pos.mpr he).trans_le (le_liminf_of_le (by isBoundedDefault)
      (h.mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs))
  · intro h
    obtain ⟨e,he,hh⟩ := EReal.exists_between_coe_real h
    refine ⟨e,EReal.coe_pos.mp he,?_⟩
    exact (eventually_lt_of_lt_liminf hh).mono fun _ hs ↦ (EReal.coe_lt_coe_iff.mp hs).le

/-- Lemma 2.53 (nri:s2:diff), simultaneous choices of a positive lower
bound and a positive length of interval inside the differentiability strip. -/
def Thresholds (W : Set (Point m)) (O : Set (Point (m + 1))) (width : Point m → ℝ)
    (d : Point (m + 1) → ℝ) (σ : ℝ) (x : Point m) (e c : ℝ) : Prop :=
  (x ∈ W ∧ c ≤ width x) ∧ 0 < e ∧ 0 < c ∧ ∀ s ∈ Ioo 0 c,
    concatenate x (singletonCoord s) ∈ O ∧ e ≤ σ * d (concatenate x (singletonCoord s))

/-- Lemma 2.53 (nri:s2:diff), the first-order formula for the threshold
relation. The derivative is tested only on its definable graph over O. -/
theorem thresholds_test (hm : 0 < m) (hk : 0 < k) (hwdef : S.DefScalar W width)
    (hd : S.DefScalar O d) (σ : ℝ) {x : Point k → Point m} {e c : Point k → ℝ}
    (hx : Tuple x) (he : Term e) (hc : Term c) :
    Test S (fun w ↦ Thresholds W O width d σ (x w) (e w) (c w)) := by
  have hw : Test S (fun w ↦ x w ∈ W ∧ c w ≤ width (x w)) := by
    have t := exists_real hk (P := fun w a ↦ (x w ∈ W ∧ a = width (x w)) ∧ c w ≤ a)
      ((scalar hwdef (Nat.succ_pos _) hm (hx.lift 1) (second k 1 0)).conj
        ((hc.lift 1).le (second k 1 0) S))
    exact iff_test t fun w ↦ ⟨fun ⟨_,⟨h₁,ha⟩,h₂⟩ ↦ ⟨h₁,ha ▸ h₂⟩,
      fun ⟨h₁,h₂⟩ ↦ ⟨_,⟨h₁,rfl⟩,h₂⟩⟩
  refine hw.conj (((Formula.const 0).lt he S).conj (((Formula.const 0).lt hc S).conj ?_))
  apply all_reals hk
  refine both (((Formula.const 0).lt (second k 1 0) S).conj ((second k 1 0).lt (hc.lift 1) S)) ?_
  let z := fun w : Point (k + 1) ↦ concatenate (x (fstCoord k 1 w)) (singletonCoord (last k 1 w 0))
  have hz : Tuple z := (hx.lift 1).cat (second k 1 0).single
  have t := exists_real (Nat.succ_pos k)
    (P := fun w v ↦ (z w ∈ O ∧ v = d (z w)) ∧ e (fstCoord k 1 w) ≤ σ * v)
    ((scalar hd (Nat.succ_pos _) (Nat.succ_pos m) (hz.lift 1) (second (k + 1) 1 0)).conj
      (((he.lift 1).lift 1).le ((Formula.const σ).mul (second (k + 1) 1 0)) S))
  exact iff_test t fun w ↦ ⟨fun ⟨_,⟨hh,ha⟩,hh'⟩ ↦ ⟨hh,ha ▸ hh'⟩,
    fun ⟨hh,hh'⟩ ↦ ⟨_,⟨hh,rfl⟩,hh'⟩⟩

#print axioms exceptional
#print axioms exceptional_iff_liminf
#print axioms Thresholds
#print axioms thresholds_test

end DefinableGradient.Unary
