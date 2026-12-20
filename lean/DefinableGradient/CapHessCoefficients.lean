module

public import DefinableGradient.CapHessPolynomial

/-! # Definable substitution of the covector and scalar term -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Boundary
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp Levels.Choice
variable {S : OMinimal} {n : ℕ+} {ρ Y θ : ℝ} {U 𝓣 O D G B μ ν N N' Θ V}
  (H : SignData S n ρ Y θ U 𝓣 O D G B μ ν N N' Θ V)
local notation "m" => n.val
local notation "X" => Point n × ℝ
local notation "q" => (n.val * n.val)
open FrameCalc
variable {k : ℕ} {x : Point k → Point (n.val + 1)}
  {g a b : Point k → Point (n.val * n.val)}
include H

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-sign-test).
Insert μ and ν from their graphs over the given cylinder,
then project away their values and the witness. -/
theorem coefficients (e : ℝ) (hk : 0 < k) (hx : Tuple x)
    (hg : Tuple g) (ha : Tuple a) (hb : Tuple b) :
    Test S (fun i ↦ x i ∈ Endpoint.tube (j := n) O ρ ∧
      ∃ v, witness Y θ e (unflat m m (g i)) (unflat m m (a i)) (unflat m m (b i))
        (μ (readPair (x i))) (ν (readPair (x i))) v) := by
  have ho := (H.family.members _ H.mem).2
  have hμ := H.definableMu
  have hν := H.definableNu
  rw [H.domain] at hμ hν
  have hu := (Endpoint.packed (j := n) (l := n) ho hμ).2
  have hν' : S.DefScalar (Endpoint.tube (j := n) O ρ) (ν ∘ readPair) :=
    (Endpoint.packed (j := n) (l := 1) ho hν).2
  let A := Endpoint.tube (j := n) O ρ
  have h : Test S (fun i ↦ ∃ u : Point n,
      (x i ∈ A ∧ u = μ (readPair (x i))) ∧ ∃ t : ℝ,
      (x i ∈ A ∧ t = ν (readPair (x i))) ∧
      ∃ v, witness Y θ e (unflat m m (g i)) (unflat m m (a i)) (unflat m m (b i)) u t v) := by
    apply exists_point hk n.pos
    have hk' := Nat.add_pos_left hk m
    refine (graph hu hk' (Nat.succ_pos _) (hx.lift m) (second k m)).conj ?_
    apply exists_real hk'
    have hl := Nat.succ_pos (k+m)
    refine (scalar hν' hl (Nat.succ_pos _) ((hx.lift m).lift 1) (second _ 1 0)).conj ?_
    apply exists_point hl n.pos
    exact witness_test S H.bound H.threshold e
      (Terms.unpack (((hg.lift m).lift 1).lift m))
      (Terms.unpack (((ha.lift m).lift 1).lift m))
      (Terms.unpack (((hb.lift m).lift 1).lift m))
      (((second k m).lift 1).lift m) ((second _ 1 0).lift m) (second _ m)
  apply iff_test h
  intro i
  constructor
  · rintro ⟨_,⟨hi,rfl⟩,_,⟨_,rfl⟩,hw⟩
    exact ⟨hi,hw⟩
  · rintro ⟨hi,hw⟩
    exact ⟨_,⟨hi,rfl⟩,_,⟨hi,rfl⟩,hw⟩

#print axioms coefficients

end DefinableGradient.Cap.Boundary
