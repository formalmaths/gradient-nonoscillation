module

public import DefinableGradient.ReturnExclusionWitnessSpeed

/-! # Actual cap energies and the prescribed graph signs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open Bands Levels.Choice Levels.EnergyBands ScalarCounts
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
variable {ν : Point D.C.k × ℝ} {W₆ W₈ W₉ : Set (Point D.C.m)}
    {O : Set (Point (D.C.m + 1))} {a : Point D.C.m → ℝ}
    {g : Point D.C.m × ℝ → Point D.C.m × ℝ}
    {E : Fin 2 → Point D.C.m → ℝ} {𝒢 : Set (Point (D.C.m + 1) → ℝ)}
variable {n : ℕ} {y : Point n → Point (D.C.m + 1)} {z : Point n → Point D.C.k}
    {e r : Point n → ℝ}

/-- Proposition 6.8 (prop:return, nri:witness). The cap-level test
includes actual membership of z and evaluates f at that point. -/
theorem witness_level (hν : ν ∈ D.parameters)
    (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) (he : Term e) :
    Test D.C.S (fun t ↦ z t ∈ D.capAt ν ∩ D.dirs (y t) ∧ D.L.f (y t,z t) = e t) := by
  apply iff_test (Levels.Choice.level_test (Atlas.cap_level D hν) hn hy hz he)
  intro t
  constructor
  · rintro ⟨hd,ht⟩
    exact ⟨⟨hd.2.2,hd.1,hd.2.2.1⟩,ht⟩
  · rintro ⟨⟨hc,hd⟩,ht⟩
    exact ⟨⟨hd.1,hd.1.1,hc⟩,ht⟩

/-- Proposition 6.8 (prop:return, nri:witness). All graph values
are quantified only on O. Take the conjunction indexed by the
finite graph family, including the empty family. -/
theorem witness_signs (hO : D.C.S.DefSet O)
    (hG : 𝒢.Finite) (hd : ∀ G ∈ 𝒢, D.C.S.DefScalar O G)
    (σ : 𝒢 → SignValue) (hn : 0 < n) (hy : Tuple y) (he : Term e) :
    Test D.C.S (fun t ↦ y t ∈ O ∧ ∀ G : 𝒢, Real.sign (e t - G.val (y t)) = (σ G).val) := by
  let : Finite 𝒢 := hG.to_subtype
  have ht (G : 𝒢) : Test D.C.S (fun t ↦ ∃ b : ℝ,
      (y t ∈ O ∧ b = G.val (y t)) ∧ Real.sign (e t - b) = (σ G).val) := by
    apply exists_real hn
    exact (scalar (hd _ G.property) (Nat.succ_pos _) (Nat.succ_pos _) (hy.lift 1)
      (second n 1 0)).conj (ScalarCounts.sign_test ((he.lift 1).sub (second n 1 0)) D.C.S _)
  apply iff_test ((hy.mem hn (Nat.succ_pos _) hO).conj (Test.all _ ht))
  intro t
  apply and_congr_right
  intro h
  simp only [h,true_and,exists_eq_left]

/-- Proposition 6.8 (prop:return, nri:witness). Existentially
quantify the direction and its energy after imposing all tests. -/
theorem witness_point (hν : ν ∈ D.parameters)
    (hd : D.C.S.DefMap O (gradient (Lift.Annulus.quotient a)))
    (hO : D.C.S.DefSet O) (hG : 𝒢.Finite) (hg : ∀ G ∈ 𝒢, D.C.S.DefScalar O G)
    (i : Fin 2) (σ : 𝒢 → SignValue) (hn : 0 < n) (hy : Tuple y) (hr : Term r) :
    Test D.C.S (fun t ↦ y t ∈ O ∧ ∃ z ∈ D.capAt ν ∩ D.dirs (y t),
      0 < orientation i * witnessRate D a (y t) z ∧
      ‖D.L.Z (y t,z)‖ ≤ |witnessRate D a (y t) z| ∧
      orientation i * (D.L.f (y t,z) - r t) < 0 ∧
      ∀ G : 𝒢, Real.sign (D.L.f (y t,z) - G.val (y t)) = (σ G).val) := by
  have ht : Test D.C.S (fun t ↦ ∃ z : Point κ, ∃ e : ℝ,
      (z ∈ D.capAt ν ∩ D.dirs (y t) ∧ D.L.f (y t,z) = e) ∧
      (y t ∈ O ∧ z ∈ D.dirs (y t) ∧ 0 < orientation i * witnessRate D a (y t) z ∧
        ‖D.L.Z (y t,z)‖ ≤ |witnessRate D a (y t) z|) ∧
      orientation i * (e - r t) < 0 ∧
      y t ∈ O ∧ ∀ G : 𝒢, Real.sign (e - G.val (y t)) = (σ G).val) := by
    apply exists_point hn D.C.k.pos
    apply exists_real (Nat.add_pos_left hn _)
    have hn' := Nat.succ_pos (n + κ)
    have hy' := (hy.lift κ).lift 1
    have hz := (second n κ).lift 1
    have he := second (n + κ) 1 0
    exact (witness_level D hν hn' hy' hz he).conj
      ((witness_speed D hd i hn' hy' hz).conj
        ((((Formula.const _).mul (he.sub ((hr.lift κ).lift 1))).lt (Formula.const _) D.C.S).conj
          (witness_signs D hO hG hg σ hn' hy' he)))
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨z,_,⟨hz,rfl⟩,⟨ho,_,hv,hw⟩,he,_,hs⟩
    exact ⟨ho,z,hz,hv,hw,he,hs⟩
  · rintro ⟨ho,z,hz,hv,hw,he,hs⟩
    exact ⟨z,_,⟨hz,rfl⟩,⟨ho,hz.2,hv,hw⟩,he,ho,hs⟩

#print axioms witness_level
#print axioms witness_signs
#print axioms witness_point


end DefinableGradient.Polar.Exclusion
