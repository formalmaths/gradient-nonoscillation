module

public import DefinableGradient.CapTestGraph

/-! # Definable thresholds of the cap metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Decision
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)

open Polar

variable {n : ℕ} {y : Point n → Point (B.C.m + 1)} {z : Point n → Point B.C.k}
    {t : Point n → ℝ}

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-metric). The graph of the
metric cost, clearing only the nonzero squared radius. -/
theorem cost_test {v : Point n → Point μ} (hn : 0 < n) (hy : Tuple y)
    (hv : Tuple v) (hz : Tuple z) (ht : Term t) :
    Test B.C.S (fun i ↦ y i ∈ B.C.polarDomain ∧ t i = B.cost (y i) (v i) (z i)) := by
  let d := (μ) * (μ)
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hg : B.C.S.DefMap B.C.polarDomain (fun b ↦ flatten (B.L.gbar b)) :=
    Polar.Comparison.metric_def B.C B.L
  have h : Test B.C.S (fun i ↦ ∃ a : Point d,
      (y i ∈ B.C.polarDomain ∧ a = flatten (B.L.gbar (y i))) ∧
      (t i - ⟪v i,toEuclideanLin (unflat μ μ a) (v i)⟫) * (y i (Fin.last B.C.m))^2 =
        ‖z i‖^2) := by
    apply exists_point hn hd
    have hm := Nat.add_pos_left hn d
    exact (graph hg hm (Nat.succ_pos _) (hy.lift d) (second _ _)).conj
      ((((ht.lift d).sub (ProfileJet.inner_term (hv.lift d)
        (action_terms (second n d) (hv.lift d)))).mul
        ((hy.lift d) (Fin.last B.C.m)).sq).eq (hz.lift d).sq B.C.S)
  apply iff_test h
  intro i
  have he (hi : y i ∈ B.C.polarDomain) :
      (t i - ⟪v i,toEuclideanLin (B.L.gbar (y i)) (v i)⟫) * (y i (Fin.last B.C.m))^2 =
        ‖z i‖^2 ↔ t i = B.cost (y i) (v i) (z i) := by
    have hp := (Polar.Comparison.radius_data B.C B.L).2.1 _ hi
    rw [← B.L.radius _ hi,CapData.cost,_root_.zpow_neg,zpow_ofNat,← div_eq_inv_mul,
      ← eq_div_iff (pow_ne_zero 2 hp.ne'),sub_eq_iff_eq_add']
  constructor
  · rintro ⟨_,⟨hi,rfl⟩,hh⟩
    rw [unflat_flatten] at hh
    exact ⟨hi,(he hi).mp hh⟩
  · rintro ⟨hi,hh⟩
    exact ⟨_,⟨hi,rfl⟩,by rw [unflat_flatten]; exact (he hi).mpr hh⟩

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-end-test). Evaluate the
cost at the actual direction using the inverse metric and the two
gradient blocks from 4.7. -/
theorem mass_test (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) (ht : Term t) :
    Test B.C.S (fun i ↦ z i ∈ B.dirs (y i) ∧ t i = B.mass (y i) (z i)) := by
  let d := (μ) * (μ)
  let D := Atlas.ambient B.toCapData
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h : Test B.C.S (fun i ↦ z i ∈ B.dirs (y i) ∧ ∃ a : Point d,
      (y i ∈ B.C.polarDomain ∧ a = flatten (B.L.gbar (y i))⁻¹) ∧
      (y i ∈ B.C.polarDomain ∧ t i = B.cost (y i)
        (toEuclideanLin (unflat μ μ a) (B.L.q (y i,z i))) (B.L.p (y i,z i)))) := by
    apply Control.with_blocks B (P := fun i q p ↦ ∃ a : Point d,
      (y i ∈ B.C.polarDomain ∧ a = flatten (B.L.gbar (y i))⁻¹) ∧
      (y i ∈ B.C.polarDomain ∧ t i = B.cost (y i) (toEuclideanLin (unflat μ μ a) q) p))
      hn hy hz
    intro l q p hq hp
    apply exists_point (Nat.add_pos_left hn _) hd
    have hm := Nat.add_pos_right (n+l) hd
    exact (inverse_test D hm ((hy.lift l).lift d) (second _ _)).conj
      (cost_test B hm ((hy.lift l).lift d) (action_terms (second _ _) (hq.lift d))
        (hp.lift d) ((ht.lift l).lift d))
  apply iff_test h
  intro i
  apply and_congr_right
  intro hs
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,he⟩
    rw [unflat_flatten] at he
    exact he
  · intro he
    exact ⟨_,⟨hs.1.1,rfl⟩,hs.1.1,by rw [unflat_flatten]; exact he⟩

#print axioms cost_test
#print axioms mass_test

end DefinableGradient.Bands.Decision
