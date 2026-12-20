module

public import DefinableGradient.CapTestMass

/-! # Unit and finite endpoints of the compactified trace -/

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

variable {r : ℝ}

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-end-norm). The unit endpoint locus. -/
theorem infinite_def (hr : r ∈ ({0,B.radius} : Set ℝ)) :
    B.C.S.DefSet (B.infEnd r) := by
  let d := (μ) + κ
  have hm := Nat.succ_pos B.C.m
  have hd : 0 < d := Nat.add_pos_left hm _
  have hh := (B.ends _ hr).2.2.2.2.2.2
  have ht : Test B.C.S (fun y ↦ ∃ h : Point d, (y ∈ B.O ∧ h = B.hEnd r y) ∧ ‖h‖^2 = 1^2) := by
    apply exists_point hm hd
    exact (graph hh (Nat.add_pos_left hm _) hm (first _ _) (second _ _)).conj
      ((second _ _).sq.eq (Formula.const (1^2)) B.C.S)
  apply iff_test ht
  intro i
  simp only [sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  exact ⟨fun ⟨_,⟨hi,h⟩,he⟩ ↦ ⟨hi,h ▸ he⟩,fun h ↦ ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-trace). Eliminate the
positive square root on the finite side, using the endpoint norm from 5.6. -/
theorem trace_def (hr : r ∈ ({0,B.radius} : Set ℝ)) :
    B.C.S.DefMap (B.O \ B.infEnd r) (fun b ↦ concatenate (B.vEnd r b) (B.pEnd r b)) := by
  let d := (μ) + κ
  let y := fstCoord μ d
  let x := last μ d
  have hm := Nat.succ_pos B.C.m
  have hd : 0 < d := Nat.add_pos_left hm _
  have hn := Nat.add_pos_left hm d
  have hh := (B.ends _ hr).2.2.2.2.2.2
  have ht : Test B.C.S (fun i ↦ ∃ h : Point d, (y i ∈ B.O ∧ h = B.hEnd r (y i)) ∧
      ∃ u : ℝ, 0 < u ∧ u^2 = 1 - ‖h‖^2 ∧ u • x i = h) := by
    apply exists_point hn hd
    apply Test.conj (graph hh (Nat.add_pos_left hn _) hm ((first _ _).lift _) (second _ _))
    apply exists_real (Nat.add_pos_left hn _)
    have hu := second (μ + d + d) 1 0
    have ha := (second (μ + d) d).lift 1
    have hb : Tuple (fun i ↦ last (μ + d + d) 1 i 0 • x (fstCoord _ d (fstCoord _ 1 i))) :=
      fun j ↦ hu.mul ((((second μ d).lift d).lift 1) j)
    exact ((Formula.const 0).lt hu B.C.S).conj
      ((hu.sq.eq ((Formula.const 1).sub ha.sq) B.C.S).conj (hb.eq ha B.C.S))
  apply map_of_test
  apply iff_test ht
  intro i
  change _ ↔ y i ∈ B.O \ B.infEnd r ∧ x i = concatenate (B.vEnd r (y i)) (B.pEnd r (y i))
  constructor
  · rintro ⟨_,⟨hi,rfl⟩,u,hu,he,hh'⟩
    have hl : ‖B.hEnd r (y i)‖ < 1 := by nlinarith [sq_pos_of_pos hu]
    refine ⟨⟨hi,fun h ↦ hl.ne h.2⟩,?_⟩
    rw [(B.trace r hr _ hi).1,Bands.decode,ite_eq_left hl,← he,Real.sqrt_sq hu.le,
      ← hh',inv_smul_smul₀ hu.ne']
  · rintro ⟨⟨hi,hn'⟩,he⟩
    have hl := lt_of_le_of_ne (recover_band_original B.toBand _ hi r hr).2.1
      (fun h ↦ hn' ⟨hi,h⟩)
    have hp : 0 < 1 - ‖B.hEnd r (y i)‖^2 := by nlinarith [norm_nonneg (B.hEnd r (y i))]
    refine ⟨_,⟨hi,rfl⟩,_,Real.sqrt_pos.mpr hp,Real.sq_sqrt hp.le,?_⟩
    rw [he,(B.trace r hr _ hi).1,Bands.decode,ite_eq_left hl,
      smul_inv_smul₀ (Real.sqrt_pos.mpr hp).ne']

#print axioms infinite_def
#print axioms trace_def

end DefinableGradient.Bands.Decision
