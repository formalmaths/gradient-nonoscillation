module

public import DefinableGradient.QuadraticBoundsBase
public import DefinableGradient.QuadraticFields
public import DefinableGradient.QuadraticSelectTests

/-! # Continuous choices of K and δ for the quadratic base-derivative bound -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Generic Cover NormalChart

variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)} {D : Set (Point (m + k.val))}
  {ε width : Point m → ℝ} {G : Point (m + k.val) → ℝ}

/-- Lemma 2.55 (nri:s2:quadratic), the finite upper bound and positive
radius have a definable joint graph of admissible pairs. -/
theorem upper_pair_def (h : Data S m k U D G) (he : Positive S U ε) (hw : S.DefScalar U width)
    (hball : ∀ x ∈ U, width x ∈ Ioc (0 : ℝ) 1 ∧
      ∀ y : Point k, ‖y‖ ≤ width x → concatenate x y ∈ D) :
    Fibers S (UpperPair U width ε (baseNorm G) (vertGrad G)) := by
  let x := first m 2
  let K := second m 2 0
  let δ := second m 2 1
  have hn : 0 < m + 2 := Nat.add_pos_right _ (by decide)
  have habove := above_test hn k.pos hw he.1 h.fields.2.1 h.fields.2.2.2
    (fun x hx ↦ (hball x hx).1.1) (fun x hx ↦ (hball x hx).2) x K
  have hwidth := ScalarCounts.value_test hn hw x δ
  apply iff_test (hwidth.conj (((Formula.const 0).lt K S).conj habove.neg))
  intro z
  constructor
  · rintro ⟨⟨hx,hδ⟩,hp,hn⟩
    exact ⟨hx,hp,hδ,fun hh ↦ hn ⟨hx,hh⟩⟩
  · rintro ⟨hx,hp,hδ,hn⟩
    exact ⟨⟨hx,hδ⟩,hp,fun hh ↦ hn hh.2⟩

/-- Lemma 2.55 (nri:s2:quadratic). Off the bad set,
choose positive continuous definable coefficients on a dense open base.
At the zero section use the vanishing derivative; at every other point
multiply the finite quotient bound by its positive squared denominator. -/
theorem quadratic_of_bad_small (h : Data S m k U D G) (he : Positive S U ε)
    (hw : S.DefScalar U width)
    (hball : ∀ x ∈ U, width x ∈ Ioc (0 : ℝ) 1 ∧
      ∀ y : Point k, ‖y‖ ≤ width x → concatenate x y ∈ D)
    (hE : S.DefSet (bad U width ε (baseNorm G) (vertGrad G)))
    (hs : dimension (bad U width ε (baseNorm G) (vertGrad G)) < (m : EReal)) :
    ∃ V ⊆ U, IsOpen V ∧ S.DefSet V ∧
      ∃ K δ, Positive S V K ∧ Positive S V δ ∧ dimension (U \ V) < (m : EReal) ∧
        ∀ b ∈ V, ∀ y : Point k, ‖y‖ < δ b → concatenate b y ∈ D ∧
          ‖fderiv ℝ (fun z ↦ G (concatenate z y)) b‖ ≤
            ε b * ‖gradient (fun v ↦ G (concatenate b v)) y‖ ^ 2 + K b * ‖y‖ ^ 2 := by
  obtain ⟨V,hVE,ho,hd,hs',f,hf,hc,hgood⟩ :=
    smooth_upper_pair h.base.1 h.base.2 hE hs (upper_pair_def h he hw hball)
  have hVU : V ⊆ U := hVE.trans sdiff_subset
  have hcoord (i : Fin 2) : S.DefScalar V (fun x ↦ f x i) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact RankAux.point_def S V _
    exact RankAux.coord_def hm (by decide) hf i
  have hcont (i : Fin 2) : ContinuousOn (fun x ↦ f x i) V :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp_continuousOn hc
  refine ⟨V,hVU,ho,hd,fun x ↦ f x 0,fun x ↦ f x 1,⟨hcoord 0,hcont 0,fun x hx ↦
      (hgood x hx).2.1⟩,⟨hcoord 1,hcont 1,?_⟩,hs',?_⟩
  · intro x hx
    change 0 < f x 1
    rw [(hgood x hx).2.2.1]
    exact (hball x (hVU hx)).1.1
  · intro x hx y hy
    obtain ⟨hU,_,hδ,hbound⟩ := hgood x hx
    have hyr : ‖y‖ ≤ width x := hy.le.trans_eq hδ
    refine ⟨(hball x hU).2 y hyr,?_⟩
    rcases eq_or_ne y 0 with rfl | hn
    · rw [zero_section_fderiv h hU,norm_zero]
      positivity [(he.2.2 x hU).le,(hgood x hx).2.1.le]
    · have hpos := norm_pos_iff.mpr hn
      have hle : quotient ε (baseNorm G) (vertGrad G) x y ≤ f x 0 :=
        le_of_not_gt fun hh ↦ hbound ⟨y,hpos,hyr,hh⟩
      have hmul := (div_le_iff₀ (sq_pos_of_pos hpos)).mp hle
      rw [baseNorm_cat,vertGrad_cat] at hmul
      linarith

#print axioms upper_pair_def
#print axioms quadratic_of_bad_small
end DefinableGradient.Barrier
