module

public import DefinableGradient.LiftRowsNorm

/-! # The two sample identities in the lifted coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-sample). The projected vector
has the prescribed horizontal and scalar components. -/
theorem projected (hy : y ∈ cylinder C.U (Ioi 0)) (v : Point (C.m + 1)) :
    let w := toEuclideanLin (C.proj y) v
    base w = Lift.last y • base v - Lift.last v • base y ∧ Lift.last w = Lift.last v := by
  intro w
  have hp : pair (base v) (Lift.last v) = v := (splitHomeo C.m).apply_symm_apply _
  have he := C.action y hy (base v) (Lift.last v)
  rw [hp] at he
  unfold w
  rw [he]
  exact Annulus.projections _ _

/-- Lemma 4.11 (nri:pk:lift, eq:lift-sample). Evaluate A at the
projected vector for an arbitrary observation point z. -/
theorem sample (hy : y ∈ cylinder C.U (Ioi 0)) (v : Point (C.m + 1))
    (i : Fin C.q) (z : Point (C.m + 1)) :
    functional C i z (toEuclideanLin (C.proj y) v) =
      dObs C.f i z (Lift.last y • horizontal (base v) +
        Lift.last v • (z - horizontal (base y))) := by
  have h := projected C hy v
  rw [action,h.1,h.2,map_sub,map_smul,map_smul,smul_sub]
  congr 1
  abel

/-- Lemma 4.11 (nri:pk:lift, eq:lift-two-samples). Joint annular
bounds on the height, displacement at z=y, and the scaled height. -/
theorem annular (hy : y ∈ C.annulus) :
    y ∈ C.O ∧ y ∈ cylinder C.U (Ioi 0) ∧ C.u y ∈ Icc (3 / 5 : ℝ) (9 / 10) ∧
    Lift.last y ≤ C.a (base y) ∧ ‖displacement C (base y) y‖ ≤ 1 := by
  have ho := C.obsDomain.2.2.2.2 hy
  have hv := C.obsDomain.1 ho
  rw [C.annulus_eq] at hy
  have hu : C.u y ∈ Icc (3/5 : ℝ) (9/10) := hy.2
  have ha := C.width.2.1 _ hv.1
  have hs : 0 < Lift.last y := hv.2
  have hr := C.ratio y hv
  have hl : C.u y ≤ 1 := hu.2.trans (by norm_num)
  refine ⟨ho,hv,hu,?_,?_⟩
  · rw [hr,inv_mul_le_iff₀ ha,mul_one] at hl
    exact hl
  have he : y - horizontal (base y) = concatenate (0 : Point C.m)
      (singletonCoord (Lift.last y)) := by
    have hp : pair (base y) (Lift.last y) = y := (splitHomeo C.m).apply_symm_apply _
    change y - concatenate (base y) (0 : Point 1) = _
    conv_lhs => lhs; rw [← hp]
    rw [pair,Fourth.cat_sub,sub_self,sub_zero]
  have hn : ‖y - horizontal (base y)‖ = Lift.last y := by
    rw [he,← sq_eq_sq₀ (norm_nonneg _) hs.le,Fourth.norm_cat,norm_zero]
    change (0 : ℝ)^2 + ‖Barrier.scalarIsometry (Lift.last y)‖^2 = _
    rw [Barrier.scalarIsometry.norm_map,Real.norm_of_nonneg hs.le]
    ring
  rw [displacement,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,hn,← hr]
  exact hl

/-- Lemma 4.11 (nri:pk:lift, eq:lift-two-samples). Sampling at y
collapses the projected vector inside Df to s times the test vector. -/
theorem self_sample (hy : y ∈ C.annulus) (v : Point (C.m + 1)) (i : Fin C.q) :
    Lift.last y * |dObs C.f i y v| =
      |functional C i y (toEuclideanLin (C.proj y) v)| := by
  have hv := (annular C hy).2.1
  have he : Lift.last y • horizontal (base v) +
      Lift.last v • (y - horizontal (base y)) = Lift.last y • v := by
    ext j
    cases j using Fin.lastCases with
    | last =>
      have ht (w : Point C.m) : horizontal w (Fin.last C.m) = 0 :=
        (Annulus.projections w 0).2
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,ht,smul_eq_mul,Lift.last]
      ring
    | cast j =>
      have ht (w : Point (C.m + 1)) : horizontal (base w) j.castSucc = w j.castSucc :=
        congrArg (fun b : Point C.m ↦ b j) (Annulus.projections (base w) 0).1
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,ht,sub_self,smul_zero,add_zero]
  rw [sample C hv,he,map_smul,smul_eq_mul,abs_mul,abs_of_pos (show 0 < Lift.last y from hv.2)]

#print axioms projected
#print axioms sample
#print axioms annular
#print axioms self_sample

end DefinableGradient.Lift.Sample
