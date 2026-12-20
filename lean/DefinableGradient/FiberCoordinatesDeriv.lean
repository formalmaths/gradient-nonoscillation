module

public import DefinableGradient.FiberCoordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Horizontal and vertical restrictions of the coordinate differences -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open NormalChart OMinimal

variable {m k : ℕ} {g : Point (m + 1) → ℝ} {z : Point m} {s : ℝ}
  {f : Point (m + 1) → Point k} {h : Point m → Point k}

/-- Lemma 2.53 (nri:s2:diff), the affine horizontal inclusion is smooth. -/
theorem horizontal_smooth (s : ℝ) :
    ContDiff ℝ 1 (fun z : Point m ↦ concatenate z (singletonCoord s)) :=
  (unpack m 1).symm.contDiff.comp (contDiff_id.prodMk contDiff_const)

/-- Lemma 2.53 (nri:s2:diff), the affine vertical inclusion is smooth. -/
theorem vertical_smooth (z : Point m) :
    ContDiff ℝ 1 (fun s : ℝ ↦ concatenate z (singletonCoord s)) := by
  have hc : ContDiff ℝ 1 singletonCoord := contDiff_euclidean.mpr fun _ ↦ contDiff_id
  exact (unpack m 1).symm.contDiff.comp (contDiff_const.prodMk hc)

/-- Lemma 2.53 (nri:s2:diff), the joint horizontal directional
derivative equals the directional derivative with s held fixed. -/
theorem horizontal_direction (hg : DifferentiableAt ℝ g (concatenate z (singletonCoord s)))
    (e : Point m) :
    fderiv ℝ g (concatenate z (singletonCoord s)) (concatenate e (0 : Point 1)) =
      fderiv ℝ (fun y ↦ g (concatenate y (singletonCoord s))) z e := by
  let L := (unpack m 1).symm.toContinuousLinearMap
  have hd := L.hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (singletonCoord s) z))
  exact (congrArg (fun T : Point m →L[ℝ] ℝ ↦ T e)
    (hg.hasFDerivAt.comp z hd).fderiv).symm

/-- Lemma 2.53 (nri:s2:diff), the joint vertical derivative equals the
ordinary derivative along the fixed fiber. -/
theorem vertical_direction (hg : DifferentiableAt ℝ g (concatenate z (singletonCoord s))) :
    fderiv ℝ g (concatenate z (singletonCoord s)) (concatenate (0 : Point m) (singletonCoord 1)) =
      deriv (fun t ↦ g (concatenate z (singletonCoord t))) s := by
  have hsingle : HasDerivAt singletonCoord (singletonCoord 1) s := by
    have he : singletonCoord = fun t : ℝ ↦ t • singletonCoord 1 := by
      funext t
      ext i
      simp [singletonCoord]
    rw [he]
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (singletonCoord 1))
  have hd := (unpack m 1).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk hsingle)
  exact (hg.hasFDerivAt.comp_hasDerivAt s hd).deriv.symm

/-- Lemma 2.53 (nri:s2:diff), horizontal differentiation subtracts the
Jacobian of h and takes the ith coordinate. -/
theorem horizontal_coordDiff (hf : DifferentiableAt ℝ f (concatenate z (singletonCoord s)))
    (hh : DifferentiableAt ℝ h z) (i : Fin k) (e : Point m) :
    fderiv ℝ (fun y ↦ coordDiff f h i (concatenate y (singletonCoord s))) z e =
      ((fderiv ℝ (fun y ↦ f (concatenate y (singletonCoord s))) z - fderiv ℝ h z) e) i := by
  let π := (EuclideanSpace.proj i : Point k →L[ℝ] ℝ)
  have hd : DifferentiableAt ℝ (fun y ↦ f (concatenate y (singletonCoord s))) z :=
    hf.comp z ((horizontal_smooth s).differentiable one_ne_zero z)
  have he := ((π.hasFDerivAt.comp z hd.hasFDerivAt).sub
    (π.hasFDerivAt.comp z hh.hasFDerivAt)).fderiv
  have he' := congrArg (fun T : Point m →L[ℝ] ℝ ↦ T e) he
  simp only [coordDiff,fstCoord_concat]
  exact he'

/-- Lemma 2.53 (nri:s2:diff), vertical differentiation of the fixed-base
difference leaves precisely the ith coordinate of the fiber derivative. -/
theorem vertical_coordDiff (hf : DifferentiableAt ℝ f (concatenate z (singletonCoord s)))
    (i : Fin k) :
    deriv (fun t ↦ coordDiff f h i (concatenate z (singletonCoord t))) s =
      deriv (fun t ↦ f (concatenate z (singletonCoord t))) s i := by
  let π := (EuclideanSpace.proj i : Point k →L[ℝ] ℝ)
  have hd : DifferentiableAt ℝ (fun t ↦ f (concatenate z (singletonCoord t))) s :=
    hf.comp s ((vertical_smooth z).differentiable one_ne_zero s)
  have he := ((π.hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).sub_const (h z i)).deriv
  simp only [coordDiff,fstCoord_concat]
  exact he

#print axioms horizontal_smooth
#print axioms vertical_smooth
#print axioms horizontal_direction
#print axioms vertical_direction
#print axioms horizontal_coordDiff
#print axioms vertical_coordDiff
end DefinableGradient.Unary
