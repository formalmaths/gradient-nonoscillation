module

public import DefinableGradient.BarrierCurveEstimates
public import DefinableGradient.QuadraticFieldSplit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The four terms in the derivative of the barrier along the interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open NormalChart OMinimal Formula InnerProductSpace
variable {m k : ℕ} {G : Point (m + k) → ℝ} {q : Point m → ℝ}

/-- Lemma 2.58 (nri:s2:wprime), apply the two partial covectors of G to
the horizontal and normal velocity separately. -/
theorem barrier_split_differential {b : Point m} {n : Point k}
    (hG : DifferentiableAt ℝ G (concatenate b n)) (db : Point m) (v : Point k) :
    fderiv ℝ G (concatenate b n) (concatenate db v) =
      fderiv ℝ (fun x ↦ G (concatenate x n)) b db +
      ⟪gradient (fun y ↦ G (concatenate b y)) n,v⟫ := by
  let p := gradient G (concatenate b n)
  obtain ⟨hb,hn⟩ := grad_split hG
  calc
    _ = ⟪p,concatenate db v⟫ := inner_gradient_left.symm
    _ = ⟪fstCoord m k p,db⟫ + ⟪last m k p,v⟫ := by
      nth_rw 1 [← split_coords p]
      rw [inner_concat]
    _ = _ := by rw [← hb,← hn,inner_gradient_left]

/-- Lemma 2.58 (nri:s2:w), smoothness of the barrier on its closed time
interval from the original chart and cutoff. -/
theorem barrier_energy_smooth {W : Set (Point m)} {D : Set (Point (m + k))}
    {I : Set ℝ} {B : ℝ → Point m} {n : ℝ → Point k}
    (hG : ContDiffOn ℝ 1 G D) (hq : ContDiffOn ℝ 1 q W)
    (hB : ContDiffOn ℝ 1 B I) (hn : ContDiffOn ℝ 1 n I)
    (hD : ∀ t ∈ I, concatenate (B t) (n t) ∈ D) (hW : MapsTo B I W) :
    ContDiffOn ℝ 1 (fun t ↦ G (concatenate (B t) (n t)) + q (B t) * ‖n t‖ ^ 2) I := by
  have hp := (unpack m k).symm.contDiff.comp_contDiffOn (hB.prodMk hn)
  exact (hG.comp hp hD).add ((hq.comp hB hW).mul (hn.norm_sq ℝ))

/-- Lemma 2.58 (nri:s2:wprime). This formula uses the derivatives
within the closed interval at both endpoints. -/
theorem barrier_energy_derivative {I : Set ℝ} {B : ℝ → Point m} {n : ℝ → Point k} {t : ℝ}
    (ht : UniqueDiffWithinAt ℝ I t) (hB : DifferentiableWithinAt ℝ B I t)
    (hn : DifferentiableWithinAt ℝ n I t) (hG : DifferentiableAt ℝ G (concatenate (B t) (n t)))
    (hq : DifferentiableAt ℝ q (B t)) :
    let db := derivWithin B I t
    let v := derivWithin n I t
    derivWithin (fun t ↦ G (concatenate (B t) (n t)) + q (B t) * ‖n t‖ ^ 2) I t =
      fderiv ℝ (fun x ↦ G (concatenate x (n t))) (B t) db +
      ⟪gradient (fun y ↦ G (concatenate (B t) y)) (n t),v⟫ +
      fderiv ℝ q (B t) db * ‖n t‖ ^ 2 + 2 * q (B t) * ⟪n t,v⟫ := by
  intro db v
  let L := (unpack m k).symm.toContinuousLinearMap
  have hcat := L.hasFDerivAt.comp_hasDerivWithinAt t
    (hB.hasDerivWithinAt.prodMk hn.hasDerivWithinAt)
  have hp := hG.hasFDerivAt.comp_hasDerivWithinAt t hcat
  have hcut := hq.hasFDerivAt.comp_hasDerivWithinAt t hB.hasDerivWithinAt
  have hlast := hcut.mul hn.hasDerivWithinAt.norm_sq
  have he := (hp.add hlast).derivWithin ht
  change derivWithin (fun t ↦ G (concatenate (B t) (n t)) + q (B t) * ‖n t‖ ^ 2) I t =
    fderiv ℝ G (concatenate (B t) (n t)) (concatenate db v) +
    (fderiv ℝ q (B t) db * ‖n t‖ ^ 2 + q (B t) * (2 * ⟪n t,v⟫)) at he
  rw [he,barrier_split_differential hG]
  ring

#print axioms barrier_split_differential
#print axioms barrier_energy_smooth
#print axioms barrier_energy_derivative
end DefinableGradient.Barrier
