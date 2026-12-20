module

public import DefinableGradient.GenericLine
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

/-! # Continuous partial derivatives give a Fréchet derivative for Lemma 3.6(ii) -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Generic
open Formula Minimum OMinimal
variable {m k : ℕ} {S : OMinimal} {U V W : Set (Point m)} {f : Point m → ℝ}

variable {d : Fin m → Point m → ℝ}

/-- Lemma 3.6(ii) (lem:width-restriction), the sum over the active coordinates. -/
def part (s : Finset (Fin m)) (z : Point m) : Point m :=
  ∑ i ∈ s, z i • EuclideanSpace.basisFun (Fin m) ℝ i

/-- Lemma 3.6(ii) (lem:width-restriction), derivative on the active coordinates. -/
def row (d : Fin m → Point m → ℝ) (s : Finset (Fin m)) (x : Point m) :
    Point m →L[ℝ] ℝ := ∑ i ∈ s, d i x • EuclideanSpace.proj i

/-- Lemma 3.6(ii) (lem:width-restriction), project then sum. -/
theorem part_cont (s : Finset (Fin m)) : Continuous (part s) := by
  unfold part
  apply continuous_finsetSum
  intro i _
  exact (EuclideanSpace.proj i : Point m →L[ℝ] ℝ).continuous.smul continuous_const

/-- Lemma 3.6(ii) (lem:width-restriction), assemble a row of smooth coefficients. -/
theorem row_smooth {n : WithTop ℕ∞} (hs : ∀ i, ContDiffOn ℝ n (d i) U)
    (s : Finset (Fin m)) : ContDiffOn ℝ n (row d s) U := by
  unfold row
  apply ContDiffOn.sum
  exact fun i _ ↦ (hs i).smul contDiffOn_const

/-- Lemma 3.6(ii) (lem:width-restriction), translation along one coordinate
converts a derivative at zero to the first partial of a bivariate function. -/
theorem shift_deriv (x y e : Point m) (a l : ℝ)
    (h : HasDerivAt (fun t : ℝ ↦ f (x + a • e + y + t • e)) l 0) :
    HasFDerivAt (fun t : ℝ ↦ f (x + t • e + y)) (l • ContinuousLinearMap.id ℝ ℝ) a := by
  let g := fun t : ℝ ↦ f (x + a • e + y + t • e)
  have hh : HasDerivAt g l (a - a) := by rw [sub_self]; exact h
  have hd := hh.comp (h := fun t ↦ t - a) a ((hasDerivAt_id' a).sub_const a)
  have he : g ∘ (fun t ↦ t - a) = (fun t : ℝ ↦ f (x + t • e + y)) := by
    funext t
    simp only [Function.comp_apply, g, sub_smul]
    congr 1
    abel
  rw [he, mul_one] at hd
  apply hd.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro t
  exact mul_comm t l

/-- Lemma 3.6(ii) (lem:width-restriction). Induct on the varying coordinates.
Use the bivariate continuous-partials theorem for a new coordinate and the
previous block, then compose with the linear map duplicating the coordinate. -/
theorem part_deriv (ho : IsOpen U) (hc : ∀ i, ContinuousOn (d i) U)
    (hd : ∀ i, ∀ x ∈ U, HasDerivAt
      (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin m) ℝ i)) (d i x) 0)
    (s : Finset (Fin m)) (x z : Point m) (hx : x + part s z ∈ U) :
    HasFDerivAt (fun y ↦ f (x + part s y)) (row d s (x + part s z)) z := by
  induction s using Finset.induction_on generalizing x z with
  | empty =>
    simpa [part, row] using (hasFDerivAt_const (𝕜 := ℝ) (f x) z)
  | @insert i s hi ih =>
    let e := EuclideanSpace.basisFun (Fin m) ℝ i
    let p := fun w : ℝ × Point m ↦ x + w.1 • e + part s w.2
    let a := (z i, z)
    let g := fun (t : ℝ) (v : Point m) ↦ f (p (t,v))
    let g₁ := fun (t : ℝ) (v : Point m) ↦ d i (p (t,v)) • ContinuousLinearMap.id ℝ ℝ
    let g₂ := fun (t : ℝ) (v : Point m) ↦ row d s (p (t,v))
    have he (v : Point m) : x + part (insert i s) v = p (v i, v) := by
      simp only [part, Finset.sum_insert hi, p, e, add_assoc]
    rw [he] at hx ⊢
    have hp : Continuous p :=
      (continuous_const.add (continuous_fst.smul continuous_const)).add
        ((part_cont s).comp continuous_snd)
    have hev : ∀ᶠ w in 𝓝 a, p w ∈ U := hp.continuousAt (ho.mem_nhds hx)
    have h₁ : ∀ᶠ w in 𝓝 a, HasFDerivAt (g · w.2) (g₁ w.1 w.2) w.1 := by
      filter_upwards [hev] with w hw
      exact shift_deriv x (part s w.2) e w.1 _ (hd i _ hw)
    have h₂ : ∀ᶠ w in 𝓝 a, HasFDerivAt (g w.1 ·) (g₂ w.1 w.2) w.2 := by
      filter_upwards [hev] with w hw
      exact ih (x + w.1 • e) w.2 hw
    have hc₁ : ContinuousAt (Function.uncurry g₁) a :=
      (((hc i).continuousAt (ho.mem_nhds hx)).comp hp.continuousAt).smul continuousAt_const
    have hr := (row_smooth (d := d) (n := 0) (fun j ↦ contDiffOn_zero.mpr (hc j)) s).continuousOn
    have hc₂ : ContinuousAt (Function.uncurry g₂) a :=
      (hr.continuousAt (ho.mem_nhds hx)).comp hp.continuousAt
    have hpair := hasStrictFDerivAt_uncurry_coprod (f := g) (f₁ := g₁) (f₂ := g₂) h₁ h₂ hc₁ hc₂
    let L := (EuclideanSpace.proj i : Point m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Point m))
    have hpair' : HasFDerivAt (Function.uncurry g ∘ L)
        (((g₁ a.1 a.2).coprod (g₂ a.1 a.2)).comp L) z :=
      hpair.hasFDerivAt.comp (f := L) z L.hasFDerivAt
    have hf : (fun y ↦ f (x + part (insert i s) y)) = Function.uncurry g ∘ L := by
      funext y
      rw [he]
      rfl
    rw [hf]
    apply hpair'.congr_fderiv
    unfold row
    rw [Finset.sum_insert hi]
    ext y
    rfl

#print axioms part
#print axioms row
#print axioms part_cont
#print axioms row_smooth
#print axioms shift_deriv
#print axioms part_deriv

/-- Lemma 3.6(ii) (lem:width-restriction), use all coordinates and
differentiate the row of first partials to increase the smoothness order. -/
theorem smooth_succ {n : ℕ} (ho : IsOpen U) (hc : ∀ i, ContDiffOn ℝ n (d i) U)
    (hd : ∀ i, ∀ x ∈ U, HasDerivAt
      (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin m) ℝ i)) (d i x) 0) :
    ContDiffOn ℝ (n + 1) f U := by
  have he (z : Point m) : (0 : Point m) + part Finset.univ z = z := by
    rw [zero_add]
    simpa only [part, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr z
  have hder (x) (hx : x ∈ U) : HasFDerivAt f (row d Finset.univ x) x := by
    have h := part_deriv ho (fun i ↦ (hc i).continuousOn) hd Finset.univ 0 x
      ((he x).symm ▸ hx)
    simpa only [he] using h
  rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt, ?_,
    (row_smooth hc Finset.univ).congr (fun x hx ↦ (hder x hx).fderiv)⟩
  simp

#print axioms smooth_succ

end DefinableGradient.Generic
