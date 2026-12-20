module

public import DefinableGradient.FiberCoordinatesDeriv
import DefinableGradient.AmbientMetric

/-! # The coordinate differences on the open collar of Lemma 2.53 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open OMinimal

/-- Lemma 2.53 (nri:s2:diff), partial derivative identities.
Take Q to be the open part of O over W. Every coordinate difference and every
fixed joint directional derivative is definable there. Its restrictions to
horizontal and vertical slices compute exactly the derivatives in the conclusion. -/
theorem coordinate_collar {S : OMinimal} {m k : ℕ} {D Q : Set (Point (m + 1))}
    {U W : Set (Point m)} {f : Point (m + 1) → Point k} {h : Point m → Point k}
    {height : Point m → ℝ} (hDU : MapsTo (fstCoord m 1) D U)
    (hf : S.DefMap D f) (hh : S.DefMap U h) (hQD : Q ⊆ D) (hQ : IsOpen Q)
    (hdQ : S.DefSet Q) (hQW : MapsTo (fstCoord m 1) Q W) (hW : IsOpen W)
    (hf₁ : ContDiffOn ℝ 1 f Q) (hh₁ : ContDiffOn ℝ 1 h W)
    (hstrip : ∀ z ∈ W, ∀ s ∈ Ioo 0 (height z), concatenate z (singletonCoord s) ∈ Q)
    (i : Fin k) :
    let g := coordDiff f h i
    S.DefScalar Q g ∧ ContDiffOn ℝ 1 g Q ∧
    (∀ z ∈ W, ContDiffOn ℝ 1 (fun t ↦ g (concatenate z (singletonCoord t))) (Ioo 0 (height z))) ∧
    (∀ e : Point (m + 1), S.DefScalar Q (fun x ↦ fderiv ℝ g x e)) ∧
    ∀ (z : Point m) (s : ℝ), concatenate z (singletonCoord s) ∈ Q →
      DifferentiableAt ℝ (fun y ↦ g (concatenate y (singletonCoord s))) z ∧
      (∀ e : Point m,
        fderiv ℝ g (concatenate z (singletonCoord s)) (concatenate e (0 : Point 1)) =
          fderiv ℝ (fun y ↦ g (concatenate y (singletonCoord s))) z e ∧
        fderiv ℝ (fun y ↦ g (concatenate y (singletonCoord s))) z e =
          ((fderiv ℝ (fun y ↦ f (concatenate y (singletonCoord s))) z - fderiv ℝ h z) e) i) ∧
      fderiv ℝ g (concatenate z (singletonCoord s)) (concatenate (0 : Point m) (singletonCoord 1)) =
        deriv (fun t ↦ g (concatenate z (singletonCoord t))) s ∧
      deriv (fun t ↦ g (concatenate z (singletonCoord t))) s =
        deriv (fun t ↦ f (concatenate z (singletonCoord t))) s i := by
  have hd := S.defMap_subset (Nat.succ_pos _) one_pos (coordDiff_def (fun _ hx ↦ hDU hx) hf hh i)
    hdQ hQD
  have hc := coordDiff_smooth (Subset.rfl : Q ⊆ Q) hQW hf₁ hh₁ i
  refine ⟨hd,hc,fun z hz ↦ hc.comp (vertical_smooth z).contDiffOn (hstrip z hz),
    direction_def hQ hd hc,?_⟩
  intro z s hx
  have hz : z ∈ W := by simpa only [fstCoord_concat] using hQW hx
  have hf' : DifferentiableAt ℝ f (concatenate z (singletonCoord s)) :=
    (hf₁.contDiffAt (hQ.mem_nhds hx)).differentiableAt one_ne_zero
  have hh' : DifferentiableAt ℝ h z :=
    (hh₁.contDiffAt (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ (coordDiff f h i) (concatenate z (singletonCoord s)) :=
    (hc.contDiffAt (hQ.mem_nhds hx)).differentiableAt one_ne_zero
  have hslice : DifferentiableAt ℝ (fun y ↦ coordDiff f h i (concatenate y (singletonCoord s))) z :=
    DifferentiableAt.comp (g := coordDiff f h i) z hg
      ((horizontal_smooth s).differentiable one_ne_zero z)
  exact ⟨hslice,
    fun e ↦ ⟨horizontal_direction hg e,horizontal_coordDiff hf' hh' i e⟩,
    vertical_direction hg,vertical_coordDiff hf' i⟩

#print axioms coordinate_collar
end DefinableGradient.Unary
