module

public import DefinableGradient.DiskMetricLate

/-! # The anchored chord and the two directional components -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric), w = 𝓦 ∘ ξ. -/
def w := C.𝓦 ∘ C.ξ

/-- Lemma 3.16 (lem:disk-metric), γ = Γ ∘ ξ. -/
def gamma := C.Γ ∘ C.ξ

/-- Lemma 3.16 (lem:disk-metric), v in dimension d+k. -/
def v (x : Point C.m × Point C.k) := concatenate (w C x) x.2

/-- Lemma 3.16 (lem:disk-metric), the base part 𝔱 of the lifted derivative. -/
def tangent (x : Point C.m × Point C.k) (c : Point C.m) (Z : Point C.k) :=
  fderiv ℝ C.b x (c, Z)

/-- Lemma 3.16 (lem:disk-metric), the normal part 𝔷 of the lifted derivative. -/
def normal (x : Point C.m × Point C.k) (c : Point C.m) (Z : Point C.k) :=
  C.a x.1 • Z + (fderiv ℝ C.a x.1 c) • x.2

/-- Lemma 3.16 (lem:disk-metric, eq:disk:small-w), the chord equation
along the chosen lift. -/
theorem chord_eq {x} (hx : x ∈ C.W ×ˢ C.D) :
    w C x = (C.a x.1)⁻¹ • (C.P (C.b x) - C.P x.1) := by
  have h := (ProfileJet.equations C.toDisk (C.lift.1 hx)).1
  have he := (C.lift.2.2 _ hx.1 _ hx.2).1
  change C.𝓦 (C.ξ x) = _
  rw [h,he]

/-- Lemma 3.16 (lem:disk-metric), regularity of the chord and frame
functions to which the selection argument will be applied. -/
theorem smooth :
    ContDiffOn ℝ 2 (w C) (C.W ×ˢ C.D) ∧ ContDiffOn ℝ 2 (C.N ∘ C.b) (C.W ×ˢ C.D) := by
  have hm : MapsTo Prod.fst (C.W ×ˢ C.D) C.U := fun _ hx ↦ C.baseW.1.1 hx.1
  have hp := (Foot.graph_regular C.toDisk).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have ha := (C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp contDiffOn_fst hm
  have h := (hp.comp C.foot.1 C.foot.2.1).sub (hp.comp contDiffOn_fst hm)
  exact ⟨((ha.inv (fun _ hx ↦ (C.width.2.1 _ (hm hx)).ne')).smul h).congr
    (fun _ hx ↦ chord_eq C hx),C.smoothN.comp C.foot.1 C.foot.2.1⟩

#print axioms w
#print axioms gamma
#print axioms v
#print axioms tangent
#print axioms normal
#print axioms chord_eq
#print axioms smooth

end DefinableGradient.NormalChart.DiskMetric
