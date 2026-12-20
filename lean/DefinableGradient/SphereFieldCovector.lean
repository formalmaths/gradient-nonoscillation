module

public import DefinableGradient.SphereFieldSplit

/-! # The physical covector in polar variables -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field). The chart point (b,sz). -/
def chartPoint (p : Point (C.m + 1) × Point C.k) : Point C.m × Point C.k :=
  (fstCoord C.m 1 p.1,p.1 (Fin.last C.m) • p.2)

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-defect). The derivative
matrix of Φ with the base columns first. -/
def J (p : Point (C.m + 1) × Point C.k) :=
  pairJac C.Φ (chartPoint C p).1 (chartPoint C p).2

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-defect). The difference
between the two metrics in joint coordinates. -/
def defect (p : Point (C.m + 1) × Point C.k) :=
  (J C p)ᵀ * C.M (C.Φ (chartPoint C p)) * J C p -
    diskDiag (C.g (chartPoint C p).1) (1 : Mat C.k)

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-covector). The physical
covector in the coordinates of the normal chart. -/
def covector (p : Point (C.m + 1) × Point C.k) :=
  toEuclideanLin (J C p)ᵀ (gradient C.F (C.Φ (chartPoint C p)))

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-covector). Compute the
pairing with a joint displacement by the chain rule. -/
theorem covector_pair (hp : p ∈ disk C) (u : Point C.m) (v : Point C.k) :
    ⟪covector C p, concatenate u v⟫ =
      fderiv ℝ (C.F ∘ C.Φ) (chartPoint C p) (u,v) := by
  have ht : chartPoint C p ∈ C.T := hp.2.1
  have hΩ : C.Φ (chartPoint C p) ∈ C.Ω := hp.2.2
  have h₁ := (C.chart.1.contDiffAt (C.tube.2.1.mem_nhds ht)).differentiableAt one_ne_zero
  have h₂ := (C.flow.regular.contDiffAt (C.flow.openDomain.mem_nhds hΩ)).differentiableAt
    one_ne_zero
  rw [real_inner_comm,covector,DiskMetric.pair_transpose,real_inner_comm,inner_gradient_left]
  have he : toEuclideanLin (J C p) (concatenate u v) =
      fderiv ℝ C.Φ (chartPoint C p) (u,v) := DiskMetric.pair_action h₁ u v
  rw [he,fderiv_comp _ h₂ h₁]
  rfl

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-covector). The partial
base differential includes differentiation in the radial slot. -/
theorem q_eq (hp : p ∈ sphere C) :
    (split C.m p.2 (covector C p)).1 = L.q p := by
  have ht : chartPoint C p ∈ C.T := hp.1.2.1
  have hΩ : C.Φ (chartPoint C p) ∈ C.Ω := hp.1.2.2
  have h₁ := (C.chart.1.contDiffAt (C.tube.2.1.mem_nhds ht)).differentiableAt one_ne_zero
  have h₂ := (C.flow.regular.contDiffAt (C.flow.openDomain.mem_nhds hΩ)).differentiableAt
    one_ne_zero
  let B := (ContinuousLinearMap.fst ℝ _ _).comp (unpack C.m 1).toContinuousLinearMap
  let r : Point (C.m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last C.m)
  have hb := (B.hasFDerivAt (x := p.1)).prodMk ((r.hasFDerivAt (x := p.1)).smul_const p.2)
  have he := ((h₂.comp _ h₁).hasFDerivAt.comp p.1 hb).congr_of_eventuallyEq
    (f₁ := fun y ↦ L.f (y,p.2)) (by
      have ht : Continuous (fun y : Point (C.m + 1) ↦ (y,p.2)) :=
        continuous_id.prodMk continuous_const
      filter_upwards [ht.continuousAt ((disk_open C).2.mem_nhds hp.1)] with y hy
      rw [L.potential _ hy,L.radius _ hy.1]
      rfl)
  rw [(L.gradients p hp).1]
  apply ext_inner_right ℝ
  intro x
  obtain ⟨⟨u,s⟩,rfl⟩ := (splitHomeo C.m).surjective x
  change ⟪_,concatenate u (singletonCoord s)⟫ = ⟪_,concatenate u (singletonCoord s)⟫
  rw [split_inner,covector_pair C hp.1,inner_gradient_left,he.fderiv]
  have hB : B (concatenate u (singletonCoord s)) = u := fstCoord_concat _ _
  have hr : r (concatenate u (singletonCoord s)) = s := Fin.append_right _ _ (0 : Fin 1)
  change _ = fderiv ℝ (C.F ∘ C.Φ) (chartPoint C p)
    (B (concatenate u (singletonCoord s)),r (concatenate u (singletonCoord s)) • p.2)
  rw [hB,hr]

#print axioms chartPoint
#print axioms J
#print axioms defect
#print axioms covector
#print axioms covector_pair
#print axioms q_eq

end DefinableGradient.Polar.Comparison
