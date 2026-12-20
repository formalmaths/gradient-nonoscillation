module

public import DefinableGradient.SphereFieldVertical

/-! # The exact error identity from the metric defect -/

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

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-pull). Apply the
metric defect to the inverse velocity. -/
def drift (p : Point (C.m + 1) × Point C.k) :=
  toEuclideanLin (defect C p) (concatenate (L.b p) (L.v p))

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-pull). The exact
physical metric times the field is the negative gradient. -/
theorem drift_eq (hp : p ∈ sphere C) :
    drift C L p = -covector C p -
      concatenate (toEuclideanLin (C.g (chartPoint C p).1) (L.b p)) (L.v p) := by
  have ht : chartPoint C p ∈ C.T := hp.1.2.1
  have hΩ : C.Φ (chartPoint C p) ∈ C.Ω := hp.1.2.2
  have h₁ := (C.chart.1.contDiffAt (C.tube.2.1.mem_nhds ht)).differentiableAt one_ne_zero
  have hvel : toEuclideanLin (J C p) (concatenate (L.b p) (L.v p)) =
      C.X (C.Φ (chartPoint C p)) := by
    have h := L.velocity _ hp
    dsimp only at h
    rw [L.radius _ hp.1.1] at h
    exact (DiskMetric.pair_action h₁ _ _).trans h
  have he := (field_equation (F := C.F) _ _ (C.flow.metric _ (C.flow.domain hΩ)).2).mpr
    (C.flow.field _ hΩ)
  rw [drift,defect,map_sub,LinearMap.sub_apply,rectangular_action,hvel,rectangular_action,
    DiskMetric.diagonal,Rotation.act_one,covector,← he,map_neg,neg_neg]

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-pull). In the parallel
slot, multiplication by the extended metric cancels its inverse. -/
theorem parallel (hp : p ∈ sphere C) :
    toEuclideanLin (L.gbar p.1) (L.ePar p) =
      L.q p + concatenate (toEuclideanLin (C.g (chartPoint C p).1) (L.b p))
        (singletonCoord ⟪p.2,L.v p⟫) := by
  have hu := ((metric_bounds C L).1 _ hp.1.1).2.det_pos.ne'
  have he := congrArg (toEuclideanLin (L.gbar p.1)) (L.errors p hp).1
  rw [map_add,map_neg,← Rotation.act_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
    Rotation.act_one,(L.polar p hp).1,L.metric _ hp.1.1] at he
  exact (neg_add_eq_iff_eq_add.mp he.symm)

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-pull). Pull the two
errors back to the same defect vector by R_z. -/
theorem pull (hp : p ∈ sphere C) :
    (toEuclideanLin (L.gbar p.1) (L.ePar p),L.ePerp p) = -split C.m p.2 (drift C L p) := by
  have hn : split C.m p.2 (-covector C p) = -split C.m p.2 (covector C p) := by
    have h := split_sub p.2 (0 : Point (C.m + C.k.val)) (covector C p)
    have hzero : split C.m p.2 0 = 0 := by
      have h := split_sub p.2 (covector C p) (covector C p) (m := C.m)
      rwa [sub_self,sub_self] at h
    rwa [zero_sub,hzero,zero_sub] at h
  rw [drift_eq C L hp,split_sub,hn,split_covector C L hp,split_cat,neg_sub,sub_neg_eq_add]
  apply Prod.ext
  · exact (parallel C L hp).trans (add_comm _ _)
  change L.ePerp p = project p.2 (L.v p) + _
  rw [← (L.polar p hp).2,(L.errors p hp).2,L.radius _ hp.1.1,neg_smul]
  abel

#print axioms drift
#print axioms drift_eq
#print axioms parallel
#print axioms pull

end DefinableGradient.Polar.Comparison
