module

public import DefinableGradient.ThresholdOriginal
public import DefinableGradient.Sphere
public import DefinableGradient.JetRow

/-! # The full domain of the physical polar potential -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). The preimage of
the physical domain on the full chart, before polar substitution. -/
def physical := Barrier.NoReturn.chartTube C.toNormal ∩
  Barrier.NoReturn.chartMap C.toNormal ⁻¹' C.Ω

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Chart data on
this open preimage. No restriction on the image of the base point. -/
theorem physical_data :
    IsOpen (physical C) ∧ C.S.DefSet (physical C) ∧
    ContDiffOn ℝ 1 (Barrier.NoReturn.chartMap C.toNormal) (physical C) ∧
    C.S.DefMap (physical C) (Barrier.NoReturn.chartMap C.toNormal) := by
  have hd := (dim C.m C.k).pos
  have hc : ContDiffOn ℝ 1 (Barrier.NoReturn.chartMap C.toNormal)
      (Barrier.NoReturn.chartTube C.toNormal) :=
    C.chart.1.comp (unpack _ _).contDiff.contDiffOn (fun _ h ↦ h)
  have h := (Barrier.NoReturn.chart C.toNormal).2
  have hs := Barrier.NoReturn.restricted_preimage hd h C.flow.definableDomain
  exact ⟨hc.continuousOn.isOpen_inter_preimage
    (C.tube.2.1.preimage (unpack _ _).continuous) C.flow.openDomain,
    hs,hc.mono inter_subset_left,C.S.defMap_subset hd hd h hs inter_subset_left⟩

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). The normal
coordinate substitution (b,s,z) ↦ (b,sz) in joint coordinates. -/
def scaled (p : Point (C.m + 1) × Point C.k) : Point (dim C.m C.k) :=
  concatenate (fstCoord C.m 1 p.1) (p.1 (Fin.last C.m) • p.2)

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Pullback domain. -/
theorem mem_disk : p ∈ disk C ↔ p.1 ∈ C.polarDomain ∧ scaled C p ∈ physical C := by
  change _ ↔ p.1 ∈ C.polarDomain ∧ unpack C.m C.k.val (scaled C p) ∈ C.T ∩ C.Φ ⁻¹' C.Ω
  unfold scaled
  rw [unpack_cat]
  rfl

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Smoothness of
the polar substitution and openness of D. -/
theorem disk_open : ContDiff ℝ 1 (scaled C) ∧ IsOpen (disk C) := by
  have h₁ : ContDiff ℝ 1 (fstCoord C.m 1) := (unpack _ _).contDiff.fst
  have h₂ : ContDiff ℝ 1 (fun q : Point (C.m + 1) ↦ q (Fin.last C.m)) :=
    contDiff_euclidean.mp contDiff_id (Fin.last C.m)
  have hc : ContDiff ℝ 1 (scaled C) := (unpack C.m C.k.val).symm.contDiff.comp
    ((h₁.comp contDiff_fst).prodMk ((h₂.comp contDiff_fst).smul contDiff_snd))
  have he : disk C = Prod.fst ⁻¹' C.polarDomain ∩ (scaled C) ⁻¹' physical C :=
    Set.ext (fun _ ↦ mem_disk C)
  rw [he]
  exact ⟨hc,((PolarTests.domain_data C).1.preimage continuous_fst).inter
    ((physical_data C).1.preimage hc.continuous)⟩

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Pull back the
bounded physical potential by the chart and the radial substitution. -/
theorem potential :
    ContDiffOn ℝ 1 L.f (disk C) ∧ Bornology.IsBounded (L.f '' disk C) := by
  have he (p) (hp : p ∈ disk C) :
      L.f p = C.F (Barrier.NoReturn.chartMap C.toNormal (scaled C p)) := by
    rw [L.potential _ hp,L.radius _ hp.1]
    change _ = C.F (C.Φ (unpack C.m C.k.val (scaled C p)))
    unfold scaled
    rw [unpack_cat]
  have hh : MapsTo (scaled C) (disk C) (physical C) := fun _ hp ↦ ((mem_disk C).mp hp).2
  refine ⟨(C.flow.regular.comp ((physical_data C).2.2.1.comp
    (disk_open C).1.contDiffOn hh) (fun _ hp ↦ (hh hp).2)).congr he,
    C.flow.bounded.subset ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,(hh hp).2,(he p hp).symm⟩

#print axioms physical
#print axioms physical_data
#print axioms scaled
#print axioms mem_disk
#print axioms disk_open
#print axioms potential

end DefinableGradient.Polar.Comparison
