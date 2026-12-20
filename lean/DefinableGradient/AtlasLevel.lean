module

public import DefinableGradient.CapAtlas
public import DefinableGradient.CapRangeEnergy
public import DefinableGradient.LevelChoiceOriginal

/-! # Full polar levels over compact caps -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}

/-- Lemma 5.4 (lem:cap-atlas). Every parameter gives a nonempty compact
definable cap on the unit sphere. -/
theorem cap_data (hν : ν ∈ D.parameters) :
    (D.capAt ν).Nonempty ∧ IsCompact (D.capAt ν) ∧ D.C.S.DefSet (D.capAt ν) := by
  obtain ⟨_,hc,hd,_⟩ := unit_data D.C
  refine ⟨⟨ν.1,hν.1,by simpa using hν.2.1.le⟩,?_,?_⟩
  · exact hc.inter_right (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have ht : Tuple (fun _ : Point D.C.k ↦ ν.1) := fun _ ↦ Formula.const _
  have hs : Test D.C.S (fun z ↦ z ∈ unitSet D.C) := hd
  apply iff_test (hs.conj (((identity D.C.k.val).sub ht).sq.le (Formula.const (ν.2^2)) D.C.S))
  exact fun z ↦ and_congr Iff.rfl (sq_le_sq₀ (norm_nonneg _) hν.2.1.le)

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-transform). Instantiate Setting 3.20
on the full base, for the sphere or a closed cap. The closure is taken
after fixing the base and energy. -/
def on_sphere (K : Set (Point D.C.k)) (hs : K ⊆ unitSet D.C)
    (hk : K.Nonempty ∧ IsCompact K ∧ D.C.S.DefSet K) : Level :=
  let C := D.C
  let L := D.L
  let hu := unit_data C
  let ha := Comparison.radius_data C L
  let hm := Comparison.metric_bounds C L
  let hd := Comparison.potential_def C L
  let h := Comparison.potential C L
  let DK := disk C ∩ (C.polarDomain ×ˢ K)
  let fiber := fun y ↦ {u ∈ K | (y,u) ∈ DK}
  let A := fun z : Point (C.m + 1) × Point C.k ↦ (L.a z.1)⁻¹ • L.p z
  let data := fun z ↦ (z.2,L.q z,A z)
  { S := C.S
    m := ⟨C.m+1,Nat.succ_pos _⟩
    k := C.k
    Λ := C.H
    bound := C.bounds.1
    U := C.polarDomain
    base := PolarTests.domain_data C
    K := K
    compact := hk
    proj := fun u ↦ 1 - vecMulVec u.ofLp u.ofLp
    projection := Or.inr (fun _ hz ↦ ⟨hs hz,rfl⟩)
    D := disk C
    domain := ⟨fun _ hz ↦ ⟨hz.1,mem_univ _⟩,(Comparison.disk_open C).2,hd.1⟩
    DK := DK
    restricted := rfl
    fiber := fiber
    fibers := fun _ _ ↦ rfl
    H := L.f
    energy := ⟨h.1,h.2,hd.2⟩
    a := L.a
    width := ⟨ha.1,ha.2.1,ha.2.2.1⟩
    G := L.gbar
    metric := ⟨Comparison.metric_smooth C L,Comparison.metric_def C L,hm⟩
    q := L.q
    A := A
    derivatives := by
      intro z hz
      have hg := L.gradients z ⟨hz.1,hs hz.2.2⟩
      exact ⟨hg.1,congrArg ((L.a z.1)⁻¹ • ·)
        (hg.2.trans (hu.2.2.2 z.2 (hs hz.2.2) _).symm)⟩
    E := {z | z.1 ∈ C.polarDomain ∧ ∃ u ∈ fiber z.1, L.f (z.1,u) = z.2}
    levels := rfl
    data := data
    triple := fun _ _ ↦ rfl
    fixed := fun z ↦ closure {r | r.1 ∈ K ∧
      ∃ u ∈ fiber z.1, L.f (z.1,u) = z.2 ∧ r = data (z.1,u)}
    fixedLevel := fun _ _ ↦ rfl
    F := fun y r ↦ ⟪r.2.1,toEuclideanLin (L.gbar y)⁻¹ r.2.1⟫ + ‖r.2.2‖ ^ 2
    cost := fun _ _ _ _ ↦ rfl }

/-- Lemma 5.4 (lem:cap-atlas). The cap used for 3.21 and 3.23. -/
def cap_level (hν : ν ∈ D.parameters) : Level :=
  on_sphere D (D.capAt ν) (fun _ hz ↦ hz.1) (cap_data D hν)

/-- Lemma 5.4 (lem:cap-atlas). Use the sphere to express the data
independently of the parameter before testing the cap inequality. -/
def ambient : Level :=
  let h := unit_data D.C
  on_sphere D (unitSet D.C) Subset.rfl ⟨h.1,h.2.1,h.2.2.1⟩

#print axioms cap_data
#print axioms on_sphere
#print axioms cap_level
#print axioms ambient

end DefinableGradient.Bands.Atlas
