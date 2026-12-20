module

public import DefinableGradient.PolarOrderDomain

/-! # Full energy levels on the polar profile -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

/-- Theorem 4.8 (nri:polar). Setting 3.20 on the sphere with
the physical level closure and angular derivative p/a. -/
def level : Levels.Level :=
  let h := energy C L
  let hs := (small C).1
  let hu := unit_data C
  let ha := Comparison.radius_data C L
  let hm := Comparison.metric_bounds C L
  let DK := domain C ∩ (smallDomain C ×ˢ unitSet C)
  let fiber := fun y ↦ {u ∈ unitSet C | (y,u) ∈ DK}
  let A := fun z : Point (C.m + 1) × Point C.k ↦ (L.a z.1)⁻¹ • L.p z
  let data := fun z ↦ (z.2,L.q z,A z)
  { S := C.S
    m := ⟨C.m+1,Nat.succ_pos _⟩
    k := C.k
    Λ := C.H
    bound := C.bounds.1
    U := smallDomain C
    base := ⟨(small C).2,hs.2.1⟩
    K := unitSet C
    compact := ⟨hu.1,hu.2.1,hu.2.2.1⟩
    proj := fun u ↦ 1 - vecMulVec u.ofLp u.ofLp
    projection := Or.inr (fun _ hu ↦ ⟨hu,rfl⟩)
    D := domain C
    domain := ⟨inter_subset_right,h.1,h.2.1⟩
    DK := DK
    restricted := rfl
    fiber := fiber
    fibers := fun _ _ ↦ rfl
    H := L.f
    energy := h.2.2
    a := L.a
    width := ⟨ha.1.mono hs.1,fun _ hy ↦ ha.2.1 _ (hs.1 hy),
      C.S.defMap_subset (Nat.succ_pos _) one_pos ha.2.2.1 hs.2.1 hs.1⟩
    G := L.gbar
    metric := ⟨(Comparison.metric_smooth C L).mono hs.1,C.S.defMap_subset (Nat.succ_pos _)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Comparison.metric_def C L) hs.2.1 hs.1,
      fun _ hy ↦ hm.1 _ (hs.1 hy),fun _ hy ↦ hm.2 _ (hs.1 hy)⟩
    q := L.q
    A := A
    derivatives := by
      intro z hz
      have hg := L.gradients z ⟨hz.1.1,hz.2.2⟩
      exact ⟨hg.1,congrArg ((L.a z.1)⁻¹ • ·)
        (hg.2.trans (hu.2.2.2 z.2 hz.2.2 _).symm)⟩
    E := {z | z.1 ∈ smallDomain C ∧ ∃ u ∈ fiber z.1, L.f (z.1,u) = z.2}
    levels := rfl
    data := data
    triple := fun _ _ ↦ rfl
    fixed := fun z ↦ closure {r | r.1 ∈ unitSet C ∧
      ∃ u ∈ fiber z.1, L.f (z.1,u) = z.2 ∧ r = data (z.1,u)}
    fixedLevel := fun _ _ ↦ rfl
    F := fun y r ↦ ⟪r.2.1,toEuclideanLin (L.gbar y)⁻¹ r.2.1⟫ + ‖r.2.2‖ ^ 2
    cost := fun _ _ _ _ ↦ rfl }

#print axioms level

end DefinableGradient.Polar.ExteriorOrder
