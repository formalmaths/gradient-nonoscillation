module

public import DefinableGradient.SphereFieldVelocity

/-! # The two velocity graphs on the sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-velocities). The base
velocity and scalar radial velocity form the definable graph of Y. -/
theorem Y_def : OnProduct C.S (sphere C) L.Y := by
  apply on_product (Nat.succ_pos _)
  intro n hn u z w hu hz hw
  let d := (dim C.m C.k).val
  have hB : Tuple (fun x : Point (n + d) ↦ fstCoord C.m C.k.val (last n d x)) :=
    fun i ↦ second n d (i.castAdd C.k.val)
  have hV : Tuple (fun x : Point (n + d) ↦ last C.m C.k.val (last n d x)) :=
    fun i ↦ second n d (i.natAdd C.m)
  have h := exists_point hn (dim C.m C.k).pos (P := fun x v ↦
    ((u x, z x) ∈ sphere C ∧ v = concatenate (L.b (u x, z x)) (L.v (u x, z x))) ∧
    w x = concatenate (fstCoord C.m C.k.val v) (singletonCoord ⟪z x,last C.m C.k.val v⟫))
    ((velocity_test C L (Nat.add_pos_left hn _) (hu.lift _) (hz.lift _) (second _ _)).conj
      ((hw.lift d).eq (hB.cat (ProfileJet.inner_term (hz.lift d) hV).single) C.S))
  apply iff_test h
  intro x
  constructor
  · rintro ⟨_,⟨hp,rfl⟩,he⟩
    rw [fstCoord_concat,last_concat] at he
    exact ⟨hp,he.trans (L.polar _ hp).1.symm⟩
  rintro ⟨hp,he⟩
  exact ⟨_,⟨hp,rfl⟩,by rw [fstCoord_concat,last_concat,he,(L.polar _ hp).1]⟩

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-velocities). Test the
graph of Z after multiplying by the positive radius. -/
theorem Z_def : OnProduct C.S (sphere C) L.Z := by
  apply on_product (Nat.succ_pos _)
  intro n hn u z w hu hz hw
  let d := (dim C.m C.k).val
  have hV : Tuple (fun x : Point (n + d) ↦ last C.m C.k.val (last n d x)) :=
    fun i ↦ second n d (i.natAdd C.m)
  have hw' : Tuple (fun x ↦ u x (Fin.last C.m) • w x) :=
    fun i ↦ (hu (Fin.last C.m)).mul (hw i)
  have hp' : Tuple (fun x : Point (n + d) ↦ project (z (fstCoord n d x))
      (last C.m C.k.val (last n d x))) :=
    hV.sub (fun i ↦ (ProfileJet.inner_term (hz.lift d) hV).mul ((hz.lift d) i))
  have h := exists_point hn (dim C.m C.k).pos (P := fun x v ↦
    ((u x, z x) ∈ sphere C ∧ v = concatenate (L.b (u x, z x)) (L.v (u x, z x))) ∧
    u x (Fin.last C.m) • w x = project (z x) (last C.m C.k.val v))
    ((velocity_test C L (Nat.add_pos_left hn _) (hu.lift _) (hz.lift _) (second _ _)).conj
      ((hw'.lift d).eq hp' C.S))
  apply iff_test h
  intro x
  constructor
  · rintro ⟨_,⟨hp,rfl⟩,he⟩
    have hpos : 0 < u x (Fin.last C.m) := hp.1.1.2
    rw [last_concat,← (L.polar _ hp).2,L.radius _ hp.1.1] at he
    refine ⟨hp,?_⟩
    simpa only [inv_smul_smul₀ hpos.ne'] using congrArg (fun v ↦ (u x (Fin.last C.m))⁻¹ • v) he
  rintro ⟨hp,he⟩
  refine ⟨_,⟨hp,rfl⟩,?_⟩
  rw [last_concat,he,← (L.polar _ hp).2,L.radius _ hp.1.1]

#print axioms Y_def
#print axioms Z_def

end DefinableGradient.Polar.Comparison
