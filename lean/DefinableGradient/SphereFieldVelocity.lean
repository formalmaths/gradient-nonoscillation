module

public import DefinableGradient.SphereFieldInverse

/-! # Definability of the transformed physical velocity -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Quantify the
Jacobian entries and test the linear equation for the velocity on
the sphere. Its uniqueness uses the differentiable chart inverse. -/
theorem velocity_test {w : Point n → Point (dim C.m C.k)} (hn : 0 < n)
    (hu : Tuple u) (hz : Tuple z) (hw : Tuple w) :
    Test C.S (fun x ↦ (u x, z x) ∈ sphere C ∧
      w x = concatenate (L.b (u x, z x)) (L.v (u x, z x))) := by
  let d := (dim C.m C.k).val
  have hd : 0 < d := (dim C.m C.k).pos
  obtain ⟨ho,_,hc,hΦ⟩ := physical_data C
  have hj := RankAux.jacobian_def hd ho hΦ hc
  have hX := metric_field_def (d := dim C.m C.k) C.flow.domain C.flow.openDomain
    C.flow.regular C.flow.definableF C.flow.metric C.flow.definableM C.flow.field
  have hg := RankAux.compose_def hd hΦ hX (fun _ h ↦ h.2)
  let g := fun x ↦ scaled C (u x,z x)
  have ht : Tuple g := scaled_term C hu hz
  have h := exists_point hn (Nat.mul_pos hd hd) (P := fun x v ↦
    (g x ∈ physical C ∧ v = flatten (Barrier.NoReturn.derMatrix C.toNormal (g x))) ∧
    g x ∈ physical C ∧ toEuclideanLin (unflat d d v) (w x) =
      C.X (Barrier.NoReturn.chartMap C.toNormal (g x)))
    ((graph hj (Nat.add_pos_left hn _) hd (ht.lift _) (second _ _)).conj
      (graph hg (Nat.add_pos_left hn _) hd (ht.lift _)
        (action_terms (a := d) (b := d) (second _ _) (hw.lift _))))
  apply iff_test (((disk_test C hn hu hz).2).conj h)
  intro x
  apply and_congr_right
  intro hp
  have hx := ((mem_disk C).mp hp.1).2
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,he⟩
    rw [unflat_flatten] at he
    exact (velocity_iff C L hp _).mp he
  intro he
  exact ⟨_,⟨hx,rfl⟩,hx,by rw [unflat_flatten]; exact (velocity_iff C L hp _).mpr he⟩

#print axioms velocity_test

end DefinableGradient.Polar.Comparison
