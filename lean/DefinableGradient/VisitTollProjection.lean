module

public import DefinableGradient.VisitTollDomain

/-! # Definable projection from the physical disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Toll
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {R τ : ℝ} {E : Set (Point C.m)}
  {l : Point C.m → Point p} {F : ℝ → ℝ}

/-- Proposition 3.40 (nri:glorder:toll, eq:s3-native-derivative).
Test the physical graph using the given definable foot and width,
then the definable chart at (b(y,z), a(y)z). -/
theorem physical_test {n : ℕ} (hn : 0 < n)
    {y : Point n → Point C.m} {z : Point n → Point C.k}
    {x : Point n → Point (dim C.m C.k)} (hy : Tuple y) (hz : Tuple z) (hx : Tuple x) :
    Test C.S (fun t ↦ (y t,z t) ∈ C.W ×ˢ C.D ∧ x t = C.Λ (y t,z t)) := by
  have ht : Test C.S (fun t ↦ ∃ b : Point C.m, ∃ a : ℝ,
      ((y t,z t) ∈ C.W ×ˢ C.D ∧ b = C.b (y t,z t)) ∧
      (y t ∈ C.U ∧ a = C.a (y t)) ∧ ((b,a • z t) ∈ C.T ∧ x t = C.Φ (b,a • z t))) := by
    apply exists_point hn C.positiveDim
    apply exists_real (Nat.add_pos_left hn _)
    have hp := Nat.succ_pos (n + C.m)
    have h₁ := graph (Rows.packed_def C.foot.2.2) hp (dim C.m C.k).pos
      (((hy.lift C.m).lift 1).cat ((hz.lift C.m).lift 1)) ((second n C.m).lift 1)
    simp only [Rows.packed,mem_preimage,Rows.joint,Function.comp_apply,unpack_cat] at h₁
    have ha := second (n + C.m) 1 0
    have hv : Tuple (fun u : Point (n + C.m + 1) ↦
        last (n + C.m) 1 u 0 • z (fstCoord n C.m (fstCoord _ 1 u))) :=
      fun i ↦ ha.mul (((hz.lift C.m).lift 1) i)
    have h₂ := graph (Barrier.NoReturn.chart C.toNormal).2 hp (dim C.m C.k).pos
      (((second n C.m).lift 1).cat hv) ((hx.lift C.m).lift 1)
    simp only [Barrier.NoReturn.chartTube,Barrier.NoReturn.chartMap,mem_preimage,
      Function.comp_apply,unpack_cat] at h₂
    exact h₁.conj ((scalar C.width.2.2 hp C.positiveDim ((hy.lift C.m).lift 1) ha).conj h₂)
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨_,_,⟨h,rfl⟩,⟨_,rfl⟩,_,he⟩
    rw [C.physical h,Function.comp_apply,(C.lift.2.2 _ h.1 _ h.2).2]
    exact ⟨h,he⟩
  · rintro ⟨h,he⟩
    have hθ := C.lift.2.1 h
    rw [C.physical h,Function.comp_apply] at he
    rw [(C.lift.2.2 _ h.1 _ h.2).2] at hθ he
    exact ⟨_,_,⟨h,rfl⟩,⟨C.baseW.1.1 h.1,rfl⟩,hθ,he⟩

/-- Proposition 3.40 (nri:glorder:toll, eq:s3-native-derivative).
The graph of π is obtained by quantifying the remaining disk coordinate.
Its projection also gives definability of V₀. -/
theorem projection_def (hE : E ∈ C.family) (hs : E ⊆ C.W) :
    C.S.DefSet (region C E) ∧ C.S.DefMap (region C E) (proj C) := by
  suffices h : C.S.DefMap (region C E) (proj C) from ⟨C.S.domain h,h⟩
  let d := (dim C.m C.k).val
  have hd := (dim C.m C.k).pos
  let n := d + C.m
  have hn := Nat.add_pos_left hd C.m
  let x := fstCoord d C.m
  let y := last d C.m
  have ht : Test C.S (fun t : Point n ↦ ∃ z : Point C.k,
      (y t,z) ∈ C.W ×ˢ C.D ∧ x t = C.Λ (y t,z)) := by
    apply exists_point hn C.k.pos
    exact physical_test C (Nat.add_pos_left hn _) ((second d C.m).lift _) (second _ _)
      ((first d C.m).lift _)
  apply map_of_test
  apply iff_test (((first d C.m).mem hn hd C.flow.definableDomain).conj
    (((second d C.m).mem hn C.positiveDim hE.2.1).conj ht))
  intro t
  constructor
  · rintro ⟨ho,hy,z,hz,he⟩
    refine ⟨⟨ho,(y t,z),⟨hy,hz.2⟩,he.symm⟩,?_⟩
    change y t = (C.invΛ (x t)).1
    rw [he,C.inverse.2.1 hz]
  · rintro ⟨⟨ho,w,hw,he⟩,hy⟩
    have hw' : w ∈ C.W ×ˢ C.D := ⟨hs hw.1,hw.2⟩
    change y t = (C.invΛ (x t)).1 at hy
    change C.Λ w = x t at he
    rw [← he,C.inverse.2.1 hw'] at hy
    refine ⟨ho,?_,?_⟩
    · change y t ∈ E
      rw [hy]
      exact hw.1
    · exact ⟨w.2,by rw [hy]; exact hw',by rw [hy]; exact he.symm⟩

#print axioms physical_test
#print axioms projection_def

end DefinableGradient.Visits.Toll
