module

public import DefinableGradient.FootResidual

/-! # The two definable functions in the disk construction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {n : ℕ} {y s : Point n → Point C.m} {z : Point n → Point C.k}
  {w : Point n → Point (dim C.m C.k)}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jet), project out the chord. -/
theorem residual_test
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {g : Point n → Point C.m} (hn : 0 < n) (hy : Tuple y) (hz : Tuple z)
    (hs : Tuple s) (hg : Tuple g) :
    Test C.S (fun x ↦ ((y x, z x), s x) ∈ box C ∧ g x = residual C ι ((y x, z x), s x)) := by
  let d := (dim C.m C.k).val
  have he : Test C.S (fun x ↦ ∃ w : Point d,
      (((y x, z x), s x) ∈ box C ∧ w = chord C ι ((y x, z x), s x)) ∧
      y x ∈ C.U ∧
      g x = chartAction (jacobian C.P (y x))ᵀ (chartAction ((C.M ∘ C.P) (y x)) w) -
        ((2 : ℝ)⁻¹ * (1 - ‖z x‖ ^ 2 - ⟪w, chartAction ((C.M ∘ C.P) (y x)) w⟫)) •
        gradient C.a (y x)) := by
    apply exists_point hn (dim C.m C.k).pos
    have h₁ := Nat.add_pos_left hn d
    exact (chord_test C ι hi h₁ (hy.lift d) (hz.lift d) (hs.lift d) (second _ _)).conj
      (rhs_test C h₁ (hy.lift d) (hz.lift d) (second _ _) (hg.lift d))
  apply iff_test he
  intro x
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,_,heq⟩
    exact ⟨hx,heq.trans (equations C ι hi hx).2.symm⟩
  · rintro ⟨hx,heq⟩
    exact ⟨_,⟨hx,rfl⟩,hx.1.1.1,heq.trans (equations C ι hi hx).2⟩

/-- Lemma 3.13 (nri:glorder:dual), split the ordered coordinates y,z,s. -/
def decode (x : Point (C.m + C.k.val + C.m)) :=
  ((fstCoord C.m C.k.val (fstCoord (C.m + C.k.val) C.m x),
    last C.m C.k.val (fstCoord (C.m + C.k.val) C.m x)),last (C.m + C.k.val) C.m x)

/-- Lemma 3.13 (nri:glorder:dual), the decoder covers every triple. -/
theorem decode_cat (u : Point C.m) (v : Point C.k) (t : Point C.m) :
    decode C (concatenate (concatenate u v) t) = ((u, v), t) := by
  simp only [decode,fstCoord_concat,last_concat]

/-- Lemma 3.13 (nri:glorder:dual). Both functions
are definable on the full rescaled open product. -/
theorem definable
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u)) :
    C.S.DefMap (decode C ⁻¹' box C) (residual C ι ∘ decode C) ∧
    C.S.DefMap (decode C ⁻¹' box C) (chord C ι ∘ decode C) := by
  let d := C.m + C.k.val
  have hn := Nat.add_pos_left (Nat.add_pos_left C.positiveDim C.k.val) C.m
  have hy : Tuple (fun x ↦ (decode C x).1.1) := fun i ↦ first d C.m (i.castAdd C.k.val)
  have hz : Tuple (fun x ↦ (decode C x).1.2) := fun i ↦ first d C.m (i.natAdd C.m)
  have hs : Tuple (fun x ↦ (decode C x).2) := second d C.m
  exact ⟨map_of_test (residual_test C ι hi (Nat.add_pos_left hn _)
      (hy.lift _) (hz.lift _) (hs.lift _) (second _ _)),
    map_of_test (chord_test C ι hi (Nat.add_pos_left hn _)
      (hy.lift _) (hz.lift _) (hs.lift _) (second _ _))⟩

#print axioms residual_test
#print axioms decode_cat
#print axioms definable

end DefinableGradient.NormalChart.Foot
