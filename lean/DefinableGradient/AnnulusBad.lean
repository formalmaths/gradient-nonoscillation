module

public import DefinableGradient.AnnulusTest
public import DefinableGradient.CoverSectionChoice

/-! # Choice of a failed height on the bad bases -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-bad). The exceptional
bases are those where some height fails the full test. -/
def bad (A : Set (Point C.m)) (Z : Set (Point (C.m + 1))) (a : Point C.m → ℝ) :=
  {b ∈ A | ∃ v ∈ Icc (3/5 : ℝ) (9/10), pair b (v * a b) ∉ Z}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-bad). Choose the failed
height definably over S, and use the open C¹ cells on its interior. -/
theorem bad_choice (ha : a ∈ C.accessed) (hA : A ∈ C.baseFamily) (hZ : Z ∈ C.polarFamily) :
    C.S.DefSet (bad C A Z a) ∧
    ∃ W ⊆ bad C A Z a, IsOpen W ∧ C.S.DefSet W ∧
      dimension (bad C A Z a \ W) < (C.m : EReal) ∧
      ∃ θ : Point C.m → ℝ, C.S.DefScalar W θ ∧ ContDiffOn ℝ 1 θ W ∧
        ∀ b ∈ W, θ b ∈ Icc (3/5 : ℝ) (9/10) ∧ pair b (θ b * a b) ∉ Z := by
  have hm : 0 < C.m := (access C).2
  have hp := Nat.succ_pos C.m
  let P := fun b ↦ {w : Point 1 | b ∈ A ∧ w 0 ∈ Icc (3/5 : ℝ) (9/10) ∧
    pair b (w 0 * a b) ∉ Z}
  have hP : Cover.Fibers C.S P := by
    let x := first C.m 1
    let v := second C.m 1 0
    have hv := ((Formula.const (3/5)).le v C.S).conj (v.le (Formula.const (9/10)) C.S)
    have hx := x.mem hp hm hA.2.1
    have h := exists_real hp (P := fun y r ↦
      (base y ∈ C.U ∧ r = a (base y)) ∧ pair (base y) (Lift.last y * r) ∉ Z)
      ((scalar ha.1.2 (Nat.succ_pos _) hm (x.lift 1) (second _ _ 0)).conj
        (((x.lift 1).cat ((v.lift 1).mul (second _ _ 0)).single).mem
          (Nat.succ_pos _) hp hZ.2.1).neg)
    apply iff_test (hx.conj (hv.conj h))
    intro y
    constructor
    · rintro ⟨hy,hv',r,⟨_,rfl⟩,hn⟩
      exact ⟨hy,hv',hn⟩
    exact fun hy ↦ ⟨hy.1,hy.2.1,_,⟨hA.1 hy.1,rfl⟩,hy.2.2⟩
  have hS : C.S.DefSet (bad C A Z a) := by
    apply iff_test (exists_point hm one_pos (P := fun b w ↦ w ∈ P b) hP)
    exact fun b ↦ ⟨fun ⟨w,hb,hv,hn⟩ ↦ ⟨hb,w 0,hv,hn⟩,
      fun ⟨hb,v,hv,hn⟩ ↦ ⟨singletonCoord v,hb,hv,hn⟩⟩
  obtain ⟨f,hf,hsel⟩ := hP.choice hm one_pos hS
    (fun _ ⟨hb,v,hv,hn⟩ ↦ ⟨singletonCoord v,hb,hv,hn⟩)
  let θ := fun b ↦ f b 0
  have hd : C.S.DefScalar (bad C A Z a) θ := RankAux.coord_def hm one_pos hf 0
  obtain ⟨W,hW,hc⟩ := Generic.scalar_smooth hm isOpen_interior (C.S.interior_def hS)
    (C.S.defMap_subset hm one_pos hd (C.S.interior_def hS) interior_subset) 1
  have hs := hW.sub.trans interior_subset
  refine ⟨hS,W,hs,hW.op,hW.defSet,?_,θ,C.S.defMap_subset hm one_pos hd hW.defSet hs,
    by simpa using hc,fun b hb ↦ (hsel b (hs hb)).2⟩
  apply Boundary.small_of_interior
  by_contra he
  obtain ⟨b,hb⟩ := ne_empty_iff_nonempty.mp he
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (hW.dense (interior_mono sdiff_subset hb))
    _ isOpen_interior hb
  exact (interior_subset hz).2 hz'

#print axioms bad
#print axioms bad_choice

end DefinableGradient.Lift.Annulus
