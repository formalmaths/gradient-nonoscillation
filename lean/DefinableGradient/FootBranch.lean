module

public import DefinableGradient.FootImplicit

/-! # Graph and regularity of the disk solution -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {W : Set (Point C.m)} {ψ : Point C.m × Point C.k → Point C.m}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), the graph of ψ
is cut out by the rescaled residual and the closed unit ball. -/
theorem solution_def
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hw : W ∈ C.family) (hs : W ⊆ base C)
    (he : ∀ x ∈ W ×ˢ enlarged C, ∀ t ∈ closedUnit C,
      residual C ι (x, t) = 0 ↔ t = ψ x)
    (hmem : ∀ x ∈ W ×ˢ enlarged C, ψ x ∈ closedUnit C) :
    DefPairMap C.S (W ×ˢ enlarged C) ψ := by
  let d := C.m + C.k.val
  let y := fun p : Point (d + C.m) ↦ fstCoord C.m C.k.val (fstCoord d C.m p)
  let z := fun p : Point (d + C.m) ↦ last C.m C.k.val (fstCoord d C.m p)
  let s := last d C.m
  have hy : Tuple y := fun i ↦ first d C.m (i.castAdd C.k.val)
  have hz : Tuple z := fun i ↦ first d C.m (i.natAdd C.m)
  have ht : Tuple s := second d C.m
  have hn := Nat.add_pos_left (Nat.add_pos_left C.positiveDim C.k.val) C.m
  have h₁ : Test C.S (fun x ↦ s x ∈ closedUnit C) := by
    apply iff_test (ht.sq.le (Formula.const ((1 : ℝ) ^ 2)) C.S)
    intro x
    rw [closedUnit,Metric.mem_closedBall,dist_zero_right,sq_le_sq₀ (norm_nonneg _) zero_le_one]
  have h₂ : Tuple (fun _ : Point (d + C.m) ↦ (0 : Point C.m)) := fun _ ↦ Formula.const 0
  have h₃ := residual_test C ι hi hn hy hz ht h₂
  unfold DefPairMap
  apply iff_test (((hy.mem hn C.positiveDim hw.2.1).conj h₁).conj h₃)
  intro x
  constructor
  · rintro ⟨⟨hx,ht'⟩,hb,hr⟩
    have hx' : (y x, z x) ∈ W ×ˢ enlarged C := ⟨hx,hb.1.2⟩
    have hh := (he _ hx' _ ht').mp hr.symm
    refine ⟨_,hx',?_⟩
    dsimp only
    rw [← hh]
    unfold y z s
    rw [split_coords,split_coords]
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    have hh : ψ (a, b) ∈ closedUnit C := hmem _ ⟨ha,hb⟩
    have hq := (he _ ⟨ha,hb⟩ _ hh).mpr rfl
    have hq' : ψ (a, b) ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hh
    simp only [y,z,s,d,fstCoord_concat,last_concat]
    exact ⟨⟨ha,hh⟩,⟨⟨hs ha,hb⟩,hq'⟩,hq.symm⟩

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), apply the implicit
function theorem at every solution on the enlarged open product. -/
theorem solution_regular
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (ho : IsOpen W) (hs : W ⊆ base C)
    (he : ∀ x ∈ W ×ˢ enlarged C, ∀ t ∈ closedUnit C,
      residual C ι (x, t) = 0 ↔ t = ψ x)
    (hp : ∀ x ∈ W ×ˢ enlarged C, ‖ψ x‖ ≤ 1 / 2)
    (hd : ∀ x ∈ W ×ˢ enlarged C, (jacobian (fun t ↦ residual C ι (x, t)) (ψ x)).det ≠ 0) :
    ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C) := by
  intro x hx
  have hh : (x, ψ x) ∈ box C := by
    refine ⟨⟨hs hx.1,hx.2⟩,?_⟩
    rw [displacements,Metric.mem_ball,dist_zero_right]
    linarith [hp x hx]
  exact (implicit_at ((ho.prod Metric.isOpen_ball).mem_nhds hx)
    ((regular C ι hi).1.contDiffAt ((open_box C).mem_nhds hh)) he
    (hp x hx) (hd x hx)).contDiffWithinAt

#print axioms solution_def
#print axioms solution_regular

end DefinableGradient.NormalChart.Foot
