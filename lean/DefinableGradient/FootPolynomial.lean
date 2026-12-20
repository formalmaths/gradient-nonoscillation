module

public import DefinableGradient.FootDet
public import DefinableGradient.RowsHorizontal

/-! # Defining the coordinates from the implicit solution -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual). Polynomial
expressions in y, z, the width, and the solution are definable
on the restricted product. -/
theorem polynomial_graph
    {W : Set (Point C.m)} (hw : W ⊆ C.U)
    (hψ : DefPairMap C.S (W ×ˢ enlarged C) ψ)
    {A} (ha : A ∈ C.family) (hs : A ⊆ W)
    {q : ℕ} (F : Point C.m → Point C.k → ℝ → Point C.m → Point q)
    (hF : ∀ {n : ℕ} {y : Point n → Point C.m} {z : Point n → Point C.k}
      {r : Point n → ℝ} {s : Point n → Point C.m}, Tuple y → Tuple z → Term r → Tuple s →
        Tuple (fun x ↦ F (y x) (z x) (r x) (s x))) :
    DefPairMap C.S (A ×ˢ C.D) (fun p ↦ F p.1 p.2 (C.a p.1) (ψ p)) := by
  let d := C.m + C.k.val
  let n := d + q
  let y := fun p : Point n ↦ fstCoord C.m C.k.val (fstCoord d q p)
  let z := fun p : Point n ↦ last C.m C.k.val (fstCoord d q p)
  let v := last d q
  have hy : Tuple y := fun i ↦ first d q (i.castAdd C.k.val)
  have hz : Tuple z := fun i ↦ first d q (i.natAdd C.m)
  have hv : Tuple v := second d q
  have hd := Nat.add_pos_left C.positiveDim C.k.val
  have hn := Nat.add_pos_left hd q
  have hz' : Test C.S (fun x ↦ z x ∈ C.D) := by
    have hK : 0 < C.K + 1 := by linarith [C.hK]
    apply iff_test (hz.sq.lt (Formula.const ((C.K + 1) ^ 2)) C.S)
    intro x
    rw [C.disk,Metric.mem_ball,dist_zero_right,sq_lt_sq₀ (norm_nonneg _) hK.le]
  have htest : Test C.S (fun x ↦ ∃ r : ℝ, (y x ∈ C.U ∧ r = C.a (y x)) ∧
      ∃ s : Point C.m, ((y x,z x) ∈ W ×ˢ enlarged C ∧ s = ψ (y x,z x)) ∧
        v x = F (y x) (z x) r s) := by
    apply exists_real hn
    have h₁ := Nat.succ_pos n
    apply (scalar C.width.2.2 h₁ C.positiveDim (hy.lift 1) (second n 1 0)).conj
    apply exists_point h₁ C.positiveDim
    have h₂ := Nat.add_pos_left h₁ C.m
    have h₃ := graph (Rows.packed_def hψ) h₂ hd
      (((hy.cat hz).lift 1).lift C.m) (second _ C.m)
    simp only [Rows.packed,mem_preimage,Rows.joint,Function.comp_apply,unpack_cat] at h₃
    exact h₃.conj (((hv.lift 1).lift C.m).eq
      (hF ((hy.lift 1).lift C.m) ((hz.lift 1).lift C.m)
        ((second n 1 0).lift C.m) (second _ C.m)) C.S)
  unfold DefPairMap
  apply iff_test (((hy.mem hn C.positiveDim ha.2.1).conj hz').conj htest)
  intro x
  constructor
  · rintro ⟨⟨hx,hz₀⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,he⟩
    refine ⟨(y x,z x),⟨hx,hz₀⟩,?_⟩
    dsimp only
    rw [← he]
    unfold y z v
    rw [split_coords,split_coords]
  · rintro ⟨⟨a,b⟩,⟨hx,hz₀⟩,rfl⟩
    simp only [y,z,v,d,fstCoord_concat,last_concat]
    exact ⟨⟨hx,hz₀⟩,_,⟨hw (hs hx),rfl⟩,_,⟨⟨hs hx,disk_subset C hz₀⟩,rfl⟩,rfl⟩

#print axioms polynomial_graph

end DefinableGradient.NormalChart.Foot
