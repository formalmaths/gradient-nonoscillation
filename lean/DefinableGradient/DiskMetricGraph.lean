module

public import DefinableGradient.DiskMetricStacked

/-! # The graph test and the order of columns -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric), graph test on a product in the
same coordinate order as DefPairMap. -/
theorem product_graph {m k q : ℕ} (hm : 0 < m) {S : OMinimal}
    {O : Set (Point m)} {D : Set (Point k)} {F : Point m × Point k → Point q}
    (ht : ∀ {n : ℕ} {y : Point n → Point m} {z : Point n → Point k}
      {v : Point n → Point q}, 0 < n → Tuple y → Tuple z → Tuple v →
        Test S (fun x ↦ (y x, z x) ∈ O ×ˢ D ∧ v x = F (y x, z x))) :
    DefPairMap S (O ×ˢ D) F := by
  let y := fun x ↦ fstCoord m k (fstCoord (m+k) q x)
  let z := fun x ↦ last m k (fstCoord (m+k) q x)
  have hy : Tuple y := fun i ↦ first (m+k) q (i.castAdd k)
  have hz : Tuple z := fun i ↦ first (m+k) q (i.natAdd m)
  unfold DefPairMap
  apply iff_test (ht (Nat.add_pos_left (Nat.add_pos_left hm k) q) hy hz (second _ q))
  intro t
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨(y t,z t),hx,?_⟩
    dsimp only
    rw [← he]
    unfold y z
    rw [split_coords,split_coords]
  · rintro ⟨⟨u,v⟩,hx,rfl⟩
    simp only [y,z,fstCoord_concat,last_concat]
    exact ⟨hx,trivial⟩

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric), read the entries of the definable
frame in column order. -/
theorem frame_columns_test {n : ℕ} {u : Point n → Point C.m}
    {v : Point n → Point (C.k.val * (dim C.m C.k).val)}
    (hn : 0 < n) (hu : Tuple u) (hv : Tuple v) :
    Test C.S (fun x ↦ u x ∈ C.U ∧ v x = flatten (C.N (u x))ᵀ) := by
  let d := (dim C.m C.k).val
  have h : Tuple (fun x ↦ flatten (unflat C.k.val d (v x))ᵀ) := fun i ↦
    (FrameCalc.Terms.unpack hv).tr (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  apply iff_test (graph C.frame.2 hn C.positiveDim hu h)
  intro x
  refine and_congr_right fun _ ↦ ?_
  change flatten (unflat C.k.val d (v x))ᵀ = flatten (C.N (u x)) ↔ _
  constructor
  · intro he
    have he' := congrArg (fun t ↦ flatten (unflat d C.k.val t)ᵀ) he
    rwa [unflat_flatten,unflat_flatten,transpose_transpose,FrameCalc.flatten_decode] at he'
  · intro he
    rw [he,unflat_flatten,transpose_transpose]

#print axioms product_graph
#print axioms frame_columns_test

end DefinableGradient.NormalChart.DiskMetric
