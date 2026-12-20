module

public import DefinableGradient.LevelChainOriginal

/-! # The right comparison sets in the parameterized decomposition -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-sign), the right interval
must lie in the fiber and the comparison is with the original value. -/
def P (L : Set (Point p × Point m × ℝ)) (b : Point p × Point m × ℝ → Point k)
    (ν : Fin k) : Set (Point p × Point m × ℝ) :=
  {z ∈ L | ∃ δ : ℝ, 0 < δ ∧
    Ioo z.2.2 (z.2.2 + δ) ⊆ {x | (z.1,z.2.1,x) ∈ L} ∧
    ∀ x ∈ Ioo z.2.2 (z.2.2 + δ) ∩ {x | (z.1,z.2.1,x) ∈ L},
      b z ν ≤ b (z.1,z.2.1,x) ν}

/-- Lemma 3.24 (lem:band-cells), decoding the external parameter
and the pair (y,E). -/
def unpackExt {p m : ℕ} (x : Point (p + (m + 1))) :=
  (fstCoord p (m+1) x,Choice.readPair (last p (m+1) x))

/-- Lemma 3.24 (lem:band-cells), recover the three input slots. -/
theorem read_ext {p m : ℕ} (z : Point p × Point m × ℝ) :
    unpackExt (external z) = z := by
  rw [unpackExt,external,fstCoord_concat,last_concat,Choice.read_pair]

/-- Lemma 3.24 (lem:band-cells), every Euclidean tuple occurs. -/
theorem ext_read {p m : ℕ} (x : Point (p + (m + 1))) :
    external (unpackExt x) = x := by
  simp only [unpackExt,external,Choice.pair_read,split_coords]

/-- Lemma 3.24 (lem:band-cells, eq:parameter-sign), substitute one
of the first k components of the prescribed f in a graph test. -/
theorem coord_test (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    (ν : Fin k) {d : ℕ} {t : Point d → Point p} {y : Point d → Point m}
    {E r : Point d → ℝ} (hd : 0 < d) (ht : Tuple t) (hy : Tuple y) (hE : Term E) (hr : Term r) :
    Test S (fun i ↦ (t i, y i, E i) ∈ L ∧ r i = b (t i, y i, E i) ν) := by
  have hg : S.DefMap (external '' L) (f ∘ unpackExt) := by
    unfold OMinimal.DefMap
    rw [image_image]
    simp only [Function.comp_apply,read_ext]
    exact hf
  let e := fun i ↦ external (t i,y i,E i)
  have he : Tuple e := ht.cat (hy.cat hE.single)
  have h : Test S (fun i ↦ ∃ v : Point n,
      (e i ∈ external '' L ∧ v = f (unpackExt (e i))) ∧ r i = v (Fin.castLE hkn ν)) := by
    apply exists_point hd n.pos
    exact (graph hg (Nat.add_pos_left hd _) (Nat.add_pos_left p.pos _)
      (he.lift _) (second _ _)).conj ((hr.lift _).eq (second _ _ _) S)
  apply iff_test h
  intro i
  dsimp only [e] at *
  simp only [read_ext]
  constructor
  · rintro ⟨_,⟨⟨z,hz,heq⟩,rfl⟩,hr'⟩
    have h' := congrArg unpackExt heq
    rw [read_ext,read_ext] at h'
    subst z
    exact ⟨hz,hr'.trans (hb _ hz ν).symm⟩
  · rintro ⟨hz,rfl'⟩
    exact ⟨_,⟨mem_image_of_mem _ hz,rfl⟩,rfl'.trans (hb _ hz ν)⟩

#print axioms P
#print axioms unpackExt
#print axioms read_ext
#print axioms ext_read
#print axioms coord_test

end DefinableGradient.Levels.BandCells
