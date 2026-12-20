module

public import DefinableGradient.RowsSup

/-! # Definable choice tests for tuples of differential rows -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp FrameCalc
variable {S : OMinimal} {m n q : ℕ} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ}
variable {r k : ℕ}

/-- Lemma 3.10 (lem:rows), the l-th point of an ordered tuple in Z. -/
def block (p : Point (r * n)) (l : Fin r) : Point n := toLp 2 (unflat r n p l)

/-- Lemma 3.10 (lem:rows), test the block by its coordinates. -/
theorem block_terms {p : Point k → Point (r * n)} (hp : Tuple p) (l : Fin r) :
    Tuple (fun w ↦ block (p w) l) := fun j ↦ hp (finProdFinEquiv (l,j))

/-- Lemma 3.10 (lem:rows), the matrix of chosen rows. -/
def chosen (f : Point m × Point n → Point q) (θ : Point m × Point n → ℝ)
    (i : Fin r → Fin q) (y : Point m) (z : Fin r → Point n) :=
  Matrix.of (fun l j ↦ vector f θ (i l) y (z l) j)

/-- Lemma 3.10 (lem:rows), the graph of all r choices at fixed indices. -/
theorem chosen_graph
    (hv : ∀ i, S.DefMap (packed (U ×ˢ Z))
      (fun p ↦ vector f θ i (fstCoord m n p) (last m n p)))
    (hm : 0 < m) (hu : S.DefSet U) (hk : 0 < k) {y : Point k → Point m}
    {p : Point k → Point (r * n)} {A : Point k → Matrix (Fin r) (Fin m) ℝ}
    (hy : Tuple y) (hp : Tuple p) (ha : Terms A) (i : Fin r → Fin q) :
    Test S (fun w ↦ y w ∈ U ∧ (∀ l, block (p w) l ∈ Z) ∧
      A w = chosen f θ i (y w) (block (p w))) := by
  have h := Test.all _ (fun l : Fin r ↦ graph (hv (i l)) hk (Nat.add_pos_left hm n)
    (hy.cat (block_terms hp l)) (show Tuple (fun w ↦ (toLp 2 (A w l) : Point m)) from ha l))
  apply iff_test ((hy.mem hk hm hu).conj h)
  intro w
  simp only [packed,mem_preimage,unpack_cat,mem_prod,fstCoord_concat,last_concat]
  apply and_congr_right
  intro hbase
  constructor
  · intro h'
    refine ⟨fun l ↦ (h' l).1.2,?_⟩
    ext l j
    exact congrArg (fun v : Point m ↦ v j) (h' l).2
  · rintro ⟨hz,he⟩ l
    rw [he]
    exact ⟨⟨hbase,hz l⟩,rfl⟩

/-- Lemma 3.10 (lem:rows, eq:row-volume), the set of choices giving
at least half the supremum, written as comparisons with all tuples. -/
def candidates (f : Point m × Point n → Point q) (θ : Point m × Point n → ℝ)
    (U : Set (Point m)) (Z : Set (Point n)) (i : Fin r → Fin q) (y : Point m) :=
  {p : Point (r * n) | y ∈ U ∧ (∀ l, block p l ∈ Z) ∧
    0 < volume (chosen f θ i y (block p)) ∧ ∀ B ∈ tuples (vectors f θ Z y) r,
      volume B ≤ 2 * volume (chosen f θ i y (block p))}

/-- Lemma 3.10 (lem:rows), definability of the candidate relation for positive rank. -/
theorem candidates_def
    (hv : ∀ i, S.DefMap (packed (U ×ˢ Z))
      (fun p ↦ vector f θ i (fstCoord m n p) (last m n p)))
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hu : S.DefSet U) (i : Fin r → Fin q) :
    Cover.Fibers S (candidates f θ U Z i) := by
  let d := r*m
  let k := m+r*n
  let y := fstCoord m (r * n)
  let p := last m (r * n)
  have hk : 0 < k := Nat.add_pos_left hm _
  have hd : 0 < d := Nat.mul_pos hr hm
  have ht : Test S (fun w ↦ ∃ a : Point d,
      (y w ∈ U ∧ (∀ l, block (p w) l ∈ Z) ∧ unflat r m a = chosen f θ i (y w) (block (p w))) ∧
      0 < volume (unflat r m a) ∧ ∀ b : Point d,
        (y w ∈ U ∧ unflat r m b ∈ tuples (vectors f θ Z (y w)) r) →
        volume (unflat r m b) ≤ 2 * volume (unflat r m a)) := by
    apply exists_point hk hd
    have hk' := Nat.add_pos_left hk d
    have hA : Terms (fun w ↦ unflat r m (last k d w)) := Terms.unpack (second _ _)
    have hy := (first m (r * n)).lift d
    refine Test.conj (chosen_graph hv hm hu hk' hy ((second m (r * n)).lift d) hA i)
      ((positive_test hA S).conj ?_)
    apply all_points hk' hd
    have hB : Terms (fun w ↦ unflat r m (last (k+d) d w)) := Terms.unpack (second _ _)
    exact both (tuple_test hv hm hn (Nat.add_pos_right _ hd) (hy.lift d) hB hu)
      (comparison_test (Terms.unpack ((second k d).lift d)) hB S)
  apply iff_test ht
  intro w
  constructor
  · rintro ⟨a,⟨hy,hz,he⟩,hp,hb⟩
    rw [he] at hp hb
    refine ⟨hy,hz,hp,fun B hB ↦ ?_⟩
    simpa only [unflat_flatten] using hb (flatten B) ⟨hy,by rwa [unflat_flatten]⟩
  · rintro ⟨hy,hz,hp,hb⟩
    refine ⟨flatten (chosen f θ i (y w) (block (p w))),?_⟩
    rw [unflat_flatten]
    exact ⟨⟨hy,hz,rfl⟩,hp,fun b h ↦ hb _ h.2⟩

#print axioms block
#print axioms block_terms
#print axioms chosen
#print axioms chosen_graph
#print axioms candidates
#print axioms candidates_def

end DefinableGradient.NormalChart.Rows
