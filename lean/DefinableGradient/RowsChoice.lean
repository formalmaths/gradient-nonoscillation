module

public import DefinableGradient.RowsCandidates

/-! # Definable selection of rows and fixed indices -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp
variable {S : OMinimal} {m n q : ℕ} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ}
variable {r : ℕ}

/-- Lemma 3.10 (lem:rows), a tuple in the r-fold product can be
realized by a tuple of indices and points of Z. -/
theorem realize {y : Point m} (hy : y ∈ U)
    (hb : Bornology.IsBounded (vectors f θ Z y))
    (hr : Module.finrank ℝ (Submodule.span ℝ (vectors f θ Z y)) = r) :
    ∃ i : Fin r → Fin q, (candidates f θ U Z i y).Nonempty := by
  obtain ⟨A,ha,hmax⟩ := half_volume hb hr
  have h (l : Fin r) : ∃ i z, z ∈ Z ∧ (toLp 2 (A l) : Point m) = vector f θ i y z := by
    obtain ⟨_,⟨i,z,hz,rfl⟩,he⟩ := ha l
    exact ⟨i,z,hz,he.symm⟩
  choose i z hz he using h
  let p := flatten (Matrix.of (fun l j ↦ z l j))
  have hp (l) : block p l = z l := by
    unfold block p
    rw [unflat_flatten]
    rfl
  have heq : chosen f θ i y (block p) = A := by
    ext l j
    rw [chosen,Matrix.of_apply,hp,← he]
  refine ⟨i,p,hy,fun l ↦ (hp l).symm ▸ hz l,?_⟩
  rw [heq]
  exact (half_iff hb ha).mp hmax

/-- Lemma 3.10 (lem:rows), recovering the individual auxiliary points
from the definable choice on the product. -/
theorem block_map (hm : 0 < m) (hn : 0 < n) {p : Point m → Point (r * n)}
    (hp : S.DefMap U p) (l : Fin r) : S.DefMap U (fun y ↦ block (p y) l) := by
  have hd : 0 < r*n := Nat.mul_pos (Nat.zero_lt_of_lt l.isLt) hn
  have h := exists_point (Nat.add_pos_left hm n) hd (P := fun w v ↦
    (fstCoord m n w ∈ U ∧ v = p (fstCoord m n w)) ∧ last m n w = block v l)
    ((graph hp (Nat.add_pos_right _ hd) hm ((first m n).lift _) (second _ _)).conj
      (((second m n).lift _).eq (block_terms (second _ _) l) S))
  apply map_of_test
  apply iff_test h
  intro w
  exact ⟨fun ⟨_,⟨hu,he⟩,hb⟩ ↦ ⟨hu,by rwa [he] at hb⟩,fun h ↦ ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

/-- Lemma 3.10 (lem:rows), the chosen matrix belongs to the family of
row tuples at y, also for the empty tuple. -/
theorem chosen_mem {y : Point m} (f : Point m × Point n → Point q)
    (θ : Point m × Point n → ℝ) (i : Fin r → Fin q) {z : Fin r → Point n}
    (hz : ∀ l, z l ∈ Z) : chosen f θ i y z ∈ tuples (vectors f θ Z y) r :=
  fun l ↦ ⟨_,⟨i l,z l,hz l,rfl⟩,rfl⟩

/-- Lemma 3.10 (lem:rows), the finite case split on indices and definable
choice for the whole tuple on a member of the complete family. -/
theorem choose_rows {m : ℕ+} {U V : Set (Point m)} {𝓣 : Set (Set (Point m))}
    {f : Point m × Point n → Point q} {θ : Point m × Point n → ℝ}
    (hT : CompleteOpenFamily (m := m) S U 𝓣) (hV : V ∈ 𝓣) (hn : 0 < n)
    (hv : ∀ i, S.DefMap (packed (U ×ˢ Z))
      (fun p ↦ vector f θ i (fstCoord m n p) (last m n p)))
    (hr : ∀ y ∈ V, Bornology.IsBounded (vectors f θ Z y) ∧
      Module.finrank ℝ (Submodule.span ℝ (vectors f θ Z y)) = r) :
    ∃ W ∈ 𝓣, W ⊆ V ∧ ∃ (i : Fin r → Fin q) (z : Fin r → Point m → Point n),
      (∀ l, S.DefMap W (z l) ∧ MapsTo (z l) W Z) ∧
      ∀ y ∈ W, 0 < sSup (volume '' tuples (vectors f θ Z y) r) ∧
        sSup (volume '' tuples (vectors f θ Z y) r) ≤
          2 * volume (chosen f θ i y (fun l ↦ z l y)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr'
  · refine ⟨V,hV,Subset.rfl,Fin.elim0,Fin.elim0,fun l ↦ Fin.elim0 l,?_⟩
    intro y hy
    obtain ⟨A,_,hp,hle⟩ := half_volume (hr y hy).1 (hr y hy).2
    refine ⟨hp,?_⟩
    simpa only [volume,Matrix.det_isEmpty] using hle
  let A (i : Fin r → Fin q) := {y ∈ V | (candidates f θ U Z i y).Nonempty}
  have hd (i) := candidates_def hv m.pos hn hr' hT.base i
  have hs (i) : A i ⊆ U := fun _ h ↦ (hT.members _ hV).1 h.1
  have ha (i) : S.DefSet (A i) := by
    have h := exists_point m.pos (Nat.mul_pos hr' hn) (P := fun y p ↦ p ∈ candidates f θ U Z i y)
      (hd i)
    exact Test.conj (P := fun y ↦ y ∈ V) (hT.members _ hV).2 h
  have hcov (y) (hy : y ∈ V) : ∃ i, y ∈ A i := by
    obtain ⟨i,hi⟩ := realize ((hT.members _ hV).1 hy) (hr y hy).1 (hr y hy).2
    exact ⟨i,hy,hi⟩
  obtain ⟨i,hi⟩ := finite_case hT hV hs ha hcov
  obtain ⟨p,hp,hp'⟩ := (hd i).choice m.pos (Nat.mul_pos hr' hn) (ha i) (fun _ h ↦ h.2)
  refine ⟨A i,hi,fun _ h ↦ h.1,i,fun l y ↦ block (p y) l,
    fun l ↦ ⟨block_map m.pos hn hp l,fun y h ↦ (hp' y h).2.1 l⟩,?_⟩
  intro y hy
  exact (half_iff (hr y hy.1).1 (chosen_mem f θ i (hp' y hy).2.1)).mpr (hp' y hy).2.2

#print axioms realize
#print axioms block_map
#print axioms chosen_mem
#print axioms choose_rows

end DefinableGradient.NormalChart.Rows
