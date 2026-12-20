module

public import DefinableGradient.LevelChainPull

/-! # Approximating the selected data at exactly the same energy -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile)

/-- Lemma 3.23 (lem:level-chain, eq:level-approximation), exact energy
and error strictly below s in the ordered Euclidean triple. -/
def approximates (w : Point C.m × ℝ) (s : ℝ) (u : Point C.k) : Prop :=
  ((w.1,u) ∈ C.DK ∧ C.H (w.1,u) = w.2) ∧
    ‖triple (C.data (w.1,u)) - triple (C.f w)‖ < s

/-- Lemma 3.23 (lem:level-chain), existence for every positive error
by the fixed-level closure and the selection hypothesis of 3.22. -/
theorem exists_approximation {w} (hw : w ∈ C.E) {s : ℝ} (hs : 0 < s) :
    ∃ u, approximates C w s u := by
  obtain ⟨p,hp⟩ := (Choice.fixed_properties C.toLevel hw).1
  have h := (C.definitions.2.2.2.2.2.2 w hw p hp).1
  have ht := (Choice.closure_iff C.toLevel hw (triple (C.f w))).mp (by
    rw [Choice.read_triple]; exact h)
  obtain ⟨u,v,⟨hu,hv⟩,hd⟩ := ht s hs
  refine ⟨u,hu,?_⟩
  rw [← hv,Choice.triple_read,norm_sub_rev]
  exact (sq_lt_sq₀ (norm_nonneg _) hs.le).mp hd

/-- Lemma 3.23 (lem:level-chain), definability of the approximation
predicate over the set of attained energies. -/
theorem approximation_test {n : ℕ} {t : Point n → Point (C.m.val + 1)}
    {s : Point n → ℝ} {u : Point n → Point C.k} (hn : 0 < n) (ht : Tuple t)
    (hs : Term s) (hu : Tuple u) :
    Test C.S (fun i ↦ Choice.readPair (t i) ∈ C.E ∧ 0 < s i ∧
      approximates C (Choice.readPair (t i)) (s i) (u i)) := by
  let d := Choice.size C.toLevel
  have hd : 0 < d := Nat.add_pos_left C.k.pos _
  have hy : Tuple (fun i ↦ (Choice.readPair (t i)).1) := fun j ↦ ht (j.castAdd _)
  have hr : Term (fun i ↦ (Choice.readPair (t i)).2) := ht ((0 : Fin 1).natAdd C.m.val)
  have hg : C.S.DefMap (Cap.pair '' C.E) (fun x ↦ triple (C.f (Choice.readPair x))) := by
    unfold OMinimal.DefMap
    rw [image_image]
    simp only [Choice.read_pair]
    exact C.definitions.2.2.2.2.1
  have h : Test C.S (fun i ↦ ∃ a : Point d, ∃ v : Point d,
      (t i ∈ Cap.pair '' C.E ∧ a = triple (C.f (Choice.readPair (t i)))) ∧
      ((((Choice.readPair (t i)).1,u i) ∈ C.DK ∧
        C.H ((Choice.readPair (t i)).1,u i) = (Choice.readPair (t i)).2) ∧
        Choice.coordinates C.m C.k v = C.data ((Choice.readPair (t i)).1,u i)) ∧
      ‖v - a‖ ^ 2 < (s i)^2) := by
    apply exists_point hn hd
    apply exists_point (Nat.add_pos_left hn _) hd
    have hn' := Nat.add_pos_right (n+d) hd
    exact (graph hg hn' (Nat.succ_pos _) ((ht.lift d).lift d) ((second n d).lift d)).conj
      ((Choice.data_test C.toLevel hn' ((hy.lift d).lift d) ((hu.lift d).lift d)
        (second _ _) ((hr.lift d).lift d)).conj
        (((second (n+d) d).sub ((second n d).lift d)).sq.lt ((hs.lift d).lift d).sq C.S))
  apply iff_test (((Formula.const 0).lt hs C.S).conj h)
  intro i
  constructor
  · rintro ⟨hsi,_,v,⟨hw,rfl⟩,⟨hu',hv⟩,he⟩
    refine ⟨?_,hsi,hu',?_⟩
    · obtain ⟨z,hz,hz'⟩ := hw
      rwa [← hz',Choice.read_pair]
    · rw [← hv,Choice.triple_read]
      exact (sq_lt_sq₀ (norm_nonneg _) hsi.le).mp he
  · rintro ⟨hw,hsi,hu',he⟩
    exact ⟨hsi,_,_,⟨⟨_,hw,Choice.pair_read _⟩,rfl⟩,⟨hu',Choice.read_triple _⟩,
      (sq_lt_sq₀ (norm_nonneg _) hsi.le).mpr he⟩

#print axioms approximates
#print axioms exists_approximation
#print axioms approximation_test

end DefinableGradient.Levels.ChainRule
