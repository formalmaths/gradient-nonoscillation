module

public import DefinableGradient.LevelChainApprox

/-! # Definable choice of approximating points -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile) {p : ℕ+} {O : Set (Point p)}
  {Y : Point p → Point C.m} {f : Point p → ℝ} {b : Point p → Point C.m × ℝ}

/-- Lemma 3.23 (lem:level-chain), all positive errors are allowed. -/
def over {p : ℕ} (O : Set (Point p)) :=
  {x : Point (p+1) | fstCoord p 1 x ∈ O ∧ 0 < last p 1 x 0}

/-- Lemma 3.23 (lem:level-chain), every positive s is in the fiber. -/
theorem over_mem {z} (hz : z ∈ O) {s : ℝ} (hs : 0 < s) :
    concatenate z (singletonCoord s) ∈ over O := by
  simp only [over,mem_ofPred_eq,fstCoord_concat,last_concat]
  exact ⟨hz,hs⟩

/-- Lemma 3.23 (lem:level-chain), the parameter domain for choice. -/
theorem over_def (hO : C.S.DefSet O) : C.S.DefSet (over O) :=
  ((first p.val 1).mem (Nat.succ_pos _) p.pos hO).conj
    ((Formula.const 0).lt (second _ 1 0) C.S)

/-- Lemma 3.23 (lem:level-chain, eq:level-approximation), definable
choice on O × (0,∞) without changing the base or energy. -/
theorem choose (hO : C.S.DefSet O) (hd : C.S.DefMap O (Cap.pair ∘ b))
    (hb : MapsTo b O C.E) :
    ∃ v : Point (p.val + 1) → Point C.k, C.S.DefMap (over O) v ∧
      ∀ z ∈ O, ∀ s : ℝ, 0 < s →
        approximates C (b z) s (v (concatenate z (singletonCoord s))) := by
  let P := fun x : Point (p.val+1) ↦ {u | x ∈ over O ∧
    approximates C (b (fstCoord p.val 1 x)) (last p.val 1 x 0) u}
  have hp : Cover.Fibers C.S P := by
    let d := C.m.val+1
    let n := p.val+1+C.k.val
    have hn : 0 < n := Nat.add_pos_right _ C.k.pos
    let x := fstCoord (p.val+1) C.k.val
    let z := fun i ↦ fstCoord p.val 1 (x i)
    let s := fun i ↦ last p.val 1 (x i) 0
    let u := last (p.val+1) C.k.val
    have hx : Tuple x := first _ _
    have hz : Tuple z := fun j ↦ hx (j.castAdd 1)
    have hs : Term s := hx ((0 : Fin 1).natAdd p.val)
    have h : Test C.S (fun i ↦ ∃ t : Point d,
        (z i ∈ O ∧ t = Cap.pair (b (z i))) ∧ Choice.readPair t ∈ C.E ∧
        0 < s i ∧ approximates C (Choice.readPair t) (s i) (u i)) := by
      apply exists_point hn (Nat.succ_pos _)
      exact (graph hd (Nat.add_pos_left hn _) p.pos (hz.lift d) (second _ _)).conj
        (approximation_test C (Nat.add_pos_left hn _) (second _ _) (hs.lift d)
          ((second _ _).lift d))
    apply iff_test h
    intro i
    constructor
    · rintro ⟨_,⟨hz',rfl⟩,_,hs',ha⟩
      rw [Choice.read_pair] at ha
      exact ⟨⟨hz',hs'⟩,ha⟩
    · rintro ⟨⟨hz',hs'⟩,ha⟩
      exact ⟨_,⟨hz',rfl⟩,by rw [Choice.read_pair]; exact ⟨hb hz',hs',ha⟩⟩
  have hne (x) (hx : x ∈ over O) : (P x).Nonempty := by
    obtain ⟨u,hu⟩ := exists_approximation C (hb hx.1) hx.2
    exact ⟨u,hx,hu⟩
  obtain ⟨v,hv,hv'⟩ := hp.choice (Nat.succ_pos _) C.k.pos (over_def C hO) hne
  refine ⟨v,hv,?_⟩
  intro z hz s hs
  have h := (hv' _ (over_mem hz hs)).2
  rw [fstCoord_concat,last_concat] at h
  exact h

#print axioms over
#print axioms over_mem
#print axioms over_def
#print axioms choose

end DefinableGradient.Levels.ChainRule
