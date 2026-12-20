module

public import DefinableGradient.CoverPlanePieces

/-! # A single dominant coordinate on each simultaneous refinement -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open OMinimal Formula Minimum

variable {n : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), simultaneous directional comparison on one piece. -/
def Controls (D : Set (Point n)) (a b : Fin n) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, |x b - y b| ≤ |x a - y a|

/-- Lemma 2.37 (pre:cover). Pull back and intersect the finite covers of
all two-coordinate projections. Keep every combination, including when
a projection has lower dimension than the original set. -/
theorem comparable_refinement (hd : S.DefSet E)
    (hi : ∀ a b : Fin n, a ≠ b → PlanePieces S
      ((fun x : Point n ↦ concatenate (singletonCoord (x a)) (singletonCoord (x b))) '' E)) :
    ∃ T : Set (Set (Point n)), T.Finite ∧ (∀ x ∈ E, ∃ D ∈ T, x ∈ D) ∧
      ∀ D ∈ T, S.DefSet D ∧ ∀ a b, a ≠ b → Controls D a b ∨ Controls D b a := by
  classical
  let I := {p : Fin n × Fin n // p.1 ≠ p.2}
  let π (p : I) (x : Point n) :=
    concatenate (singletonCoord (x p.val.1)) (singletonCoord (x p.val.2))
  have h (p : I) : PlanePieces S (π p '' E) := hi _ _ p.property
  unfold PlanePieces at h
  choose Q hQ ht hcov using h
  let (p : I) : Fintype (Q p) := (hQ p).fintype
  let D (q : ∀ p : I, Q p) := {x ∈ E | ∀ p : I, π p x ∈ (q p).val}
  refine ⟨range D,finite_range _,?_,?_⟩
  · intro x hx
    have hx' (p : I) : ∃ W : Q p, π p x ∈ W.val := by
      obtain ⟨W,hW,hxW⟩ := hcov p _ (mem_image_of_mem (π p) hx)
      exact ⟨⟨W,hW⟩,hxW⟩
    choose q hq using hx'
    exact ⟨D q,mem_range_self q,hx,hq⟩
  · rintro _ ⟨q,rfl⟩
    constructor
    · apply (show Test S (fun x ↦ x ∈ E) from hd).conj
      apply Test.all
      intro p
      exact ((coord p.val.1).single.cat (coord p.val.2).single).mem
        p.val.1.pos (by decide) (ht p _ (q p).property).1
    · intro a b hab
      let p : I := ⟨(a,b),hab⟩
      rcases (ht p _ (q p).property).2 with hc | hc
      · left
        exact fun x hx y hy ↦ hc (π p x) (hx.2 p) (π p y) (hy.2 p)
      · right
        exact fun x hx y hy ↦ hc (π p x) (hx.2 p) (π p y) (hy.2 p)

#print axioms Controls
#print axioms comparable_refinement

/-- Lemma 2.37 (pre:cover). Successively compare each new coordinate
with a dominant coordinate for those considered so far. -/
theorem dominant_coordinate (o : Fin n)
    (hc : ∀ a b, a ≠ b → Controls E a b ∨ Controls E b a) :
    ∃ k : Fin n, ∀ i, Controls E k i := by
  have h (F : Finset (Fin n)) : ∃ k, ∀ i ∈ F, Controls E k i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨o,by simp⟩
    | @insert i F _ ih =>
      obtain ⟨k,hk⟩ := ih
      have hki : Controls E k i ∨ Controls E i k := by
        by_cases he : k = i
        · subst i
          exact Or.inl fun _ _ _ _ ↦ le_rfl
        · exact hc k i he
      rcases hki with hi | hi
      · refine ⟨k,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact hi
        · exact hk j h
      · refine ⟨i,?_⟩
        intro j hj x hx y hy
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact le_rfl
        · exact (hk j h x hx y hy).trans (hi x hx y hy)
  simpa using h Finset.univ

#print axioms dominant_coordinate

/-- Lemma 2.37 (pre:cover), eq:graph-prefix with one free coordinate.
The transposition moves the dominant coordinate to the first place. -/
theorem dominant_prefix (hn : 0 < n) {k : Fin n} (hk : ∀ i, Controls E k i) :
    ∃ R : Point n ≃ₗᵢ[ℝ] Point n, PrefixBound (R '' E) {⟨0,hn⟩} 1 := by
  let o : Fin n := ⟨0,hn⟩
  let σ := Equiv.swap o k
  let R : Point n ≃ₗᵢ[ℝ] Point n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have hR (x : Point n) (i : Fin n) : R x i = x (σ i) := rfl
  have hσ : σ o = k := Equiv.swap_apply_left o k
  refine ⟨R,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i hi
  have hp : 0 < i.val := Nat.pos_of_ne_zero fun h ↦
    hi (Finset.mem_singleton.mpr (Fin.ext h))
  let z := toLp 2 (fun t : Fin i.val ↦ (R x - R y) (t.castLE i.isLt.le))
  rw [one_mul,hR,hR]
  refine (hk (σ i) x hx y hy).trans ?_
  have hz := PiLp.norm_apply_le z ⟨0,hp⟩
  change ‖R x o - R y o‖ ≤ ‖z‖ at hz
  rwa [Real.norm_eq_abs,hR,hR,hσ] at hz

#print axioms dominant_prefix

/-- Lemma 2.37 (pre:cover), alternative proof at j = 1 from comparison
covers in all coordinate planes. The refinement covers every original
point. Each nonempty member yields a global definable Lipschitz graph. -/
theorem dominant_cover {S : OMinimal} {n : ℕ} (hn : 1 < n) {E : Set (Point n)}
    (hd : S.DefSet E)
    (hi : ∀ a b : Fin n, a ≠ b → PlanePieces S
      ((fun x : Point n ↦ concatenate (singletonCoord (x a)) (singletonCoord (x b))) '' E)) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point 1 → Point (n - 1)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) := by
  obtain ⟨T,hT,hc,ht⟩ := comparable_refinement hd hi
  let U := {D ∈ T | D.Nonempty}
  let _ : Fintype U := (hT.subset (show U ⊆ T from fun _ h ↦ h.1)).fintype
  have hp := zero_lt_one.trans hn
  have h (D : U) : ∃ R : Point n ≃ₗᵢ[ℝ] Point n, PrefixBound (R '' D.val) {⟨0,hp⟩} 1 := by
    obtain ⟨k,hk⟩ := dominant_coordinate ⟨0,hp⟩ (ht D.val D.property.1).2
    exact dominant_prefix hp hk
  choose R hR using h
  let A (D : U) := (R D, R D '' D.val)
  apply assemble hn (finite_range A)
  · intro x hx
    obtain ⟨D,hD,hxD⟩ := hc x hx
    let u : U := ⟨D,hD,x,hxD⟩
    exact ⟨A u,mem_range_self u,mem_image_of_mem (R u) hxD⟩
  · rintro _ ⟨D,rfl⟩
    exact ⟨rotate_defSet (ht D.val D.property.1).1 (R D),D.property.2.image (R D),
      {⟨0,hp⟩},1,by simp,zero_le_one,hR D⟩

#print axioms dominant_cover

end DefinableGradient.Cover
