module

public import DefinableGradient.NoReturnDomain

/-! # Definability of the scalar expressions on the no-return collar -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable {S : OMinimal} {m d k : ℕ} {U W : Set (Point m)} {f g : Point m → ℝ}

/-- Lemma 2.59 (nri:s2:noreturn). Restriction to the open base, including the point. -/
theorem restrict {p : Point m → Point d} (hd : 0 < d) (hp : S.DefMap U p)
    (hw : S.DefSet W) (hs : W ⊆ U) : S.DefMap W p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact RankAux.point_def _ _ _
  exact S.defMap_subset hm hd hp hw hs

/-- Lemma 2.59 (nri:s2:noreturn). Read off an operator norm from its upper bounds. -/
theorem by_bounds (h : ∀ {n : ℕ}, 0 < n → ∀ {x : Point n → Point m} {r : Point n → ℝ},
    Tuple x → Term r → Test S (fun z ↦ x z ∈ U ∧ f (x z) ≤ r z)) : S.DefScalar U f := by
  let x := first m 1
  let y := second m 1 0
  have ht := all_reals (Nat.succ_pos m) (P := fun z r ↦
    (fstCoord m 1 z ∈ U ∧ f (fstCoord m 1 z) ≤ r) → last m 1 z 0 ≤ r)
    (both (h (Nat.succ_pos _) (x.lift 1) (second _ 1 0))
      ((y.lift 1).le (second _ 1 0) S))
  apply scalar_of_test
  apply iff_test ((h (Nat.succ_pos _) x y).conj ht)
  intro z
  exact ⟨fun ⟨⟨hz,hl⟩,hu⟩ ↦ ⟨hz,le_antisymm (hu _ ⟨hz,le_rfl⟩) hl⟩,
    fun ⟨hz,he⟩ ↦ ⟨⟨hz,he.ge⟩,fun r hr ↦ he.le.trans hr.2⟩⟩

/-- Lemma 2.59 (nri:s2:noreturn), operator norm of a rectangular definable matrix. -/
theorem op_def {N : Point m → Matrix (Fin d) (Fin k) ℝ} (hd : 0 < d) (hk : 0 < k)
    (hN : S.DefMap U (flatten ∘ N)) : S.DefScalar U (fun x ↦ ‖N x‖) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact RankAux.point_def _ _ _
  exact by_bounds (fun hn _ _ hx hr ↦ frame_bound_test hm hd hk hN hn hx hr)

/-- Lemma 2.59 (nri:s2:noreturn), norm of a definable vector. -/
theorem length_def {p : Point m → Point d} (hd : 0 < d) (hp : S.DefMap U p) :
    S.DefScalar U (fun x ↦ ‖p x‖) := by
  let x := first m 1
  let r := second m 1 0
  have h := exists_point (Nat.succ_pos m) hd (P := fun z w ↦
    (fstCoord m 1 z ∈ U ∧ w = p (fstCoord m 1 z)) ∧
    0 ≤ last m 1 z 0 ∧ (last m 1 z 0)^2 = ‖w‖^2)
    ((InverseGraph.map_test (Nat.add_pos_right _ hd) hd hp (x.lift d) (second _ d)).conj
      (((Formula.const 0).le (r.lift d) S).conj ((r.lift d).sq.eq (second _ d).sq S)))
  apply scalar_of_test
  apply iff_test h
  intro z
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,ha,he⟩
    exact ⟨hz,(sq_eq_sq₀ ha (norm_nonneg _)).mp he⟩
  · rintro ⟨hz,he⟩
    exact ⟨_,⟨hz,rfl⟩,he ▸ norm_nonneg _,congrArg (· ^ 2) he⟩

/-- Lemma 2.59 (nri:s2:noreturn), project the two scalar values in a formula. -/
theorem combine (hf : S.DefScalar U f) (hg : S.DefScalar U g) (p : ℝ → ℝ → ℝ → Prop)
    (ht : ∀ {n : ℕ} {a b c : Point n → ℝ}, Term a → Term b → Term c →
      Test S (fun z ↦ p (a z) (b z) (c z)))
    {w : Point m → ℝ} (he : ∀ x ∈ U, ∀ r, p (f x) (g x) r ↔ r = w x) :
    S.DefScalar U w := by
  let x := first m 1
  let r := second m 1 0
  let a := second (m+1) 2 0
  let b := second (m+1) 2 1
  have h := exists_point (Nat.succ_pos m) (by decide : 0 < 2) (P := fun z v ↦
    (fstCoord m 1 z ∈ U ∧ v 0 = f (fstCoord m 1 z)) ∧
    (fstCoord m 1 z ∈ U ∧ v 1 = g (fstCoord m 1 z)) ∧ p (v 0) (v 1) (last m 1 z 0))
    ((ScalarCounts.value_test (Nat.succ_pos _) hf (x.lift 2) a).conj
      ((ScalarCounts.value_test (Nat.succ_pos _) hg (x.lift 2) b).conj (ht a b (r.lift 2))))
  apply scalar_of_test
  apply iff_test h
  intro z
  constructor
  · rintro ⟨v,⟨hz,h₁⟩,⟨_,h₂⟩,hv⟩
    rw [h₁,h₂] at hv
    exact ⟨hz,(he _ hz _).mp hv⟩
  · rintro ⟨hz,hw⟩
    let x := fstCoord m 1 z
    exact ⟨WithLp.toLp 2 ![f x,g x],⟨hz,rfl⟩,⟨hz,rfl⟩,(he _ hz _).mpr hw⟩

/-- Lemma 2.59 (nri:s2:noreturn), the two successive collar minima. -/
theorem min_def (hf : S.DefScalar U f) (hg : S.DefScalar U g) :
    S.DefScalar U (fun x ↦ min (f x) (g x)) := by
  apply combine hf hg (fun a b c ↦ (a ≤ b ∧ c = a) ∨ (b ≤ a ∧ c = b))
    (fun a b c ↦ ((a.le b S).conj (c.eq a S)).disj ((b.le a S).conj (c.eq b S)))
  intro x _ r
  constructor
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact (min_eq_left h).symm
    · exact (min_eq_right h).symm
  · rintro rfl
    exact (le_total (f x) (g x)).imp (fun h ↦ ⟨h,min_eq_left h⟩) (fun h ↦ ⟨h,min_eq_right h⟩)

#print axioms restrict
#print axioms by_bounds
#print axioms op_def
#print axioms length_def
#print axioms combine
#print axioms min_def

end DefinableGradient.Barrier.NoReturn
