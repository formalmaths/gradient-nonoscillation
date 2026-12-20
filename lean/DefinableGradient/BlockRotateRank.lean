module

public import DefinableGradient.RankReduction
public import DefinableGradient.Quantifiers

/-!
# Theorem 2.22 (nri:block), invariance of the rank bound under orthogonal maps

The graph arguments apply even to reference maps with a zero-dimensional source.
-/

@[expose] public section
noncomputable section
open Set

namespace DefinableGradient
open Formula Minimum OMinimal

variable {S : OMinimal} {k m d : ℕ}

/-- Theorem 2.22 (nri:block), each rotated coordinate is a linear combination. -/
theorem Formula.Tuple.rotate {v : Point k → Point d} (hv : Tuple v)
    (R : Point d ≃ₗᵢ[ℝ] Point d) : Tuple (fun x ↦ R (v x)) := by
  let A := Matrix.toEuclideanLin.symm R.toLinearEquiv.toLinearMap
  have he (z : Point d) : R z = Matrix.toEuclideanLin A z := by simp [A]
  intro i
  simp only [he]
  exact Term.sum (p := fun j x ↦ A i j * v x j)
    (fun j ↦ (Formula.const (A i j)).mul (hv j))

/-- Theorem 2.22 (nri:block), image of a definable set by an orthogonal map. -/
theorem rotate_defSet {A : Set (Point d)} (ha : S.DefSet A) (R : Point d ≃ₗᵢ[ℝ] Point d) :
    S.DefSet (R '' A) := by
  by_cases hd : 0 < d
  · apply iff_test (Q := fun x ↦ x ∈ R '' A) (((Formula.identity d).rotate R.symm).mem hd hd ha)
    intro x
    constructor
    · exact fun hx ↦ ⟨_, hx, R.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [R.symm_apply_apply]
  · obtain rfl : d = 0 := by omega
    exact S.all_zero _

/-- Theorem 2.22 (nri:block), orthogonal changes on both factors of a graph. -/
theorem rotate_graph {E : Set (Point m)} {γ : Point m → Point d} (hg : S.DefMap E γ)
    (R : Point m ≃ₗᵢ[ℝ] Point m) (T : Point d ≃ₗᵢ[ℝ] Point d) :
    S.DefMap (R '' E) (T ∘ γ ∘ R.symm) := by
  by_cases h : 0 < m + d
  · apply map_of_test
    apply iff_test ((((first m d).rotate R.symm).cat
      ((second m d).rotate T.symm)).mem h h hg)
    intro z
    constructor
    · rintro ⟨x, hx, he⟩
      have hx' := congrArg (fstCoord m d) he
      have hy' := congrArg (last m d) he
      simp only [fstCoord_concat] at hx'
      simp only [last_concat] at hy'
      subst x
      refine ⟨⟨_, hx, R.apply_symm_apply _⟩, ?_⟩
      simp only [Function.comp_apply, hy', T.apply_symm_apply]
    · rintro ⟨⟨x, hx, he⟩, hy⟩
      exact ⟨x, hx, by simp only [hy, Function.comp_apply, ← he, R.symm_apply_apply,
        T.symm_apply_apply]⟩
  · obtain rfl : m = 0 := by omega
    obtain rfl : d = 0 := by omega
    exact S.all_zero _

/-- Theorem 2.22 (nri:block), postcomposition of a definable reference map. -/
theorem rotate_defMap {E : Set (Point m)} {γ : Point m → Point d} (hg : S.DefMap E γ)
    (R : Point d ≃ₗᵢ[ℝ] Point d) : S.DefMap E (R ∘ γ) := by
  simpa using! rotate_graph hg (LinearIsometryEquiv.refl ℝ _) R

/-- Theorem 2.22 (nri:block), transport of the scalar potential. -/
theorem rotate_defScalar {U : Set (Point d)} {F : Point d → ℝ} (hf : S.DefScalar U F)
    (R : Point d ≃ₗᵢ[ℝ] Point d) : S.DefScalar (R '' U) (F ∘ R.symm) := by
  exact rotate_graph hf R (LinearIsometryEquiv.refl ℝ _)

#print axioms Formula.Tuple.rotate
#print axioms rotate_defSet
#print axioms rotate_graph
#print axioms rotate_defMap
#print axioms rotate_defScalar


/-- Theorem 2.22 (nri:block), pull reference data back by an orthogonal inverse.
The same filter, base, clearance function and inverse Lipschitz constant suffice. -/
theorem rotate_reference {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d} {𝓕 : Set (Set ℝ)}
    {E : Set (Point m)} {γ : Point m → Point d} {Q : ℝ → Point m} {ξ : ℝ → ℝ}
    (R : Point d ≃ₗᵢ[ℝ] Point d)
    (h : ReferenceData S (d := d) J (R ∘ x) 𝓕 E γ Q ξ) :
    ReferenceData S (d := d) J x 𝓕 E (R.symm ∘ γ) Q ξ := by
  refine ⟨h.time, h.definableDomain, ?_, ?_, rotate_defMap h.definable R.symm, ?_,
    h.range, h.complete, h.nonneg, h.clearance, h.vanishing, ?_⟩
  · rw [image_comp]
    exact R.symm.isometry.lipschitzWith.isBounded_image h.bounded
  · intro a ha b hb he
    exact h.injective ha hb (R.symm.injective he)
  · obtain ⟨C, hC, hdist⟩ := h.inverse
    refine ⟨C, hC, fun a ha b hb ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, R.symm.isometry.dist_eq]
    exact hdist a ha b hb
  · have hd (t : ℝ) : ‖x t - (R.symm ∘ γ) (Q t)‖ = ‖(R ∘ x) t - γ (Q t)‖ := by
      rw [← R.norm_map (x t - _), map_sub, Function.comp_apply, R.apply_symm_apply]
      rfl
    simp only [hd]
    exact h.approximation

/-- Theorem 2.22 (nri:block), the lower rank bound is invariant under rotation. -/
theorem rotate_rank {S : OMinimal} {d j : ℕ+} {J : Set ℝ} {x : ℝ → Point d}
    {hj : j ≤ d} {hne : J.Nonempty} {ho : IsOpen J} {hi : J.OrdConnected}
    (hr : RankBound S d j J x hj hne ho hi) (R : Point d ≃ₗᵢ[ℝ] Point d) :
    RankBound S d j J (R ∘ x) hj hne ho hi := by
  intro 𝓕 A hA E γ Q ξ h
  obtain ⟨D, hD, M, hb⟩ := hr 𝓕 (R.symm '' A) (rotate_defSet hA R.symm) E
    (R.symm ∘ γ) Q ξ (rotate_reference R h)
  apply bounded_of_not_unbounded
  intro hu
  have hu' := (rotated_alternation R.symm (R ∘ x) A J 𝓕).mpr hu
  have he : R.symm ∘ (R ∘ x) = x := funext fun t ↦ R.symm_apply_apply (x t)
  rw [he] at hu'
  obtain ⟨I, hI, hiD, hc⟩ := hu' D hD (M.val + 1) (Nat.succ_pos _)
  have hle : M.val + 1 ≤ M.val := hb ⟨_, Nat.succ_pos _⟩ I hI hiD hc
  exact (Nat.not_succ_le_self _ hle)

#print axioms rotate_reference
#print axioms rotate_rank

end DefinableGradient
