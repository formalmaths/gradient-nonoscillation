module

public import DefinableGradient.CapRangeBlocks

/-! # Midpoints outside the attained energy range -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open ScalarCounts WithLp
variable {l : ℕ} {a b : Fin l → ℝ} {σ τ : Fin l → Bool} {i j k : Fin l} {r : ℝ}

/-- Lemma 5.2 (lem:cap-components, eq:cap-component-gaps). An attained
value is strictly separated even when consecutive edges coincide. -/
theorem beyond (he : ∀ i, a i < b i ∨ a i = b i ∧ σ i = true ∧ τ i = true)
    (hg : ∀ i j, i < j → b i < a j ∨ b i = a j ∧ τ i = false ∧ σ j = false)
    (hr : r ∈ runImage (a k) (b k) (σ k) (τ k)) :
    (∀ j, k < j → r < a j) ∧ (∀ i, i < k → b i < r) := by
  obtain ⟨_,_,hs,_,hl,hu⟩ := edges (he k)
  constructor
  · intro j h
    rcases hg k j h with h|⟨h,hτ,_⟩
    · exact (hs hr).2.trans_lt h
    rw [← h]
    refine (hs hr).2.lt_of_ne fun h' ↦ ?_
    exact Bool.false_ne_true (hτ.symm.trans (hu.mp (h' ▸ hr)))
  · intro i h
    rcases hg i k h with h|⟨h,_,hσ⟩
    · exact h.trans_le (hs hr).1
    rw [h]
    refine (hs hr).1.lt_of_ne fun h' ↦ ?_
    exact Bool.false_ne_true (hσ.symm.trans (hl.mp (h'.symm ▸ hr)))

/-- Lemma 5.2 (lem:cap-components, it:cap-missing). A midpoint between
successive runs tells on which side an attained energy lies. -/
theorem separator (he : ∀ i, a i < b i ∨ a i = b i ∧ σ i = true ∧ τ i = true)
    (hg : ∀ i j, i < j → b i < a j ∨ b i = a j ∧ τ i = false ∧ σ j = false)
    (hij : j.val = i.val + 1) (hr : r ∈ runImage (a k) (b k) (σ k) (τ k)) :
    (k ≤ i → r < (b i + a j) / 2) ∧ (i < k → (b i + a j) / 2 < r) := by
  obtain ⟨hl,hu⟩ := beyond he hg hr
  constructor
  · intro hk
    have h₁ := hl j (by omega)
    have h₂ : r ≤ b i := by
      rcases hk.eq_or_lt with rfl|hlt
      · exact ((edges (he _)).2.2.1 hr).2
      exact (hl i hlt).le.trans (edges (he i)).2.1
    linarith
  · intro hk
    have h₁ := hu i hk
    have h₂ : a j ≤ r := by
      rcases (show j ≤ k by omega).eq_or_lt with rfl|hlt
      · exact ((edges (he _)).2.2.1 hr).1
      exact (edges (he j)).2.1.trans (hu j hlt).le
    linarith

/-- Lemma 5.2 (lem:cap-components, it:cap-missing). Definability of γ
in the proof, in addition to its continuity in the statement. -/
theorem midpoint_def {S : OMinimal} {m : ℕ} {V : Set (Point m)}
    {f g : Point m → ℝ} (hf : S.DefScalar V f) (hg : S.DefScalar V g) :
    S.DefScalar V (fun x ↦ (f x + g x) / 2) :=
  Barrier.NoReturn.combine hf hg (fun a b t ↦ t = (a+b) * (2 : ℝ)⁻¹)
    (fun a b t ↦ t.eq ((a.add b).mul (Formula.const _)) S)
    (by intros; rw [div_eq_mul_inv])

#print axioms beyond
#print axioms separator
#print axioms midpoint_def

end DefinableGradient.Bands.Components
