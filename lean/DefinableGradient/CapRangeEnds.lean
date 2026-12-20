module

public import DefinableGradient.CapRangeCodes

/-! # Recovering the graph indices and endpoint flags -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open ScalarCounts WithLp
variable {q l : ℕ} {R : Finset ℕ}
    {a b : Fin l → ℕ} {s t : Fin l → Fin q} {σ τ : Fin l → Bool}

/-- Lemma 5.2 (lem:cap-components, eq:cap-runs). Read off the first
and last graph and the two end flags of each run. -/
theorem endpoints (h : ∀ i, 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2 * q) :
    ∃ (s t : Fin l → Fin q) (σ τ : Fin l → Bool),
      (∀ i, a i = 2 * ((s i).val + 1) + (if σ i then 0 else 1)) ∧
      ∀ i, b i + (if τ i then 0 else 1) = 2 * ((t i).val + 1) := by
  refine ⟨fun i ↦ ⟨a i / 2 - 1,by have := h i; omega⟩,
    fun i ↦ ⟨(b i + 1) / 2 - 1,by have := h i; omega⟩,
    fun i ↦ decide (a i % 2 = 0),fun i ↦ decide (b i % 2 = 0),?_,?_⟩
  · intro i
    have := h i
    simp only [decide_eq_true_eq]
    split <;> omega
  · intro i
    have := h i
    simp only [decide_eq_true_eq]
    split <;> omega

/-- Lemma 5.2 (lem:cap-components, eq:cap-run-order). Coincident endpoints
within one run are both included. Coincident endpoints of different runs
are both excluded. -/
theorem endpoint_order (h : ∀ i, 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2 * q)
    (hgap : ∀ i j, i < j → b i + 1 < a j)
    (hl : ∀ i, a i = 2 * ((s i).val + 1) + (if σ i then 0 else 1))
    (hr : ∀ i, b i + (if τ i then 0 else 1) = 2 * ((t i).val + 1)) :
    (∀ i, s i < t i ∨ s i = t i ∧ σ i = true ∧ τ i = true) ∧
    (∀ i j, i < j → t i < s j ∨ t i = s j ∧ τ i = false ∧ σ j = false) := by
  constructor
  · intro i
    have hh := h i
    have h₁ := hl i
    have h₂ := hr i
    cases h₃ : σ i <;> cases h₄ : τ i <;> simp [h₃,h₄] at h₁ h₂ ⊢ <;> omega
  · intro i j hij
    have hh := hgap i j hij
    have h₁ := hl j
    have h₂ := hr i
    cases h₃ : σ j <;> cases h₄ : τ i <;> simp [h₃,h₄] at h₁ h₂ ⊢ <;> omega

/-- Lemma 5.2 (lem:cap-components, eq:cap-run-image). The interval carried
by one run, with its own two endpoint flags. -/
def runImage (x y : ℝ) (u v : Bool) :=
  Ioo x y ∪ {r | r = x ∧ u = true} ∪ {r | r = y ∧ v = true}

/-- Lemma 5.2 (lem:cap-components, eq:cap-blocks). A scalar belongs to
the run interval exactly when its code lies between the two run ends. -/
theorem run_image (hl : ∀ i, a i = 2 * ((s i).val + 1) + (if σ i then 0 else 1))
    (hr : ∀ i, b i + (if τ i then 0 else 1) = 2 * ((t i).val + 1))
    (h : ∀ i, a i ≤ b i)
    {f : Fin q → ℝ} {r : ℝ} {n : ℕ}
    (hn : ∀ i, (r < f i ↔ n < 2 * (i.val + 1)) ∧ (f i < r ↔ 2 * (i.val + 1) < n))
    (i : Fin l) :
    r ∈ runImage (f (s i)) (f (t i)) (σ i) (τ i) ↔ a i ≤ n ∧ n ≤ b i := by
  have he (j) : r = f j ↔ n = 2 * (j.val + 1) := by
    rw [eq_iff_le_not_lt,← not_lt,(hn j).1,(hn j).2]
    omega
  simp only [runImage,mem_union,mem_ofPred_eq,mem_Ioo,he,(hn (s i)).2,(hn (t i)).1]
  have hh := h i
  have h₁ := hl i
  have h₂ := hr i
  cases h₃ : σ i <;> cases h₄ : τ i <;> simp [h₃,h₄] at h₁ h₂ ⊢ <;> omega

#print axioms endpoints
#print axioms endpoint_order
#print axioms runImage
#print axioms run_image

end DefinableGradient.Bands.Components
