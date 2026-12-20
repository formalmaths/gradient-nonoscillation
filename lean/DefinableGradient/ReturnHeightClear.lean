module

public import DefinableGradient.ReturnHeightSmall
public import DefinableGradient.ReturnHeightSmooth

/-! # Clearance of the three selected observations -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp NormalChart.Rows
variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
local notation "T₀" => (Central.tripleSplit C.m)
local notation "P₀" => failures C W b τ l ρ φ i
local notation "A₀" => retained C W b τ l ρ φ i
local notation "R₀" => regular C W τ l ρ φ i
local notation "D₀" => (Set.prod (Set.prod W radialRange) (Ioo (0 : ℝ) ρ))
local notation "F₀" => (fun z : (Point C.m × ℝ) × ℝ ↦ row C φ i
  (Prod.fst (Prod.fst z)) (Prod.snd (Prod.fst z)) (Prod.snd z))

/-- Lemma 6.6 (nri:height, eq:height-metric).
Lemma 3.8 at the centers of the width balls makes the width
derivative and all three scaled derivatives simultaneously small. -/
theorem small_derivatives {V : Set (Point C.m)} (hV : V ∈ C.family)
    (ho : IsOpen V) {f : Point C.m → Point 3} (hd : C.S.DefMap V f)
    (hb : Bornology.IsBounded (f '' V)) (hc : ContDiffOn ℝ 1 f V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ C.family, U ⊆ V ∧ ∀ x ∈ U, ‖fderiv ℝ C.a x‖ ≤ ε ∧
      ∀ k : Fin 3, DifferentiableAt ℝ (fun u ↦ f u k) x ∧
        C.a x * ‖fderiv ℝ (fun u ↦ f u k) x‖ ≤ ε := by
  obtain ⟨U, hU, h⟩ := (clearance_original C).2.2.2 1 ε one_pos hε ⟨3, by decide⟩ V hV ho
    f hb hd hc
  have hh (x) (hx : x ∈ U) :=
    h x hx x (Metric.mem_closedBall_self (mul_nonneg zero_le_one (C.width.2.1 _ (hU.1 hx)).le))
  refine ⟨U, hU, fun x hx ↦ (hh x hx).1, ?_⟩
  intro x hx
  obtain ⟨hv, hh'⟩ := hh x hx
  have ha := (C.width.2.1 _ (hU.1 hx)).le
  have hnorm : ‖fderiv ℝ C.a x‖ + C.a x * ‖fderiv ℝ f x‖ ≤ ε :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (by rw [← add_assoc]; exact hh')
  refine ⟨(le_add_of_nonneg_right (mul_nonneg ha (norm_nonneg _))).trans hnorm, ?_⟩
  intro k
  obtain ⟨hk, hk'⟩ := component_bound
    ((hc.contDiffAt (ho.mem_nhds hv)).differentiableAt one_ne_zero) k
  exact ⟨hk, (mul_le_mul_of_nonneg_left hk' ha).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hnorm)⟩

/-- Lemma 6.6 (nri:height, eq:height-projection).
Exclude each projection in the complete family, take the finite
intersection of the complements, and retain its interior. -/
theorem all_rows (hW : W ∈ C.family) {P : Fin q → Set (Point C.m)}
    (hs : ∀ i, P i ⊆ W) (hd : ∀ i, C.S.DefSet (P i))
    (hx : ∀ i, ∃ V ∈ C.family, V ⊆ W \ P i) :
    ∃ U ∈ C.family, IsOpen U ∧ U ⊆ W ∧ ∀ x ∈ U, ∀ i, x ∉ P i := by
  have ht := C.complete_family
  have h (i) : C.U \ P i ∈ C.family := by
    apply (ht.choice _ ((hs i).trans hW.1) (hd i)).resolve_left
    intro hi
    obtain ⟨V, hV, hv⟩ := hx i
    obtain ⟨x, h₁, h₂⟩ := ht.member_nonempty (ht.inter_mem hV hi)
    exact (hv h₁).2 h₂
  have aux (s : Finset (Fin q)) :
      ∃ U ∈ C.family, U ⊆ W ∧ ∀ x ∈ U, ∀ i ∈ s, x ∉ P i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨W, hW, Subset.rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨V, hV, hv, h'⟩ := ih
      refine ⟨_, ht.inter_mem hV (h i), inter_subset_left.trans hv, ?_⟩
      intro x hx j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hx.2.2
      · exact h' x hx.1 j hj
  obtain ⟨V, hV, hv, h'⟩ := aux Finset.univ
  exact ⟨_, ht.interior_mem hV, isOpen_interior, interior_subset.trans hv,
    fun x hx i ↦ h' x (interior_subset hx) i (Finset.mem_univ _)⟩

#print axioms small_derivatives
#print axioms all_rows

end DefinableGradient.Return.Height
