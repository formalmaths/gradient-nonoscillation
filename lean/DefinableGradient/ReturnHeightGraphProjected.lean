module

public import DefinableGradient.ReturnHeightGraphTests

/-! # Regular, retained and projected failure sets -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands
open WithLp Central

variable (C : Width) {q : ℕ} {W : Set (Point C.m)} {O : Set (Point C.m × ℝ)}
  {b τ l ρ : ℝ} {φ : (Point C.m × ℝ) × ℝ → Point q}
local notation "T₀" => (Ioo (0 : ℝ) ρ)
local notation "A₀" => (Set.prod (Set.prod W radialRange) T₀)
local notation "X₀" => (tripleSplit C.m)
local notation "Q₀" => (Set.image (ContinuousLinearEquiv.symm X₀) A₀)
local notation "d₀" => (C.m + 1 + 1)

variable {i : Fin q}
local notation "R₀" => regular C W τ l ρ φ i
local notation "L₀" => retained C W b τ l ρ φ i
local notation "F₀" => (fun z : (Point C.m × ℝ) × ℝ ↦ row C φ i
  (Prod.fst (Prod.fst z)) (Prod.snd (Prod.fst z)) (Prod.snd z))

/-- Lemma 6.6 (nri:height, eq:height-projection). Take the difference of
the two definable subsets of the full cylinder and project onto ξ. -/
theorem projected_def (hL : C.S.DefSet ((X₀).symm '' L₀))
    (hR : C.S.DefSet ((X₀).symm '' R₀)) :
    C.S.DefSet ((X₀).symm '' (L₀ \ R₀)) ∧ C.S.DefSet (failures C W b τ l ρ φ i) := by
  have hx : C.S.DefSet ((X₀).symm '' (L₀ \ R₀)) := by
    apply iff_test (Q := fun x ↦ x ∈ (X₀).symm '' (L₀ \ R₀))
      ((show Test C.S (fun x ↦ x ∈ (X₀).symm '' L₀) from hL).conj
        (show Test C.S (fun x ↦ x ∈ (X₀).symm '' R₀) from hR).neg)
    intro x
    simp only [encoded_iff,Set.mem_sdiff]
  refine ⟨hx,?_⟩
  have h : Test C.S (fun ξ ↦ ∃ v s : ℝ, ((ξ,v),s) ∈ L₀ \ R₀) := by
    apply exists_real C.positiveDim
    apply exists_real (Nat.succ_pos _)
    exact triple_test hx (Nat.succ_pos _) ((first C.m 1).lift 1)
      ((second C.m 1 0).lift 1) (second _ 1 0)
  apply iff_test (Q := fun ξ ↦ ξ ∈ failures C W b τ l ρ φ i) h
  intro ξ
  exact ⟨fun ⟨v,s,ht⟩ ↦ ⟨ht.1.1,v,ht.1.2.1,s,ht.1.2.2.1,ht⟩,
    fun ⟨_,v,_,s,_,ht⟩ ↦ ⟨v,s,ht⟩⟩

/-- Lemma 6.6 (nri:height, eq:height-regular through eq:height-projection).
Use the graphs of the derivatives for the two comparisons and the
open range condition on the absolute height. -/
theorem height_graphs (hq : 0 < q) (hw : W ∈ C.family)
    (ho : IsOpen O) (hy : MapsTo (physical C) (W ×ˢ radialRange) O)
    (hc : ContDiffOn ℝ 1 φ (O ×ˢ T₀)) (hd : DefHeight C.S (O ×ˢ T₀) φ) :
    DefHeight C.S A₀ (singletonCoord ∘ F₀) ∧
    C.S.DefSet ((X₀).symm '' L₀) ∧ C.S.DefSet ((X₀).symm '' R₀) ∧
    C.S.DefSet ((X₀).symm '' (L₀ \ R₀)) ∧ C.S.DefSet (failures C W b τ l ρ φ i) := by
  obtain ⟨hF,hs,hv,hm⟩ := row_graphs C hq hw ho hy hc hd i
  have hf : C.S.DefScalar Q₀ (F₀ ∘ X₀) := height_iff.mp hF
  have hn := Nat.succ_pos (C.m+1)
  have hL : C.S.DefSet ((X₀).symm '' L₀) := by
    have hf' := comparison_test hn (abs_def hf) hs
      (fun f s ↦ f ∈ Ioo b (2*b) ∧ l ≤ s)
      (fun f s ↦ (f.inSet C.S (convex_Ioo _ _)).conj ((Formula.const l).le s C.S))
    have hv' := comparison_test hn hv hs (fun v s ↦ 4 * v ≤ τ * s)
      (fun v s ↦ ((Formula.const 4).mul v).le ((Formula.const τ).mul s) C.S)
    apply iff_test (Q := fun x ↦ x ∈ (X₀).symm '' L₀) (hf'.conj hv')
    intro x
    simp only [encoded_iff]
    exact ⟨fun ⟨⟨hz,hf,hs⟩,_,hv⟩ ↦ ⟨hz.1.1,hz.1.2,hz.2,hf,hs,hv⟩,
      fun ⟨hw,hv,ht,hf,hs,h⟩ ↦ ⟨⟨⟨⟨hw,hv⟩,ht⟩,hf,hs⟩,⟨⟨hw,hv⟩,ht⟩,h⟩⟩
  have hR : C.S.DefSet ((X₀).symm '' R₀) := by
    have hc' := comparison_test hn hs hm (fun s u ↦ l ≤ s ∧ u ≤ τ * s)
      (fun s u ↦ ((Formula.const l).le s C.S).conj (u.le ((Formula.const τ).mul s) C.S))
    apply iff_test (Q := fun x ↦ x ∈ (X₀).symm '' R₀) hc'
    intro x
    simp only [encoded_iff]
    exact ⟨fun ⟨hz,h⟩ ↦ ⟨hz.1.1,hz.1.2,hz.2,h⟩,
      fun ⟨hw,hv,ht,h⟩ ↦ ⟨⟨⟨hw,hv⟩,ht⟩,h⟩⟩
  exact ⟨hF,hL,hR,projected_def C hL hR⟩

#print axioms projected_def
#print axioms height_graphs

end DefinableGradient.Return.Height
