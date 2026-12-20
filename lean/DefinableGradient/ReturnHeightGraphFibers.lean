module

public import DefinableGradient.ReturnHeightGraphProjected

/-! # Formula tests on a fixed base -/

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

variable {ξ : Point C.m} {d : ℕ} {v s a : Point d → ℝ}

/-- Lemma 6.6 (nri:height, eq:height-image). Test the absolute height
on its exact graph above ξ, with the two scalar inputs left free. -/
theorem row_test (hF : DefHeight C.S A₀ (singletonCoord ∘ F₀)) (hξ : ξ ∈ W)
    (hn : 0 < d) (hv : Term v) (hs : Term s) (ha : Term a) :
    Test C.S (fun x ↦ v x ∈ radialRange ∧ s x ∈ T₀ ∧ |row C φ i ξ (v x) (s x)| = a x) := by
  have hf : C.S.DefScalar Q₀ (F₀ ∘ X₀) := height_iff.mp hF
  have hx : Tuple (fun _ : Point d ↦ ξ) := fun j ↦ Formula.const (ξ j)
  apply iff_test (scalar (abs_def hf) hn (Nat.succ_pos _) ((hx.cat hv.single).cat hs.single) ha)
  intro x
  let z := ((ξ,v x),s x)
  change ((X₀).symm z ∈ Q₀ ∧ a x = |F₀ (X₀ ((X₀).symm z))|) ↔ _
  rw [encoded_iff,ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨fun h ↦ ⟨h.1.1.2,h.1.2,h.2.symm⟩,
    fun ⟨hv,hs,he⟩ ↦ ⟨⟨⟨hξ,hv⟩,hs⟩,he.symm⟩⟩

/-- Lemma 6.6 (nri:height, eq:height-domain). The portion of the row
over ξ with height in (b,2b) outside the retained set is definable. -/
theorem discarded_test (hF : DefHeight C.S A₀ (singletonCoord ∘ F₀))
    (hL : C.S.DefSet ((X₀).symm '' L₀)) (hξ : ξ ∈ W)
    (hn : 0 < d) (hv : Term v) (hs : Term s) :
    Test C.S (fun x ↦ (v x,s x) ∈ discarded C W b τ l ρ φ i ξ) := by
  have hx : Tuple (fun _ : Point d ↦ ξ) := fun j ↦ Formula.const (ξ j)
  have h : Test C.S (fun x ↦ ∃ a : ℝ,
      (v x ∈ radialRange ∧ s x ∈ T₀ ∧ |row C φ i ξ (v x) (s x)| = a) ∧ a ∈ Ioo b (2*b)) := by
    apply exists_real hn
    exact (row_test C hF hξ (Nat.succ_pos _) (hv.lift 1) (hs.lift 1) (second d 1 0)).conj
      ((second d 1 0).inSet C.S (convex_Ioo _ _))
  apply iff_test (h.conj (triple_test hL hn hx hv hs).neg)
  intro x
  exact ⟨fun ⟨⟨_,⟨hv,hs,rfl⟩,ha⟩,h⟩ ↦ ⟨hv,hs,ha,h⟩,
    fun ⟨hv,hs,ha,h⟩ ↦ ⟨⟨_,⟨hv,hs,rfl⟩,ha⟩,h⟩⟩

/-- Lemma 6.6 (nri:height, eq:height-image). The output coordinate is
the value of the absolute row for an existentially quantified label. -/
theorem image_test (hF : DefHeight C.S A₀ (singletonCoord ∘ F₀))
    (hL : C.S.DefSet ((X₀).symm '' L₀)) (hξ : ξ ∈ W)
    (hn : 0 < d) (hv : Term v) (ha : Term a) :
    Test C.S (fun x ↦ (v x,a x) ∈ heightImage C W b τ l ρ φ i ξ) := by
  have h : Test C.S (fun x ↦ ∃ s : ℝ,
      (v x,s) ∈ discarded C W b τ l ρ φ i ξ ∧
      (v x ∈ radialRange ∧ s ∈ T₀ ∧ |row C φ i ξ (v x) s| = a x)) := by
    apply exists_real hn
    exact (discarded_test C hF hL hξ (Nat.succ_pos _) (hv.lift 1) (second d 1 0)).conj
      (row_test C hF hξ (Nat.succ_pos _) (hv.lift 1) (second d 1 0) (ha.lift 1))
  apply iff_test h
  intro x
  constructor
  · rintro ⟨t,ht,_,_,he⟩
    exact ⟨_,ht,Prod.ext rfl he⟩
  · rintro ⟨⟨u,t⟩,ht,he⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    exact ⟨t,ht,ht.1,ht.2.1,h⟩

#print axioms row_test
#print axioms discarded_test
#print axioms image_test

end DefinableGradient.Return.Height
