module

public import DefinableGradient.Observations
import Mathlib.Tactic.Linarith

/-! # Sample indices inside a convex piece and the injection for exiting indices -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Pieces
open Blocks

variable {m q : ℕ} {t : ℕ → ℝ} {H L : Set ℝ} {P : Set (Set ℝ)} {g : ℝ → Point q} {B : ℝ}

open Classical in
/-- Lemma 8.4 (lem:obs-pieces, before eq:obs-inside).
M_L indexed from zero, so j represents the step from t j to t (j + 1). -/
def inside (m : ℕ) (t : ℕ → ℝ) (L : Set ℝ) : Finset ℕ :=
  (Finset.range m).filter fun j ↦ t j ∈ L ∧ t (j + 1) ∈ L

open Classical in
/-- Lemma 8.4 (lem:obs-pieces, before eq:obs-inside).
Q is the complement in N of the union of the interior step sets. -/
def exits (m : ℕ) (t : ℕ → ℝ) (P : Set (Set ℝ)) : Finset ℕ :=
  (Finset.range m).filter fun j ↦ ¬∃ L ∈ P, j ∈ inside m t L

/-- Lemma 8.4 (lem:obs-pieces, before eq:obs-inside).
The adjacent sample inequalities give the weak order on indices 0 through m. -/
theorem sample_ordered (hle : ∀ i < m, t i ≤ t (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hle j hj)

/-- Lemma 8.4 (lem:obs-pieces, before eq:obs-inside).
Associate each exit with the piece containing the left endpoint. Convexity
prevents a later exit from the same piece, so the assignment is injective. -/
theorem exit_card (hp : P ∈ Blocks.Part H) (hf : P.Finite)
    (hc : ∀ L ∈ P, Convex ℝ L) (ht : ∀ i ≤ m, t i ∈ H)
    (hle : ∀ i < m, t i ≤ t (i + 1)) : (exits m t P).card ≤ P.ncard := by
  classical
  have hlt (j : ↥(exits m t P)) : j.val < m :=
    Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
  have hex (j : ↥(exits m t P)) : ∃ L : P, t j ∈ L.val ∧ t (j.val + 1) ∉ L.val := by
    obtain ⟨L, hL, hj⟩ := (hp.2 _ (ht _ (hlt j).le)).exists
    refine ⟨⟨L, hL⟩, hj, ?_⟩
    intro h
    exact (Finset.mem_filter.mp j.property).2 ⟨L, hL, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hlt j), hj, h⟩⟩
  choose ρ hρ hρ' using hex
  have hne (i j : ↥(exits m t P)) (hij : i < j) : ρ i ≠ ρ j := by
    intro he
    have hr := hρ j
    rw [← he] at hr
    exact hρ' i ((convex_iff_ordConnected.mp (hc _ (ρ i).property)).out (hρ i) hr
      ⟨hle _ (hlt i), sample_ordered hle hij (hlt j).le⟩)
  have hi : Function.Injective ρ := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hne _ _ h he).elim
    · exact h
    · exact (hne _ _ h he.symm).elim
  have : Finite P := hf.to_subtype
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective ρ hi

/-- Lemma 8.4 (lem:obs-pieces, before eq:obs-inside).
The first left endpoint and the final right endpoint enclose both
endpoints of every intervening step, including any repeated times. -/
theorem inside_interval (hc : Convex ℝ L) (hle : ∀ i < m, t i ≤ t (i + 1))
    (hne : (inside m t L).Nonempty) :
    inside m t L = Finset.Icc ((inside m t L).min' hne) ((inside m t L).max' hne) := by
  classical
  let M := inside m t L
  have hmin := Finset.mem_filter.mp (M.min'_mem hne)
  have hmax := Finset.mem_filter.mp (M.max'_mem hne)
  have hj := Finset.mem_range.mp hmax.1
  have hs := (convex_iff_ordConnected.mp hc).out hmin.2.1 hmax.2.2
  ext i
  rw [Finset.mem_Icc]
  constructor
  · exact fun hi ↦ ⟨M.min'_le i hi, M.le_max' i hi⟩
  rintro ⟨h₁, h₂⟩
  have hi := lt_of_le_of_lt h₂ hj
  have hl := sample_ordered hle h₁ hi.le
  have hr := sample_ordered hle (Nat.succ_le_succ h₂) hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
    hs ⟨hl, (hle i hi).trans hr⟩, hs ⟨hl.trans (hle i hi), hr⟩⟩

#print axioms inside
#print axioms exits
#print axioms sample_ordered
#print axioms exit_card
#print axioms inside_interval

end DefinableGradient.Observations.Pieces
