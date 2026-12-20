module

public import DefinableGradient.Quantifiers
public import DefinableGradient.ArcDense
import Mathlib.Tactic.Linarith

/-!
# Definable choice in a bounded scalar fiber

For the selection in Lemma 7.2 (lem:open-cluster), the bounded one-dimensional
case needs only the defining properties of the structure. Select the minimum
when present. Otherwise take the midpoint of the first interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient
namespace Formula
open Minimum OMinimal

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-selection. Endpoints up to which
the open interval starting at a is contained in the fiber. -/
def initial (B : Set ℝ) (a : ℝ) : Set ℝ := {t | a < t ∧ ∀ s ∈ Ioo a t, s ∈ B}

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-selection. The minimum or the
midpoint of the first interval, expressed by quantifiable bounds. -/
def Chosen (B : Set ℝ) (y : ℝ) : Prop :=
  ∃ a, IsGLB B a ∧ ((a ∈ B ∧ y = a) ∨
    (a ∉ B ∧ ∃ b, IsLUB (initial B a) b ∧ 2 * y = a + b))

/-- Lemma 7.2 (lem:open-cluster). An unattained infimum of a nonempty finite
union of convex sets has an entire right interval in the set. -/
theorem initial_nonempty {B : Set ℝ} {a : ℝ} (ha : IsGLB B a)
    (hna : a ∉ B) (hf : FiniteConvexUnion B) : (initial B a).Nonempty := by
  have hfreq : ∃ᶠ t in 𝓝[>] a, t ∈ B := by
    apply frequently_iff.mpr
    intro U hu
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
    obtain ⟨t, ht, hat, htb⟩ := ha.exists_between' hna hb
    exact ⟨t, hsub ⟨hat, htb⟩, ht⟩
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Arc.right_interval hf hfreq)
  exact ⟨b, hb, fun _ ht ↦ hsub ht⟩

/-- Lemma 7.2 (lem:open-cluster). The upper endpoints of such intervals
remain bounded whenever the fiber is bounded above. -/
theorem initial_bounded {B : Set ℝ} (a : ℝ) (hc : BddAbove B) :
    BddAbove (initial B a) := by
  obtain ⟨M, hM⟩ := hc
  refine ⟨max a M, ?_⟩
  intro t ht
  by_contra! h
  obtain ⟨s, hs, hst⟩ := exists_between h
  obtain ⟨has, hMs⟩ := max_lt_iff.mp hs
  exact hMs.not_ge (hM (ht.2 s ⟨has, hst⟩))

/-- Lemma 7.2 (lem:open-cluster). The defining relation is single-valued
by uniqueness of the greatest lower and least upper bounds. -/
theorem chosen_unique {B : Set ℝ} {y z : ℝ} (hy : Chosen B y) (hz : Chosen B z) : y = z := by
  obtain ⟨a, ha, hy⟩ := hy
  obtain ⟨c, hc, hz⟩ := hz
  obtain rfl := ha.unique hc
  rcases hy with ⟨h, rfl⟩ | ⟨h, b, hb, he⟩
  · rcases hz with ⟨_, rfl⟩ | ⟨h', _⟩
    · rfl
    · exact (h' h).elim
  · rcases hz with ⟨h', _⟩ | ⟨_, d, hd, he'⟩
    · exact (h h').elim
    · obtain rfl := hb.unique hd
      linarith

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-selection. Bounded scalar choice
from the finite union of convex sets supplied by Definition 1.4(v). -/
theorem choose_scalar {B : Set ℝ} (hb : B.Nonempty) (hc : Bornology.IsBounded B)
    (hf : FiniteConvexUnion B) :
    (∃ y ∈ B, Chosen B y) ∧ ∀ y z, Chosen B y → Chosen B z → y = z := by
  refine ⟨?_, fun _ _ ↦ chosen_unique⟩
  let a := sInf B
  have ha : IsGLB B a := isGLB_csInf hb hc.bddBelow
  by_cases h : a ∈ B
  · exact ⟨a, h, a, ha, Or.inl ⟨h, rfl⟩⟩
  let b := sSup (initial B a)
  have hne := initial_nonempty ha h hf
  have hub : IsLUB (initial B a) b := isLUB_csSup hne (initial_bounded a hc.bddAbove)
  obtain ⟨u, hu⟩ := hne
  have hab : a < b := hu.1.trans_le (hub.1 hu)
  obtain ⟨v, hv, hv', _⟩ := hub.exists_between (show (a + b) / 2 < b by linarith)
  exact ⟨(a + b) / 2, hv.2 _ ⟨by linarith, hv'⟩, a, ha, Or.inr ⟨h, b, hub, by linarith⟩⟩

#print axioms initial
#print axioms Chosen
#print axioms initial_nonempty
#print axioms initial_bounded
#print axioms chosen_unique
#print axioms choose_scalar


section Tests

variable {S : OMinimal} {k n : ℕ} {B : Point k → Set ℝ}
    (h : ∀ {m : ℕ} (_hm : 0 < m) {f : Point m → Point k} {t : Point m → ℝ},
      Tuple f → Term t → Minimum.Test S (fun w ↦ t w ∈ B (f w)))
    {f : Point n → Point k} {a b t : Point n → ℝ}
include h

/-- Lemma 7.2 (lem:open-cluster). The predicate for a lower bound of the fiber. -/
theorem lower_test (hn : 0 < n) (hf : Tuple f) (ha : Term a) :
    Test S (fun w ↦ a w ∈ lowerBounds (B (f w))) := by
  change Test S (fun w ↦ ∀ u : ℝ, u ∈ B (f w) → a w ≤ u)
  apply all_reals hn
  exact both (h (Nat.succ_pos n) (hf.lift 1) (second n 1 0))
    ((ha.lift 1).le (second n 1 0) S)

/-- Lemma 7.2 (lem:open-cluster). Test the greatest lower bound by quantifying
over all real lower bounds, including when no least element exists. -/
theorem glb_test (hn : 0 < n) (hf : Tuple f) (ha : Term a) :
    Test S (fun w ↦ IsGLB (B (f w)) (a w)) := by
  change Test S (fun w ↦ a w ∈ lowerBounds (B (f w)) ∧
    ∀ u : ℝ, u ∈ lowerBounds (B (f w)) → u ≤ a w)
  apply (lower_test h hn hf ha).conj
  apply all_reals hn
  exact both (lower_test h (Nat.succ_pos n) (hf.lift 1) (second n 1 0))
    ((second n 1 0).le (ha.lift 1) S)

/-- Lemma 7.2 (lem:open-cluster). The predicate that an open interval is
contained in a scalar fiber is a universal real quantifier. -/
theorem initial_test (hn : 0 < n) (hf : Tuple f) (ha : Term a) (ht : Term t) :
    Test S (fun w ↦ t w ∈ initial (B (f w)) (a w)) := by
  change Test S (fun w ↦ a w < t w ∧ ∀ s : ℝ, s ∈ Ioo (a w) (t w) → s ∈ B (f w))
  apply (ha.lt ht S).conj
  apply all_reals hn
  exact both (((ha.lift 1).lt (second n 1 0) S).conj ((second n 1 0).lt (ht.lift 1) S))
    (h (Nat.succ_pos n) (hf.lift 1) (second n 1 0))

/-- Lemma 7.2 (lem:open-cluster). Upper bounds on the endpoints of the
initial intervals in the fiber. -/
theorem initial_upper_test (hn : 0 < n) (hf : Tuple f) (ha : Term a) (hb : Term b) :
    Test S (fun w ↦ b w ∈ upperBounds (initial (B (f w)) (a w))) := by
  change Test S (fun w ↦ ∀ u : ℝ, u ∈ initial (B (f w)) (a w) → u ≤ b w)
  apply all_reals hn
  exact both (initial_test h (Nat.succ_pos n) (hf.lift 1) (ha.lift 1) (second n 1 0))
    ((second n 1 0).le (hb.lift 1) S)

/-- Lemma 7.2 (lem:open-cluster). The least upper bound of the endpoints. -/
theorem initial_lub_test (hn : 0 < n) (hf : Tuple f) (ha : Term a) (hb : Term b) :
    Test S (fun w ↦ IsLUB (initial (B (f w)) (a w)) (b w)) := by
  change Test S (fun w ↦ b w ∈ upperBounds (initial (B (f w)) (a w)) ∧
    ∀ u : ℝ, u ∈ upperBounds (initial (B (f w)) (a w)) → b w ≤ u)
  apply (initial_upper_test h hn hf ha hb).conj
  apply all_reals hn
  exact both (initial_upper_test h (Nat.succ_pos n) (hf.lift 1) (ha.lift 1) (second n 1 0))
    ((hb.lift 1).le (second n 1 0) S)

end Tests

#print axioms lower_test
#print axioms glb_test
#print axioms initial_test
#print axioms initial_upper_test
#print axioms initial_lub_test

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-selection. The scalar choice
relation is definable under any polynomial substitution for the fiber variables. -/
theorem chosen_test {S : OMinimal} {k : ℕ} (hk : 0 < k) {B : Point k → Set ℝ}
    {x : Point k → ℝ} (hx : Term x)
    (h : ∀ {m : ℕ} (_hm : 0 < m) {f : Point m → Point k} {t : Point m → ℝ},
      Tuple f → Term t → Minimum.Test S (fun w ↦ t w ∈ B (f w))) :
    Minimum.Test S (fun w ↦ Chosen (B w) (x w)) := by
  unfold Chosen
  apply exists_real hk
  have ha := second k 1 0
  have hf := first k 1
  have hm := h (Nat.succ_pos k) hf ha
  apply (glb_test h (Nat.succ_pos k) hf ha).conj
  apply (hm.conj ((hx.lift 1).eq ha S)).disj
  apply hm.neg.conj
  apply exists_real (Nat.succ_pos k)
  have hb := second (k + 1) 1 0
  apply (initial_lub_test h (Nat.succ_pos _) (hf.lift 1) (ha.lift 1) hb).conj
  exact ((const 2).mul ((hx.lift 1).lift 1)).eq ((ha.lift 1).add hb) S

#print axioms chosen_test

end Formula
end DefinableGradient
