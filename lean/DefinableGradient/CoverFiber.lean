module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Data.Rat.Encodable

/-! # Variation of finite separated real fibers in Lemma 2.37 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover). Away from the frontier, a test of membership
has constant truth value in a neighborhood. -/
theorem fiber_test {A : Set ℝ} {x : ℝ} (hx : x ∉ frontier A) :
    ∀ᶠ t in 𝓝 x, t ∈ A ↔ x ∈ A := by
  by_cases ha : x ∈ A
  · have hn := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier ha).mpr hx)
    filter_upwards [hn] with t ht
    exact iff_of_true ht ha
  · have hc : x ∈ Aᶜ := ha
    have hn : Aᶜ ∈ 𝓝 x := by
      rw [← mem_interior_iff_mem_nhds, mem_interior_iff_notMem_frontier hc, frontier_compl]
      exact hx
    filter_upwards [hn] with t ht
    exact iff_of_false ht ha

#print axioms fiber_test

/-- Lemma 2.37 (pre:cover). A countable family of tests with finite
frontiers has a dense set where each test is locally constant. -/
theorem fiber_test_dense (A : ℚ → ℚ → Set ℝ) (ht : ∀ a b, (frontier (A a b)).Finite) :
    Dense {x | ∀ a b, ∀ᶠ t in 𝓝 x, t ∈ A a b ↔ x ∈ A a b} := by
  let D := ⋃ a, ⋃ b, frontier (A a b)
  have hd : D.Countable := countable_iUnion fun a ↦ countable_iUnion fun b ↦ (ht a b).countable
  let := hd.to_subtype
  have h : Dense (⋂ y : D, ({(y : ℝ)}ᶜ : Set ℝ)) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton) (fun _ ↦ dense_compl_singleton _)
  apply h.mono
  intro x hx a b
  apply fiber_test
  intro hfront
  have hmem : x ∈ D := mem_iUnion₂.mpr ⟨a,b,hfront⟩
  exact (mem_iInter.mp hx ⟨x,hmem⟩) rfl

#print axioms fiber_test_dense

/-- Lemma 2.37 (pre:cover). Detect proximity in a compact set with
finitely many rational open intervals of diameter smaller than ε. -/
theorem fiber_windows {D : Set ℝ} (hd : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set (ℚ × ℚ), W.Finite ∧
      (∀ u ∈ D, ∃ p ∈ W, u ∈ Ioo (p.1 : ℝ) (p.2 : ℝ)) ∧
      ∀ p ∈ W, ∀ u ∈ Ioo (p.1 : ℝ) (p.2 : ℝ), ∀ v ∈ Ioo (p.1 : ℝ) (p.2 : ℝ),
        |u - v| < ε := by
  let J (p : ℚ × ℚ) := Ioo (p.1 : ℝ) (p.2 : ℝ)
  let T := {p : ℚ × ℚ | (p.2 : ℝ) - p.1 < ε}
  have hc : D ⊆ ⋃ p ∈ T, J p := by
    intro u _
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show u - ε / 2 < u by linarith)
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show u < u + ε / 2 by linarith)
    refine mem_iUnion₂.mpr ⟨(a,b),?_,ha',hb⟩
    change (b : ℝ) - a < ε
    linarith
  obtain ⟨W,hw,hfin,hcover⟩ := hd.elim_finite_subcover_image (c := J) (fun _ _ ↦ isOpen_Ioo) hc
  refine ⟨W,hfin,fun u hu ↦ by
    obtain ⟨p,hp,hup⟩ := mem_iUnion₂.mp (hcover hu)
    exact ⟨p,hp,hup⟩,?_⟩
  rintro p hp u ⟨hu,hu'⟩ v ⟨hv,hv'⟩
  have hb : (p.2 : ℝ) - p.1 < ε := hw hp
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms fiber_windows

/-- Lemma 2.37 (pre:cover). A dense set where the finite fibers vary
continuously in both directions, including at empty fibers. -/
theorem good_fiber {V : Set ℝ} (hV : IsOpen V) {B : ℝ → Set ℝ}
    (hf : ∀ x ∈ V, (B x).Finite)
    (hr : ∀ x ∈ V, ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B t, |u| ≤ R) ∧ ∀ u ∈ B t, ∀ v ∈ B t, u ≠ v → 1 ≤ R * |u - v|)
    (ht : ∀ a b : ℚ, (frontier {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}).Finite) :
    V ⊆ closure {x | ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B x, ∃ v ∈ B t, |u - v| < ε) ∧ (∀ v ∈ B t, ∃ u ∈ B x, |u - v| < ε)} := by
  let A (a b : ℚ) := {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}
  have hd := fiber_test_dense A ht
  intro x hx
  refine closure_mono ?_ (hV.inter_closure ⟨hx,hd x⟩)
  rintro y ⟨hy,htest⟩ ε hε
  obtain ⟨R,_,hR⟩ := hr y hy
  obtain ⟨W,hfin,hw,hsmall⟩ :=
    fiber_windows ((hf y hy).isCompact.union (isCompact_Icc (a := -R) (b := R))) hε
  have hW : ∀ᶠ t in 𝓝 y, ∀ p ∈ W, t ∈ A p.1 p.2 ↔ y ∈ A p.1 p.2 :=
    (eventually_all_finite hfin).mpr fun p _ ↦ htest p.1 p.2
  filter_upwards [hR,hW] with t ht he
  constructor
  · intro u hu
    obtain ⟨p,hp,hup⟩ := hw u (Or.inl hu)
    obtain ⟨v,hv,hvp⟩ := (he p hp).mpr ⟨u,hu,hup⟩
    exact ⟨v,hv,hsmall p hp u hup v hvp⟩
  · intro v hv
    obtain ⟨p,hp,hvp⟩ := hw v (Or.inr (abs_le.mp (ht.1 v hv)))
    obtain ⟨u,hu,hup⟩ := (he p hp).mp ⟨v,hv,hvp⟩
    exact ⟨u,hu,hsmall p hp u hup v hvp⟩

#print axioms good_fiber

/-- Lemma 2.37 (pre:cover). Choosing a sufficiently close point in the
second fiber gives an injection when the first is separated. -/
theorem fiber_ncard_le {A B : Set ℝ} (hf : B.Finite) {R : ℝ} (hR : 0 < R)
    (hs : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 1 ≤ R * |u - v|)
    (hn : ∀ u ∈ A, ∃ v ∈ B, |u - v| < (1 / 2) / R) :
    A.ncard ≤ B.ncard := by
  choose! f hmem hclose using hn
  apply ncard_le_ncard_of_injOn f hmem _ hf
  intro u hu v hv he
  by_contra hne
  have h₁ := hclose u hu
  have h₂ := hclose v hv
  rw [he] at h₁
  rw [abs_sub_comm] at h₂
  have hlt := (abs_sub_le u (f v) v).trans_lt (add_lt_add h₁ h₂)
  have hl := mul_lt_mul_of_pos_left hlt hR
  rw [mul_add,mul_div_cancel₀ _ hR.ne'] at hl
  linarith [hs u hu v hv hne]

#print axioms fiber_ncard_le

/-- Lemma 2.37 (pre:cover). At each point of two-sided continuity,
uniform local separation implies local constancy of the cardinality. -/
theorem fiber_card {V : Set ℝ} (hV : IsOpen V) {B : ℝ → Set ℝ}
    (hf : ∀ x ∈ V, (B x).Finite)
    (hr : ∀ x ∈ V, ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B t, |u| ≤ R) ∧ ∀ u ∈ B t, ∀ v ∈ B t, u ≠ v → 1 ≤ R * |u - v|)
    {x : ℝ} (hx : x ∈ V)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B x, ∃ v ∈ B t, |u - v| < ε) ∧ (∀ v ∈ B t, ∃ u ∈ B x, |u - v| < ε)) :
    ∀ᶠ t in 𝓝 x, (B t).ncard = (B x).ncard := by
  obtain ⟨R,hR,hs⟩ := hr x hx
  have hsx := hs.self_of_nhds.2
  filter_upwards [hV.mem_nhds hx,hs,hg ((1 / 2) / R) (by positivity)] with t ht ht' he
  apply le_antisymm
  · apply fiber_ncard_le (hf x hx) hR ht'.2
    intro v hv
    obtain ⟨u,hu,h⟩ := he.2 v hv
    exact ⟨u,hu,(abs_sub_comm _ _).trans_lt h⟩
  · exact fiber_ncard_le (hf t ht) hR hsx he.1

#print axioms fiber_card

end DefinableGradient.Cover
