module

public import DefinableGradient.CoverFiberUniform
public import DefinableGradient.CoverFamily
public import DefinableGradient.GenericOpen
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Rat.Encodable

/-! # Generic local constancy of the cardinality of real fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula OMinimal Minimum
variable {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover). The rational hit tests can be stabilized
one by one on the same dense set of base points. -/
theorem family_test_dense (A : ℚ → ℚ → Set (Point m))
    (ht : ∀ a b, interior (frontier (A a b)) = ∅) :
    Dense {x | ∀ a b, ∀ᶠ t in 𝓝 x, t ∈ A a b ↔ x ∈ A a b} := by
  have hd : Dense (⋂ p : ℚ × ℚ, (frontier (A p.1 p.2))ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl)
      (fun p ↦ interior_eq_empty_iff_dense_compl.mp (ht p.1 p.2))
  apply hd.mono
  intro x hx a b
  have hh : x ∉ frontier (A a b) := mem_iInter.mp hx (a,b)
  by_cases ha : x ∈ A a b
  · have hn := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier ha).mpr hh)
    filter_upwards [hn] with t ht
    exact iff_of_true ht ha
  · have hc : x ∈ (A a b)ᶜ := ha
    have hn : (A a b)ᶜ ∈ 𝓝 x := by
      rw [← mem_interior_iff_mem_nhds, mem_interior_iff_notMem_frontier hc, frontier_compl]
      exact hh
    filter_upwards [hn] with t ht
    exact iff_of_false ht ha

#print axioms family_test_dense

/-- Lemma 2.37 (pre:cover). Two-sided approximation in an arbitrary
base dimension follows from finite interval windows in the real fiber. -/
theorem family_good_dense {V : Set (Point m)} (hV : IsOpen V)
    (hf : ∀ x, (B x).Finite)
    (hr : ∀ x ∈ V, ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B t, |u| ≤ R) ∧ ∀ u ∈ B t, ∀ v ∈ B t, u ≠ v → 1 ≤ R * |u - v|)
    (ht : ∀ a b : ℚ, interior (frontier {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}) = ∅) :
    V ⊆ closure {x ∈ V | ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B x, ∃ v ∈ B t, |u - v| < ε) ∧ (∀ v ∈ B t, ∃ u ∈ B x, |u - v| < ε)} := by
  let A (a b : ℚ) := {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}
  have hd := family_test_dense A ht
  intro x hx
  refine closure_mono ?_ (hV.inter_closure ⟨hx,hd x⟩)
  rintro y ⟨hy,htest⟩
  refine ⟨hy,?_⟩
  intro ε hε
  obtain ⟨R,_,hR⟩ := hr y hy
  obtain ⟨W,hfin,hw,hsmall⟩ :=
    fiber_windows ((hf y).isCompact.union (isCompact_Icc (a := -R) (b := R))) hε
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

#print axioms family_good_dense

/-- Lemma 2.37 (pre:cover). Test one directed estimate between two fibers. -/
theorem family_test_close (hd : ScalarFamily S B)
    {k : ℕ} (hk : 0 < k) {x t : Point k → Point m} {ε : Point k → ℝ}
    (hx : Tuple x) (ht : Tuple t) (hε : Term ε) :
    Test S (fun z ↦ ∀ u ∈ B (x z), ∃ v ∈ B (t z), |u - v| < ε z) := by
  apply all_reals hk
  apply both (hd.test (Nat.succ_pos k) (hx.lift 1) (second k 1 0))
  apply exists_real (Nat.succ_pos k)
  have hv := second (k + 1) 1 0
  exact (hd.test (Nat.succ_pos _) ((ht.lift 1).lift 1) hv).conj
    (fiber_test_dist S ((second k 1 0).lift 1) hv ((hε.lift 1).lift 1))

/-- Lemma 2.37 (pre:cover). Definability of two-sided approximation
uses squared distances only in the parameter space. -/
theorem family_good_def (hm : 0 < m) (hd : ScalarFamily S B) :
    Test S (fun x ↦ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B x, ∃ v ∈ B t, |u - v| < ε) ∧ (∀ v ∈ B t, ∃ u ∈ B x, |u - v| < ε)) := by
  have h : Test S (fun x ↦ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : Point m, ‖t - x‖ ^ 2 < δ ^ 2 →
        (∀ u ∈ B x, ∃ v ∈ B t, |u - v| < ε) ∧
        (∀ v ∈ B t, ∃ u ∈ B x, |u - v| < ε)) := by
    apply all_reals hm
    apply both ((Formula.const 0).lt (second m 1 0) S)
    apply exists_real (Nat.succ_pos _)
    apply Test.conj ((Formula.const 0).lt (second (m + 1) 1 0) S)
    apply all_points (Nat.succ_pos _) hm
    have hx := ((first m 1).lift 1).lift m
    have hε := ((second m 1 0).lift 1).lift m
    have hδ := (second (m + 1) 1 0).lift m
    have ht := second (m + 1 + 1) m
    apply both ((ht.sub hx).sq.lt hδ.sq S)
    apply Test.conj (family_test_close hd (Nat.add_pos_right _ hm) hx ht hε)
    apply iff_test (family_test_close hd (Nat.add_pos_right _ hm) ht hx hε)
    intro z
    simp only [abs_sub_comm]
  apply iff_test h
  intro x
  simp only [Metric.eventually_nhds_iff_ball, Metric.mem_ball, dist_eq_norm]
  apply forall_congr'
  intro ε
  apply imp_congr_right
  intro _
  apply exists_congr
  intro δ
  apply and_congr_right
  intro hδ
  simp only [sq_lt_sq₀ (norm_nonneg _) hδ.le]

#print axioms family_test_close
#print axioms family_good_def

/-- Lemma 2.37 (pre:cover). On a dense open definable subset, local
separation turns two-sided approximation into equality of cardinalities. -/
theorem family_card (hm : 0 < m) (hd : ScalarFamily S B) (hf : ∀ x, (B x).Finite)
    (hr : ∃ V : Set (Point m), Generic.Good S univ V ∧ ∀ x ∈ V, ∃ R : ℝ, 0 < R ∧
      ∀ᶠ t in 𝓝 x, (∀ u ∈ B t, |u| ≤ R) ∧ ∀ u ∈ B t, ∀ v ∈ B t, u ≠ v → 1 ≤ R * |u - v|)
    (ht : ∀ a b : ℚ, interior (frontier {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}) = ∅) :
    ∃ V : Set (Point m), Generic.Good S univ V ∧
      ∀ x ∈ V, ∀ᶠ y in 𝓝 x, (B y).ncard = (B x).ncard := by
  obtain ⟨V,hV,hR⟩ := hr
  let W := {x ∈ V | ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B x, ∃ v ∈ B t, |u - v| < ε) ∧ (∀ v ∈ B t, ∃ u ∈ B x, |u - v| < ε)}
  have hdef : S.DefSet W :=
    (show Test S (fun x ↦ x ∈ V) from hV.defSet).conj (family_good_def hm hd)
  have hs : V ⊆ closure W := family_good_dense hV.op hf hR ht
  have hW : Dense W := fun _ ↦ closure_minimal hs isClosed_closure (hV.dense (mem_univ _))
  refine ⟨interior W,Generic.good_interior isOpen_univ (subset_univ W) hdef
    (fun U _ hu hn ↦ hW.inter_open_nonempty U hu hn),?_⟩
  intro x hx
  obtain ⟨hxV,hxW⟩ := (show x ∈ W from interior_subset hx)
  obtain ⟨R,hp,hsep⟩ := hR x hxV
  have hsx := hsep.self_of_nhds.2
  filter_upwards [hsep,hxW ((1 / 2) / R) (by positivity)] with y hy he
  apply le_antisymm
  · apply fiber_ncard_le (hf x) hp hy.2
    intro v hv
    obtain ⟨u,hu,h⟩ := he.2 v hv
    exact ⟨u,hu,(abs_sub_comm _ _).trans_lt h⟩
  · exact fiber_ncard_le (hf y) hp hsx he.1

#print axioms family_card

end DefinableGradient.Cover
