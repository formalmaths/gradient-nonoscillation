module

public import DefinableGradient.GraphStatements
public import DefinableGradient.ScalarContact
public import DefinableGradient.Quantifiers
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Alternation over a scalar fiber -/
@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.ScalarCounts
open Blocks Time OMinimal Formula

variable {s p n : ℕ} {t : Fin (s + 1) → ℝ} {I : Set ℝ} {z : ℝ → ℝ}

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-changes. Index adjacent
pairs by Fin s when the sampled chain has length s + 1. -/
def changes (t : Fin (s + 1) → ℝ) (z : ℝ → ℝ) : Finset (Fin s) :=
  Finset.univ.filter fun j ↦ Real.sign (z (t j.castSucc)) ≠ Real.sign (z (t j.succ))

/-- Lemma 2.39 (lem:scalar-crossing). A change of sign, including one to
or from zero, gives a contact on the closed interval between samples. -/
theorem contact_of_change (hI : Convex ℝ I) (ht : ∀ i, t i ∈ I) (hm : StrictMono t)
    (hz : ContinuousOn z I) {j : Fin s} (hj : j ∈ changes t z) :
    ∃ u ∈ Icc (t j.castSucc) (t j.succ), z u = 0 := by
  have hne := (Finset.mem_filter.mp hj).2
  have hle : t j.castSucc ≤ t j.succ := (hm Fin.castSucc_lt_succ).le
  have hs := hz.mono (hI.ordConnected.out (ht j.castSucc) (ht j.succ))
  have hleft := left_mem_Icc.mpr hle
  have hright := right_mem_Icc.mpr hle
  rcases le_or_gt (z (t j.castSucc)) 0 with h | h
  · rcases le_or_gt 0 (z (t j.succ)) with h' | h'
    · exact isPreconnected_Icc.intermediate_value hleft hright hs ⟨h, h'⟩
    · rcases h.eq_or_lt with he | hneg
      · exact ⟨_, hleft, he⟩
      exact (hne ((Real.sign_of_neg hneg).trans (Real.sign_of_neg h').symm)).elim
  · rcases le_or_gt (z (t j.succ)) 0 with h' | h'
    · exact isPreconnected_Icc.intermediate_value hright hleft hs ⟨h', h.le⟩
    exact (hne ((Real.sign_of_pos h).trans (Real.sign_of_pos h').symm)).elim

/-- Lemma 2.39 (lem:scalar-crossing). Both endpoints of every intermediate
pair lie between two contacts, so a third change there is impossible. -/
theorem no_middle_change (hI : Convex ℝ I) (ht : ∀ i, t i ∈ I) (hm : StrictMono t)
    (hz : ContinuousOn z I) (hc : Convex ℝ {u ∈ I | z u = 0})
    {j k l : Fin s} (hj : j ∈ changes t z) (hl : l ∈ changes t z)
    (hjk : j < k) (hkl : k < l) : k ∉ changes t z := by
  obtain ⟨a, ha, hza⟩ := contact_of_change hI ht hm hz hj
  obtain ⟨b, hb, hzb⟩ := contact_of_change hI ht hm hz hl
  have hsub := hc.ordConnected.out
    (show a ∈ {u ∈ I | z u = 0} from ⟨hI.ordConnected.out (ht _) (ht _) ha, hza⟩)
    (show b ∈ {u ∈ I | z u = 0} from ⟨hI.ordConnected.out (ht _) (ht _) hb, hzb⟩)
  have hleft := ha.2.trans (hm.monotone (show j.succ ≤ k.castSucc from hjk))
  have hright := (hm.monotone (show k.succ ≤ l.castSucc from hkl)).trans hb.1
  have hmid := (hm (show k.castSucc < k.succ from Fin.castSucc_lt_succ)).le
  have h₁ := (hsub ⟨hleft, hmid.trans hright⟩).2
  have h₂ := (hsub ⟨hleft.trans hmid, hright⟩).2
  intro h
  exact (Finset.mem_filter.mp h).2 (congrArg Real.sign (h₁.trans h₂.symm))

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-changes. Only the least
and greatest change indices can occur in each coordinate. -/
theorem changes_bound (hI : Convex ℝ I) (ht : ∀ i, t i ∈ I) (hm : StrictMono t)
    (hz : ContinuousOn z I) (hc : Convex ℝ {u ∈ I | z u = 0}) :
    (changes t z).card ≤ 2 := by
  let E := changes t z
  by_cases he : E.Nonempty
  · have hsub : E ⊆ {E.min' he, E.max' he} := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : k = E.min' he
      · exact Or.inl h
      right
      by_contra hn
      exact no_middle_change hI ht hm hz hc (E.min'_mem he) (E.max'_mem he)
        (lt_of_le_of_ne (E.min'_le _ hk) (Ne.symm h)) (lt_of_le_of_ne (E.le_max' _ hk) hn) hk
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · change E.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp he]

#print axioms changes
#print axioms contact_of_change
#print axioms no_middle_change
#print axioms changes_bound

/-- Lemma 2.39 (lem:scalar-crossing). The binary side and ternary sign sets. -/
abbrev Side := {τ : ℝ // τ = -1 ∨ τ = 1}
abbrev SignValue := {r : ℝ // r = -1 ∨ r = 0 ∨ r = 1}

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-signs. The sign vector of
an ordered list of scalar values. -/
def signs (v : Fin p → ℝ) : Fin p → SignValue :=
  fun i ↦ ⟨Real.sign (v i), Real.sign_apply_eq _⟩

variable {x : ℝ → Point n} {A : Set (Point n)}

/-- Lemma 2.39 (lem:scalar-crossing). Consecutive samples of any alternating
chain must differ in some coordinate sign. -/
theorem changes_cover {z : Fin p → ℝ → ℝ} {P : Set (Fin p → SignValue)}
    (hmem : ∀ u ∈ I, x u ∈ A ↔ signs (fun i ↦ z i u) ∈ P)
    (ht : t ∈ chains x A I (s + 1)) :
    Finset.univ.biUnion (fun i ↦ changes t (z i)) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j
  by_contra hn
  have he : signs (fun i ↦ z i (t j.castSucc)) = signs (fun i ↦ z i (t j.succ)) := by
    funext i
    apply Subtype.ext
    by_contra h
    exact hn (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  have hiff := (hmem _ (ht.1 j.castSucc)).trans
    ((iff_of_eq (congrArg (fun v ↦ v ∈ P) he)).trans (hmem _ (ht.1 j.succ)).symm)
  apply ht.2.2 j.castSucc j.succ rfl
  unfold hit
  by_cases h : x (t j.castSucc) ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]

/-- Lemma 2.39 (lem:scalar-crossing). Sum the bounds for the change sets
to obtain the paper's uniform chain-length estimate. -/
theorem chain_bound {z : Fin p → ℝ → ℝ} {P : Set (Fin p → SignValue)}
    (hI : Convex ℝ I) (hz : ∀ i, ContinuousOn (z i) I)
    (hc : ∀ i, Convex ℝ {u ∈ I | z i u = 0})
    (hmem : ∀ u ∈ I, x u ∈ A ↔ signs (fun i ↦ z i u) ∈ P)
    {r : ℕ} (h : (chains x A I r).Nonempty) : r ≤ 2 * p + 1 := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ s =>
    obtain ⟨t, ht⟩ := h
    apply Nat.succ_le_succ
    calc
      s = (Finset.univ.biUnion fun i ↦ changes t (z i)).card := by
        rw [changes_cover hmem ht, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ i, (changes t (z i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin p, 2 := Finset.sum_le_sum fun i _ ↦
        changes_bound hI ht.1 ht.2.1 (hz i) (hc i)
      _ = 2 * p := by simp [Nat.mul_comm]

#print axioms signs
#print axioms changes_cover
#print axioms chain_bound

variable {m : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {S : OMinimal}

/-- Lemma 2.39 (lem:scalar-crossing). Projection onto the base, including m = 0. -/
def base (m : ℕ) : Point (m + 1) →L[ℝ] Point m :=
  (show Point (m + 1) →ₗ[ℝ] Point m from
    { toFun := fstCoord m 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap

/-- Lemma 2.39 (lem:scalar-crossing). The final coordinate projection. -/
def height (m : ℕ) : Point (m + 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) ((0 : Fin 1).natAdd m)

/-- Lemma 2.39 (lem:scalar-crossing). Recovering the point from the projections. -/
theorem reconstruct (w : Point (m + 1)) :
    concatenate (base m w) (singletonCoord (height m w)) = w := by
  have he : singletonCoord (height m w) = last m 1 w := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [he]
  exact split_coords w

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-velocity. The normal component
of the vector field at height h(u) + z above the base point u. -/
def velocity (Y : Point (m + 1) → Point (m + 1)) (h : Point m → ℝ)
    (u : Point m) (z : ℝ) : ℝ :=
  let w := Y (concatenate u (singletonCoord (h u + z)))
  height m w - fderiv ℝ h u (base m w)

/-- Lemma 2.39 (lem:scalar-crossing). The signed height difference along x. -/
def gap (x : ℝ → Point (m + 1)) (h : Point m → ℝ) (t : ℝ) :=
  height m (x t) - h (base m (x t))

variable {x : ℝ → Point (m + 1)} {Y : Point (m + 1) → Point (m + 1)}
  {h : Point m → ℝ} {U : Set (Point m)}

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-velocity. The chain rule for
the difference between the last coordinate and the graph value. -/
theorem gap_derivative (ho : IsOpen U) (hh : ContDiffOn ℝ 1 h U)
    {t : ℝ} (hx : HasDerivAt x (Y (x t)) t) (hu : base m (x t) ∈ U) :
    deriv (gap x h) t = velocity Y h (base m (x t)) (gap x h t) := by
  have hd := (hh.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hu)
  have hb := (base m).hasFDerivAt.comp_hasDerivAt t hx
  have hv := (height m).hasFDerivAt.comp_hasDerivAt t hx
  have hc := hd.hasFDerivAt.comp_hasDerivAt t hb
  have he : h (base m (x t)) + gap x h t = height m (x t) := by
    rw [gap, add_sub_cancel]
  unfold velocity
  rw [he, reconstruct]
  exact (hv.sub hc).deriv

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. The two fixed
derivative signs in a positive continuous collar imply convexity of the
zero set of an individual gap by Lemma 2.38. -/
theorem gap_contacts (hI : IsCompact I) (hc : Convex ℝ I)
    (hx : ContDiffOn ℝ 1 x I) (hy : ∀ t ∈ I, HasDerivAt x (Y (x t)) t)
    (ho : IsOpen U) (hh : ContDiffOn ℝ 1 h U) (hu : MapsTo (base m ∘ x) I U)
    {α : Point m → ℝ} (ha : ContinuousOn (α ∘ (base m ∘ x)) I)
    (hp : ∀ t ∈ I, 0 < α (base m (x t))) (σ : Side → SignValue)
    (hs : ∀ t ∈ I, ∀ (τ : Side) (z : ℝ), 0 < τ.val * z → τ.val * z < α (base m (x t)) →
      Real.sign (τ.val * velocity Y h (base m (x t)) z) = (σ τ).val) :
    ContDiffOn ℝ 1 (gap x h) I ∧ Convex ℝ {t ∈ I | gap x h t = 0} := by
  have hz : ContDiffOn ℝ 1 (gap x h) I :=
    ((height m).contDiff.comp_contDiffOn hx).sub
      (hh.comp ((base m).contDiff.comp_contDiffOn hx) hu)
  refine ⟨hz, scalar_contact I hI hc _ _ hz ha hp σ ?_⟩
  intro t ht τ h₁ h₂
  have ht' := interior_subset ht
  rw [gap_derivative ho hh (hy _ ht') (hu ht')]
  exact hs _ ht' τ _ h₁ h₂

#print axioms base
#print axioms height
#print axioms reconstruct
#print axioms velocity
#print axioms gap
#print axioms gap_derivative
#print axioms gap_contacts

variable {A : Set (Point (m + 1))}

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-signs. Data of the finite
sign description supplied by cylindrical C¹ cell decomposition. -/
structure SignGraphs (S : OMinimal) (J : Set ℝ) (𝓓 : Set (Set ℝ))
    (A : Set (Point (m + 1))) (b : ℝ → Point m) where
  U : Set (Point m)
  openU : IsOpen U
  defU : S.DefSet U
  late : J ∩ b ⁻¹' U ∈ 𝓓
  p : ℕ+
  P : Set (Fin p → SignValue)
  h : Fin p → Point m → ℝ
  defH : ∀ i, S.DefScalar U (h i)
  smooth : ∀ i, ContDiffOn ℝ 1 (h i) U
  membership : ∀ u ∈ U, ∀ v : ℝ,
    concatenate u (singletonCoord v) ∈ A ↔ signs (fun i ↦ v - h i u) ∈ P

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. The common collar
and the constant side signs on the smaller base after the second restriction. -/
structure SignCollar {b : ℝ → Point m} (G : SignGraphs S J 𝓓 A b)
    (Y : Point (m + 1) → Point (m + 1)) where
  V : Set (Point m)
  sub : V ⊆ G.U
  openV : IsOpen V
  defV : S.DefSet V
  late : J ∩ b ⁻¹' V ∈ 𝓓
  α : Point m → ℝ
  pos : ∀ u ∈ G.U, 0 < α u
  defα : S.DefScalar G.U α
  cont : ContinuousOn α V
  σ : Fin G.p → Side → SignValue
  fixed : ∀ u ∈ V, ∀ (i : Fin G.p) (τ : Side) (z : ℝ), 0 < τ.val * z → τ.val * z < α u →
    Real.sign (τ.val * velocity Y (G.h i) u z) = (σ i τ).val

/-- Lemma 2.39 (lem:scalar-crossing). For every block in the chosen filter
member, the length of a chain is bounded by twice the same p plus one. -/
theorem bound_on_blocks (hx : ContDiffOn ℝ 1 x J)
    (hy : ∀ t ∈ J, HasDerivAt x (Y (x t)) t)
    (G : SignGraphs S J 𝓓 A (base m ∘ x)) (C : SignCollar G Y)
    (hi : IsBlock J I) (hs : I ⊆ J ∩ (base m ∘ x) ⁻¹' C.V)
    (r : ℕ) (h : (chains x A I r).Nonempty) : r ≤ 2 * G.p.val + 1 := by
  have hI : IsCompact I ∧ Convex ℝ I := by
    obtain ⟨a, _, b, _, _, rfl⟩ := hi
    exact ⟨isCompact_Icc, convex_Icc _ _⟩
  have hv : MapsTo (base m ∘ x) I C.V := fun _ ht ↦ (hs ht).2
  have hu := hv.mono_right C.sub
  have hxI := hx.mono (hs.trans inter_subset_left)
  have ha := C.cont.comp ((base m).continuous.comp_continuousOn hxI.continuousOn) hv
  have hcontacts (i : Fin G.p) := gap_contacts hI.1 hI.2 hxI
    (fun t ht ↦ hy t (hs ht).1) G.openU (G.smooth i) hu ha
    (fun _ ht ↦ C.pos _ (hu ht)) (C.σ i) (fun _ ht ↦ C.fixed _ (hv ht) i)
  refine chain_bound (z := fun i ↦ gap x (G.h i)) (P := G.P) hI.2
    (fun i ↦ (hcontacts i).1.continuousOn) (fun i ↦ (hcontacts i).2) ?_ h
  intro u ht
  have he := G.membership (base m (x u)) (hu ht) (height m (x u))
  rw [reconstruct] at he
  exact he

/-- Lemma 2.39 (lem:scalar-crossing), final choice D = b⁻¹(V) and M = 2p + 1.
All blocks use the same positive integer. -/
theorem no_long_chain (hx : ContDiffOn ℝ 1 x J)
    (hy : ∀ t ∈ J, HasDerivAt x (Y (x t)) t)
    (G : SignGraphs S J 𝓓 A (base m ∘ x)) (C : SignCollar G Y) :
    ∃ D ∈ 𝓓, ∃ M : ℕ+, ∀ I, IsBlock J I → I ⊆ D → chains x A I (M.val + 1) = ∅ := by
  refine ⟨_, C.late, ⟨2 * G.p.val + 1, Nat.succ_pos _⟩, fun I hi hs ↦ ?_⟩
  apply Set.not_nonempty_iff_eq_empty.mp
  intro h
  exact Nat.not_succ_le_self _ (bound_on_blocks hx hy G C hi hs _ h)

#print axioms SignGraphs
#print axioms SignCollar
#print axioms bound_on_blocks
#print axioms no_long_chain

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-signs. The required instance
of cylindrical C¹ cell decomposition at a base of complete open type. -/
def SignGraphsStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (J : Set ℝ) (𝓓 : Set (Set ℝ)), IsTimeFilter J 𝓓 →
  ∀ (A : Set (Point (m + 1))), S.DefSet A →
  ∀ b : ℝ → Point m, CompleteOpenType S J 𝓓 J b → Nonempty (SignGraphs S J 𝓓 A b)

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. The common
definable width with fixed velocity signs on an open late restriction. -/
def SignCollarStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (J : Set ℝ) (𝓓 : Set (Set ℝ)), IsTimeFilter J 𝓓 →
  ∀ (A : Set (Point (m + 1))), S.DefSet A →
  ∀ (Y : Point (m + 1) → Point (m + 1)), S.DefMap univ Y →
  ∀ b : ℝ → Point m, CompleteOpenType S J 𝓓 J b →
  ∀ G : SignGraphs S J 𝓓 A b, Nonempty (SignCollar G Y)

/-- Lemma 2.39 (lem:scalar-crossing), conditional on the two preparation
steps. The remaining argument uses Lemma 2.38 and finite counting. -/
theorem scalar_crossing_of_signs (hg : SignGraphsStatement) (hc : SignCollarStatement) :
    ScalarCrossingStatement := by
  intro S m J 𝓓 ht A hA Y hY x hx hy hb
  obtain ⟨G⟩ := hg S m J 𝓓 ht A hA (base m ∘ x) hb
  obtain ⟨C⟩ := hc S m J 𝓓 ht A hA Y hY (base m ∘ x) hb G
  exact no_long_chain hx hy G C

#print axioms SignGraphsStatement
#print axioms SignCollarStatement
#print axioms scalar_crossing_of_signs

end DefinableGradient.ScalarCounts
