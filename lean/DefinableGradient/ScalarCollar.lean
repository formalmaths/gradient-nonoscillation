module
public import DefinableGradient.ScalarVelocity
public import DefinableGradient.GenericOpen
import Mathlib.Tactic.Linarith

/-! # Choosing a common interval on both sides of the scalar graphs -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula Minimum OMinimal Generic

attribute [local instance] finite_side finite_sign

variable {S : OMinimal} {m k : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {A : Set (Point (m + 1))} {Y : Point (m + 1) → Point (m + 1)}
  (G : SignGraphs S J 𝓓 A b) (hY : S.DefMap univ Y)

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. Candidate widths up to
one for which each graph and each side has constant velocity sign. -/
def widths (Y : Point (m + 1) → Point (m + 1)) (u : Point m) :=
  {a ∈ Ioc (0 : ℝ) 1 | ∀ (i : Fin G.p) (τ : Side), ∃ c : SignValue,
    ∀ r ∈ Ioo (0 : ℝ) a, u ∈ G.U ∧ sideSign Y (G.h i) u τ r = c}

include hY in
/-- Lemma 2.39 (lem:scalar-crossing). Take a common interval of constancy
for the finitely many one-sided signs. It suffices to use widths at most one. -/
theorem widths_nonempty {u : Point m} (hu : u ∈ G.U) : (widths G Y u).Nonempty := by
  choose c hc using fun i τ ↦ stable_velocity hY G.openU (G.smooth i) (G.defH i) hu τ
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (i : Fin G.p) (τ : Side),
      sideSign Y (G.h i) u τ r = c i τ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr (hc i)
  obtain ⟨a, ha, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨min a 1, ⟨lt_min ha zero_lt_one, min_le_right _ _⟩, ?_⟩
  exact fun i τ ↦ ⟨c i τ, fun _ hr ↦ ⟨hu, hs (Ioo_subset_Ioo le_rfl (min_le_left _ _) hr) i τ⟩⟩

include hY in
/-- Lemma 2.39 (lem:scalar-crossing). Width membership is definable under
every polynomial substitution. -/
theorem widths_test (hk : 0 < k) {u : Point k → Point m} {a : Point k → ℝ}
    (hu : Tuple u) (ha : Term a) :
    Test S (fun w ↦ a w ∈ widths G Y (u w)) := by
  apply (ha.inSet S (convex_Ioc 0 1)).conj
  apply Test.all
  intro i
  apply Test.all
  intro τ
  apply Test.ex
  intro c
  apply all_reals hk
  have hr := second k 1 0
  exact both (((Formula.const 0).lt hr S).conj (hr.lt (ha.lift 1) S))
    (velocity_test (Nat.succ_pos _) hY G.openU (G.smooth i) (G.defH i) (hu.lift 1) hr τ c)

include hY in
/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. Apply bounded
definable choice to the nonempty set of common widths at each base point. -/
theorem choose_width :
    ∃ α : Point m → ℝ, S.DefScalar G.U α ∧ ∀ u ∈ G.U, α u ∈ widths G Y u := by
  have ht (u : Point m) (hu : u ∈ G.U) :
      ∃ a ∈ widths G Y u, Chosen (widths G Y u) a := by
    have hdef := widths_test G hY one_pos
      (show Tuple (fun _ : Point 1 ↦ u) from fun _ ↦ Formula.const _) (coord 0)
    have hfin : FiniteConvexUnion (widths G Y u) := S.line ((S.defSet_pos one_pos _).mp hdef)
    have hb : Bornology.IsBounded (widths G Y u) :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset
        (fun _ ha ↦ ⟨ha.1.1.le, ha.1.2⟩)
    exact (choose_scalar (widths_nonempty G hY hu) hb hfin).1
  have hs (u : Point m) : ∃ a, u ∈ G.U → a ∈ widths G Y u ∧ Chosen (widths G Y u) a := by
    by_cases hu : u ∈ G.U
    · obtain ⟨a, ha, hc⟩ := ht u hu
      exact ⟨a, fun _ ↦ ⟨ha, hc⟩⟩
    exact ⟨0, fun h ↦ (hu h).elim⟩
  choose α hα using hs
  refine ⟨α, ?_, fun u hu ↦ (hα u hu).1⟩
  apply scalar_of_test
  have hd : Test S (fun w ↦ fstCoord m 1 w ∈ G.U) := by
    have h : Test S (fun w ↦ ∃ a : ℝ,
        fstCoord m 1 w ∈ G.U ∧ a = G.h ⟨0,G.p.pos⟩ (fstCoord m 1 w)) :=
      exists_real (Nat.succ_pos _)
        (value_test (Nat.succ_pos _) (G.defH _) ((first m 1).lift 1) (second (m+1) 1 0))
    exact iff_test h (by simp)
  have htest := chosen_test (S := S) (Nat.succ_pos m) (B := fun w ↦ widths G Y (fstCoord m 1 w))
    (second m 1 0) (fun {_} hk {_ _} hf ha ↦
      widths_test G hY hk (fun i ↦ hf (i.castAdd 1)) ha)
  apply iff_test (hd.conj htest)
  intro w
  exact and_congr_right fun hu ↦
    ⟨fun h ↦ chosen_unique h (hα _ hu).2, fun h ↦ h.symm ▸ (hα _ hu).2⟩

#print axioms widths
#print axioms widths_nonempty
#print axioms widths_test
#print axioms choose_width

variable {α : Point m → ℝ} {D V : Set (Point m)}

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. Read off the
velocity signs at half the selected width. -/
def pattern (Y : Point (m + 1) → Point (m + 1)) (α : Point m → ℝ) (u : Point m)
    (i : Fin G.p) (τ : Side) := sideSign Y (G.h i) u τ (α u / 2)

include hY in
/-- Lemma 2.39 (lem:scalar-crossing). Every fiber of the finite sign
pattern is definable. -/
theorem pattern_def (ha : S.DefScalar G.U α) (σ : Fin G.p → Side → SignValue) :
    S.DefSet {u ∈ G.U | pattern G Y α u = σ} := by
  by_cases hm : 0 < m
  · have ht : Test S (fun u ↦ ∃ a : ℝ, (u ∈ G.U ∧ a = α u) ∧
        ∀ i τ, u ∈ G.U ∧ sideSign Y (G.h i) u τ (a * (2:ℝ)⁻¹) = σ i τ) := by
      apply exists_real hm
      apply (value_test (Nat.succ_pos _) ha (first m 1) (second m 1 0)).conj
      apply Test.all
      intro i
      apply Test.all
      intro τ
      exact velocity_test (Nat.succ_pos _) hY G.openU (G.smooth i) (G.defH i)
        (first m 1) ((second m 1 0).mul (Formula.const _)) τ (σ i τ)
    apply iff_test (Q := fun u ↦ u ∈ G.U ∧ pattern G Y α u = σ) ht
    intro u
    constructor
    · rintro ⟨_, ⟨hu, rfl⟩, hs⟩
      exact ⟨hu, funext fun i ↦ funext fun τ ↦ by
        simpa only [pattern, div_eq_mul_inv] using (hs i τ).2⟩
    · rintro ⟨hu, rfl⟩
      exact ⟨_, ⟨hu, rfl⟩, fun i τ ↦ ⟨hu, by rw [pattern, div_eq_mul_inv]⟩⟩
  obtain rfl : m = 0 := by omega
  exact S.all_zero _

/-- Lemma 2.39 (lem:scalar-crossing). For any definable finite coloring
of a late base, completeness selects one color on a late set. -/
theorem fixed_color (ht : Time.IsTimeFilter J 𝓓) (hb : CompleteOpenType S J 𝓓 J b)
    {ι : Type} [Finite ι] {f : Point m → ι} (hd : J ∩ b ⁻¹' D ∈ 𝓓)
    (hf : ∀ i, S.DefSet {u ∈ D | f u = i}) :
    ∃ i, J ∩ b ⁻¹' {u ∈ D | f u = i} ∈ 𝓓 := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra! hn
  have he (i) := (hb _ (hf i)).1.resolve_left (hn i)
  obtain ⟨H, hH, hsub, havoid⟩ := ht.restrictFinite hd _ he Finset.univ
  obtain ⟨t, h⟩ := ne_empty_iff_nonempty.mp (show H ≠ ∅ from fun e ↦ ht.proper (e ▸ hH))
  exact (havoid (f (b t)) (Finset.mem_univ _) h).2 ⟨(hsub h).1, (hsub h).2, rfl⟩

/-- Lemma 2.39 (lem:scalar-crossing). Discard a definable set of empty
interior using the dimension clause of complete open type. -/
theorem late_remove (ht : Time.IsTimeFilter J 𝓓) (hb : CompleteOpenType S J 𝓓 J b)
    (hD : S.DefSet D) (hV : S.DefSet V) (hd : J ∩ b ⁻¹' D ∈ 𝓓)
    (he : interior (D \ V) = ∅) : J ∩ b ⁻¹' V ∈ 𝓓 := by
  have hdef : S.DefSet (D \ V) :=
    (show Test S (fun u ↦ u ∈ D) from hD).conj
      (show Test S (fun u ↦ u ∈ V) from hV).neg
  have h := (hb _ hdef).2 (Boundary.small_of_interior _ he)
  apply ht.upward (ht.inter hd h) _ inter_subset_left
  exact fun t h' ↦ ⟨h'.1.1, by
    by_contra hn
    exact h'.2.2 ⟨h'.1.1, h'.1.2, hn⟩⟩

/-- Lemma 2.39 (lem:scalar-crossing). A definable scalar function is
continuous on a late open definable restriction of the initial base. -/
theorem late_continuity (ht : Time.IsTimeFilter J 𝓓) (hb : CompleteOpenType S J 𝓓 J b)
    (ha : S.DefScalar G.U α) :
    ∃ V, Good S G.U V ∧ ContinuousOn α V ∧ J ∩ b ⁻¹' V ∈ 𝓓 := by
  by_cases hm : 0 < m
  · obtain ⟨V, hv, hc⟩ := generic_continuous hm G.openU ha
    refine ⟨V, hv, hc, late_remove ht hb G.defU hv.defSet G.late ?_⟩
    rw [sdiff_eq, interior_inter, interior_compl]
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (hv.dense (interior_subset h.1))
  obtain rfl : m = 0 := by omega
  refine ⟨G.U, ⟨Subset.rfl, G.openU, G.defU, subset_closure⟩, ?_, G.late⟩
  exact (continuousOn_const (c := α 0)).congr (fun x _ ↦ congrArg α (Subsingleton.elim x 0))

#print axioms pattern
#print axioms pattern_def
#print axioms fixed_color
#print axioms late_remove
#print axioms late_continuity

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. The sign at the
midpoint agrees with that at every normal displacement in the same side. -/
theorem match_pattern {u : Point m} (ha : α u ∈ widths G Y u)
    (i : Fin G.p) (τ : Side) (z : ℝ) (hz : 0 < τ.val * z) (hz' : τ.val * z < α u) :
    Real.sign (τ.val * velocity Y (G.h i) u z) = (pattern G Y α u i τ).val := by
  obtain ⟨c, hc⟩ := ha.2 i τ
  have hmid := (hc (α u / 2) ⟨half_pos ha.1.1, half_lt_self ha.1.1⟩).2
  have he := congrArg Subtype.val (((hc _ ⟨hz, hz'⟩).2).trans hmid.symm)
  have hτ : τ.val * (τ.val * z) = z := by
    rcases τ.property with h | h <;> simp [h]
  simpa only [pattern, sideSign, hτ] using he

/-- Lemma 2.39 (lem:scalar-crossing). Choose the common width, fix the
finite sign pattern, and intersect a late open continuity set with the
interior of the selected pattern fiber. -/
theorem sign_collar : SignCollarStatement := by
  intro S m J 𝓓 ht A _ Y hY b hb G
  obtain ⟨α, ha, hw⟩ := choose_width G hY
  obtain ⟨σ, hσ⟩ := fixed_color ht hb G.late (pattern_def G hY ha)
  let D := {u ∈ G.U | pattern G Y α u = σ}
  have hD : S.DefSet D := pattern_def G hY ha σ
  have hdi := S.interior_def hD
  have hlate : J ∩ b ⁻¹' interior D ∈ 𝓓 := by
    apply late_remove ht hb hD hdi hσ
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact (interior_subset hu).2 (interior_mono sdiff_subset hu)
  obtain ⟨V, hv, hc, hV⟩ := late_continuity G ht hb ha
  have hdef : S.DefSet (V ∩ interior D) :=
    (show Test S (fun u ↦ u ∈ V) from hv.defSet).conj hdi
  have hlu : J ∩ b ⁻¹' (V ∩ interior D) ∈ 𝓓 := by
    apply ht.upward (ht.inter hV hlate) _ inter_subset_left
    exact fun _ h ↦ ⟨h.1.1, h.1.2, h.2.2⟩
  refine ⟨⟨V ∩ interior D, inter_subset_left.trans hv.sub, hv.op.inter isOpen_interior,
    hdef, hlu, α, fun u hu ↦ (hw u hu).1.1, ha, hc.mono inter_subset_left, σ, ?_⟩⟩
  intro u hu i τ z hz hz'
  have hp : pattern G Y α u = σ := (interior_subset hu.2).2
  rw [← hp]
  exact match_pattern G (hw _ (hv.sub hu.1)) i τ z hz hz'

/-- Lemma 2.39 (lem:scalar-crossing). The only remaining hypothesis is
the finite sign description over a late open base in eq:scalar-signs. -/
theorem scalar_crossing_of_graphs (hg : SignGraphsStatement) : ScalarCrossingStatement :=
  scalar_crossing_of_signs hg sign_collar

#print axioms match_pattern
#print axioms sign_collar
#print axioms scalar_crossing_of_graphs

end DefinableGradient.ScalarCounts
