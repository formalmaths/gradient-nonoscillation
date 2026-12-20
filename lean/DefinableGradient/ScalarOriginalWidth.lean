module

public import DefinableGradient.ScalarCollar
public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.RankJacobian

/-! # Cylindrical decomposition for scalar alternation -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula OMinimal Minimum

attribute [local instance] finite_side finite_sign

variable {S : OMinimal} {m : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b : ℝ → Point m} {A : Set (Point (m + 1))} {Y : Point (m + 1) → Point (m + 1)}
    (G : SignGraphs S J 𝓓 A b)

/-- Lemma 2.39 (lem:scalar-crossing). For each base point
intersect the finitely many one-sided intervals provided by monotonicity. -/
theorem common_width_at {u : Point m} (hu : u ∈ G.U)
    (hs : ∀ i τ, ∃ c : SignValue, ∀ᶠ r in 𝓝[>] (0 : ℝ), sideSign Y (G.h i) u τ r = c) :
    (widths G Y u).Nonempty := by
  choose c hc using hs
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin G.p, ∀ τ : Side,
      sideSign Y (G.h i) u τ r = c i τ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr (hc i)
  obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨min a 1,⟨lt_min ha zero_lt_one,min_le_right _ _⟩,?_⟩
  exact fun i τ ↦ ⟨c i τ,fun _ hr ↦
    ⟨hu,hs (Ioo_subset_Ioo le_rfl (min_le_left _ _) hr) i τ⟩⟩

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. Definable choice
applied to the nonempty family of admissible positive widths. -/
theorem choose_width_of_stable (hY : S.DefMap univ Y)
    (hs : ∀ u ∈ G.U, ∀ i τ, ∃ c : SignValue, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      sideSign Y (G.h i) u τ r = c) :
    ∃ α : Point m → ℝ, S.DefScalar G.U α ∧ ∀ u ∈ G.U, α u ∈ widths G Y u := by
  have hne (u) (hu : u ∈ G.U) := common_width_at G hu (hs u hu)
  by_cases hm : 0 < m
  · let B (u : Point m) : Set (Point 1) := {a | a 0 ∈ widths G Y u}
    have hd : Cover.Fibers S B :=
      widths_test G hY (Nat.succ_pos m) (first m 1) (second m 1 0)
    have hn (u) (hu : u ∈ G.U) : (B u).Nonempty := by
      obtain ⟨a,ha⟩ := hne u hu
      exact ⟨singletonCoord a, ha⟩
    have hb (u : Point m) : Bornology.IsBounded (B u) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨1,fun a ha ↦ ?_⟩
      have he : singletonCoord (a 0) = a := by
        ext i
        rw [Fin.fin_one_eq_zero i]
        rfl
      have hw : a 0 ∈ widths G Y u := ha
      rw [← he, show ‖singletonCoord (a 0)‖ = |a 0| by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs]
        exact Real.sqrt_sq (abs_nonneg _), abs_of_pos hw.1.1]
      exact hw.1.2
    obtain ⟨f,hf,hmem⟩ := hd.bounded_choice hm one_pos G.defU hn (fun u _ ↦ hb u)
    refine ⟨fun u ↦ f u 0,?_,fun u hu ↦ hmem u hu⟩
    have eq : (singletonCoord ∘ (fun u ↦ f u 0)) = f := by
      funext x
      ext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    change S.DefMap G.U (singletonCoord ∘ (fun u ↦ f u 0))
    rwa [eq]
  · obtain rfl : m = 0 := by omega
    have h (u : Point 0) : ∃ a, u ∈ G.U → a ∈ widths G Y u := by
      by_cases hu : u ∈ G.U
      · obtain ⟨a,ha⟩ := hne u hu
        exact ⟨a,fun _ ↦ ha⟩
      · exact ⟨1,fun h ↦ (hu h).elim⟩
    choose α hα using h
    exact ⟨α,NormalChart.RankAux.point_def S G.U _,hα⟩

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. The sign chosen on
each side is the sign at half the common width. The finite family is
definable by its pattern fibers on U. -/
theorem widths_and_signs (hY : S.DefMap univ Y)
    (hs : ∀ u ∈ G.U, ∀ i τ, ∃ c : SignValue, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      sideSign Y (G.h i) u τ r = c) :
    ∃ (α : Point m → ℝ) (colors : Point m → Fin G.p → Side → SignValue),
      S.DefScalar G.U α ∧ (∀ u ∈ G.U, 0 < α u) ∧
      (∀ c, S.DefSet {u ∈ G.U | colors u = c}) ∧
      ∀ u ∈ G.U, ∀ i τ z, 0 < τ.val * z → τ.val * z < α u →
        Real.sign (τ.val * velocity Y (G.h i) u z) = (colors u i τ).val := by
  obtain ⟨α,hα,hw⟩ := choose_width_of_stable G hY hs
  exact ⟨α,pattern G Y α,hα,fun u hu ↦ (hw u hu).1.1,pattern_def G hY hα,
    fun u hu i τ z hz hz' ↦ match_pattern G (hw u hu) i τ z hz hz'⟩

#print axioms common_width_at
#print axioms choose_width_of_stable
#print axioms widths_and_signs

end DefinableGradient.ScalarCounts
