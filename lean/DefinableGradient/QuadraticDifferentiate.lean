module

public import DefinableGradient.FiberDifferentiation
public import DefinableGradient.Barrier

/-! # Differentiating the two rescaled selections in the quadratic estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Minimum Formula
variable {S : OMinimal} {m : ℕ} {k : ℕ+} {W : Set (Point m)} {F : Set (Point (m + 1))}

/-- Lemma 2.55 (nri:s2:quadratic), the zero limit function over an
arbitrary definable base, including dimension zero. -/
theorem zero_def (hw : S.DefSet W) : S.DefMap W (fun _ ↦ (0 : Point k)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact NormalChart.RankAux.point_def _ _ _
  apply map_of_test
  exact ((first m k.val).mem (Nat.add_pos_right _ k.pos) hm hw).conj
    ((second m k.val).eq (show Tuple (fun _ : Point (m + k.val) ↦ (0 : Point k)) from
      fun _ ↦ Formula.const 0) S)

/-- Lemma 2.55 (nri:s2:quadratic), both applications of Lemma 2.53 with
zero limit function. The input on the full positive germ gives both
hypotheses on the prescribed fiber. -/
theorem differentiate_zero (hW : IsOpen W) (hw : S.DefSet W) (hdF : S.DefSet F)
    (hFW : ∀ z ∈ F, fstCoord m 1 z ∈ W ∧ 0 < last m 1 z 0)
    {u : Point (m + 1) → Point k} (hu : S.DefMap F u)
    (hstrip : ∀ x ∈ W, ∃ b > (0 : ℝ), ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ F)
    (hl : ∀ x ∈ W, Tendsto (fun s ↦ u (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0)) :
    ∃ A ⊆ W, IsOpen A ∧ S.DefSet A ∧ ∃ O ⊆ F, IsOpen O ∧ S.DefSet O ∧
      dimension (W \ A) < (m : EReal) ∧ ContDiffOn ℝ 1 u O ∧
      ∀ x ∈ A, ∃ b > (0 : ℝ), (∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ O) ∧
        Tendsto (fun s : ℝ ↦ ‖fderiv ℝ (fun y ↦ u (concatenate y (singletonCoord s))) x‖ +
          s * ‖deriv (fun t ↦ u (concatenate x (singletonCoord t))) s‖) (𝓝[>] 0) (𝓝 0) := by
  let r (x : Point m) := {s ∈ Ioi (0 : ℝ) | concatenate x (singletonCoord s) ∈ F}
  have hp : F ⊆ image2 concatenate W (singletonCoord '' Ioi 0) := by
    intro z hz
    refine ⟨fstCoord m 1 z,(hFW z hz).1,last m 1 z,?_,split_coords z⟩
    refine ⟨_,(hFW z hz).2,?_⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hpos (x : Point m) : r x ⊆ Ioi (0 : ℝ) := fun _ h ↦ h.1
  have hr (x) (hx : x ∈ W) : (0 : ℝ) ∈ closure (r x) ∧
      Tendsto (fun s ↦ u (concatenate x (singletonCoord s))) (𝓝[r x] 0) (𝓝 0) := by
    obtain ⟨b,hb,hs⟩ := hstrip x hx
    have hsub : Ioo 0 b ⊆ r x := fun s ht ↦ ⟨ht.1,hs s ht⟩
    refine ⟨closure_mono hsub ?_,(hl x hx).mono_left (nhdsWithin_mono 0 (hpos x))⟩
    rw [closure_Ioo hb.ne]
    exact left_mem_Icc.mpr hb.le
  obtain ⟨A,hA,hoA,hdA,O,hO,hoO,hdO,hs,_,hreg,hg⟩ :=
    Unary.differentiation_original S m k W hW hw F hp hdF u (fun _ ↦ 0) hu (zero_def hw)
      r (fun x _ ↦ ⟨hpos x,rfl⟩) hr
  refine ⟨A,hA,hoA,hdA,O,hO,hoO,hdO,hs,hreg,?_⟩
  intro x hx
  simpa only [fderiv_const_apply,sub_zero] using hg x hx

/-- Lemma 2.55 (nri:s2:quadratic), extract each nonnegative derivative
term from the limit furnished by Lemma 2.53. -/
theorem split_derivative_limit {a c : ℝ → ℝ}
    (ha : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ a s) (hc : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ c s)
    (h : Tendsto (fun s ↦ a s + c s) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto a (𝓝[>] 0) (𝓝 0) ∧ Tendsto c (𝓝[>] 0) (𝓝 0) := by
  exact ⟨squeeze_zero' ha (hc.mono fun _ hh ↦ le_add_of_nonneg_right hh) h,
    squeeze_zero' hc (ha.mono fun _ hh ↦ le_add_of_nonneg_left hh) h⟩

#print axioms zero_def
#print axioms differentiate_zero
#print axioms split_derivative_limit
end DefinableGradient.Barrier
