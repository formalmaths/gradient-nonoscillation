module

public import DefinableGradient.QuadraticSelectAnnulus
public import DefinableGradient.QuadraticSelectTests

/-! # Choosing a minimum-norm point in the compact selector fiber -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {m k : ℕ} {U W : Set (Point m)} {D : Set (Point (m + k))}
  {width ε : Point m → ℝ} {H : Point (m + k) → ℝ} {p : Point (m + k) → Point k}

/-- Lemma 2.55 (nri:s2:quadratic). The feasible points
and the minimizers each form a definable family. Minimize the norm on every
nonempty compact fiber, then apply definable choice on exactly the projection. -/
theorem select_min_norm (hk : 0 < k) (hw : S.DefScalar U width)
    (he : S.DefScalar U ε) (hH : S.DefScalar D H) (hp : S.DefMap D p)
    (hwpos : ∀ b ∈ U, 0 < width b)
    (hball : ∀ b ∈ U, ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D)
    (hHC : ContinuousOn H D) (hpC : ContinuousOn p D) (hW : S.DefSet W) (hWU : W ⊆ U) :
    let F := selectorDomain W width ε H p
    let Y := fun z : Point (m + 1) ↦ selectorFiber width ε H p (fstCoord m 1 z) (last m 1 z 0)
    S.DefSet F ∧ ∃ u : Point (m + 1) → Point k, S.DefMap F u ∧
      ∀ z ∈ F, u z ∈ Y z ∧ ∀ y ∈ Y z, ‖u z‖ ≤ ‖y‖ := by
  intro F Y
  let n := m + 1
  let P := fun z : Point n ↦ {y : Point k | fstCoord m 1 z ∈ U ∧ y ∈ Y z}
  have hP : Fibers S P := selector_test (Nat.add_pos_right n hk) hk hw he hH hp hwpos hball
    ((first m 1).lift k) (second n k) ((second m 1 0).lift k)
  have hbase : Test S (fun z : Point n ↦ fstCoord m 1 z ∈ W) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases W.eq_empty_or_nonempty with rfl | h
      · exact iff_test (Test.true_test S _).neg fun _ ↦ by simp
      · rw [h.eq_univ]
        exact Test.true_test S _
    · exact (first m 1).mem (Nat.succ_pos _) hm hW
  have hwit := exists_point (Nat.succ_pos m) hk (P := fun z y ↦ y ∈ P z) hP
  have hF : S.DefSet F := iff_test (hbase.conj (((Formula.const 0).lt (second m 1 0) S).conj hwit))
    fun _ ↦ ⟨fun ⟨hb,hs,y,_,hy⟩ ↦ ⟨hb,hs,y,hy⟩,
      fun ⟨hb,hs,y,hy⟩ ↦ ⟨hb,hs,y,hWU hb,hy⟩⟩
  let M := fun z ↦ {y ∈ P z | ∀ w ∈ P z, ‖y‖ ^ 2 ≤ ‖w‖ ^ 2}
  have hM : Fibers S M := by
    refine Test.conj hP ?_
    apply all_points (Nat.add_pos_right n hk) hk
    exact both (hP.test hk (Nat.add_pos_right _ hk) ((first n k).lift k) (second _ k))
      (((second n k).lift k).sq.le (second _ k).sq S)
  have hne (z) (hz : z ∈ F) : (M z).Nonempty := by
    have hc := selector_compact (ε := ε) (hball _ (hWU hz.1)) hHC hpC (last m 1 z 0)
    obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hz.2.2 continuous_norm.continuousOn
    exact ⟨y,⟨hWU hz.1,hy⟩,fun w hw ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hmin hw.2)⟩
  obtain ⟨u,hu,hmin⟩ := hM.choice (Nat.succ_pos m) hk hF hne
  refine ⟨hF,u,hu,?_⟩
  intro z hz
  have h := hmin z hz
  exact ⟨h.1.2,fun y hy ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (h.2 y ⟨hWU hz.1,hy⟩)⟩

/-- Lemma 2.55 (nri:s2:quadratic). Put s = √H(b,y)
at the small witness, and transfer its norm bound to the minimizing selector. -/
theorem small_scale {u : Point (m + 1) → Point k} {b : Point m} (hb : b ∈ W) (he : 0 < ε b)
    (hsel : ∀ z ∈ selectorDomain W width ε H p,
      ∀ y ∈ selectorFiber width ε H p (fstCoord m 1 z) (last m 1 z 0), ‖u z‖ ≤ ‖y‖)
    {γ : ℝ} (hγ : 0 < γ) (hwit : ∃ y : Point k, 0 < ‖y‖ ∧ ‖y‖ ≤ width b ∧
      ε b * ‖p (concatenate b y)‖ ^ 2 + ‖y‖ ^ 2 / γ ^ 2 < H (concatenate b y) ∧
      H (concatenate b y) < γ ^ 2) :
    ∃ y : Point k, ∃ s ∈ Ioo 0 γ, s ^ 2 = H (concatenate b y) ∧ y ∈ selectorFiber width ε H p b s ∧
      concatenate b (singletonCoord s) ∈ selectorDomain W width ε H p ∧
      ‖u (concatenate b (singletonCoord s))‖ ≤ ‖y‖ ∧ ‖y‖ < γ * s := by
  obtain ⟨y,hy,hyw,hlo,hhi⟩ := hwit
  have hp' := mul_nonneg he.le (sq_nonneg ‖p (concatenate b y)‖)
  have hsq := div_pos (sq_pos_of_pos hy) (sq_pos_of_pos hγ)
  have hHpos : 0 < H (concatenate b y) := by linarith
  let s := Real.sqrt (H (concatenate b y))
  have hsp : 0 < s := Real.sqrt_pos.mpr hHpos
  have hss : s ^ 2 = H (concatenate b y) := Real.sq_sqrt hHpos.le
  have hsγ : s < γ := by nlinarith only [hhi,hss,hsp,hγ]
  have hY : y ∈ selectorFiber width ε H p b s :=
    ⟨hyw,hss.symm,by linarith only [hss,hlo,hsq]⟩
  have hF : concatenate b (singletonCoord s) ∈ selectorDomain W width ε H p := by
    simpa only [selectorDomain,mem_ofPred_eq,fstCoord_concat,last_concat,singletonCoord,
      WithLp.ofLp_toLp] using
      (show b ∈ W ∧ 0 < s ∧ (selectorFiber width ε H p b s).Nonempty from ⟨hb,hsp,y,hY⟩)
  have hmin := hsel _ hF y (by
    simpa only [fstCoord_concat,last_concat,singletonCoord,WithLp.ofLp_toLp] using hY)
  have hsmall : ‖y‖ ^ 2 / γ ^ 2 < s ^ 2 := by linarith only [hlo,hss,hp']
  refine ⟨y,s,⟨hsp,hsγ⟩,hss,hY,hF,hmin,?_⟩
  apply (sq_lt_sq₀ (norm_nonneg _) (mul_pos hγ hsp).le).mp
  rw [mul_pow,mul_comm (γ ^ 2)]
  exact (div_lt_iff₀ (sq_pos_of_pos hγ)).mp hsmall

#print axioms select_min_norm
#print axioms small_scale

end DefinableGradient.Barrier
