module

public import DefinableGradient.Barrier
public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.RankJacobian
public import DefinableGradient.InverseCoordinates

/-! # A definable closed-ball radius along the zero section -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Cover NormalChart

variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)}
  {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ}

/-- Lemma 2.55 (nri:s2:quadratic). Each fiber of the
open domain around the zero section contains a closed positive-radius
ball. The possible radii in (0,1] form a definable relation. -/
theorem closed_radius (hU : S.DefSet U) (ho : IsOpen D) (hd : S.DefSet D)
    (hzero : ∀ x ∈ U, concatenate x (0 : Point k) ∈ D) :
    ∃ a : Point m → ℝ, S.DefScalar U a ∧ ∀ x ∈ U,
      a x ∈ Ioc (0 : ℝ) 1 ∧ ∀ y : Point k, ‖y‖ ≤ a x → concatenate x y ∈ D := by
  classical
  let P := fun x ↦ {v : Point 1 | v 0 ∈ Ioc (0 : ℝ) 1 ∧
    ∀ y : Point k, ‖y‖ ≤ v 0 → concatenate x y ∈ D}
  have hne (x) (hx : x ∈ U) : (P x).Nonempty := by
    have hf : Continuous (fun y : Point k ↦ concatenate x y) :=
      (unpack m k.val).symm.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (ho.preimage hf) 0 (hzero x hx)
    refine ⟨singletonCoord (min (r/2) 1),⟨lt_min (half_pos hr) one_pos,min_le_right _ _⟩,?_⟩
    intro y hy
    apply hball
    change ‖y‖ ≤ min (r/2) 1 at hy
    simpa only [Metric.mem_ball,dist_zero_right] using
      (hy.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  by_cases hm : m = 0
  · choose v hv using fun x ↦ (hne x : x ∈ U → (P x).Nonempty)
    let a := fun x ↦ if h : x ∈ U then (v x h) 0 else 1
    refine ⟨a,?_,fun x hx ↦ ?_⟩
    · subst m
      exact RankAux.point_def S U _
    · simpa only [a,dite_eq_left hx] using
        (show (v x hx) 0 ∈ Ioc (0 : ℝ) 1 ∧ ∀ y : Point k, ‖y‖ ≤ (v x hx) 0 →
          concatenate x y ∈ D from hv x hx)
  have hm : 0 < m := Nat.pos_iff_ne_zero.mpr hm
  have hP : Fibers S P := by
    let v := second m 1 0
    have hb := ((Formula.const 0).lt v S).conj (v.le (Formula.const 1) S)
    have ht := all_points (Nat.succ_pos m) k.pos
      (P := fun z y ↦ ‖y‖ ^ 2 ≤ (last m 1 z 0) ^ 2 → concatenate (fstCoord m 1 z) y ∈ D)
      (both ((second _ k.val).sq.le ((v.lift k.val).sq) S)
        ((((first m 1).lift k.val).cat (second _ _)).mem (Nat.add_pos_right _ k.pos)
          (Nat.add_pos_right _ k.pos) hd))
    apply iff_test (hb.conj ht)
    intro z
    change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
    apply and_congr_right
    intro h
    exact forall_congr' fun y ↦ imp_congr_left (sq_le_sq₀ (norm_nonneg _) h.1.le)
  obtain ⟨v,hv,hsel⟩ := hP.choice hm one_pos hU hne
  exact ⟨fun x ↦ v x 0,RankAux.coord_def hm one_pos hv 0,hsel⟩

/-- Lemma 2.55 (nri:s2:quadratic). Differentiate the
identity on the open base along the zero section. -/
theorem zero_section_fderiv (h : Data S m k U D G) {x : Point m} (hx : x ∈ U) :
    fderiv ℝ (fun z ↦ G (concatenate z (0 : Point k))) x = 0 := by
  have he : (fun z ↦ G (concatenate z (0 : Point k))) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [h.base.1.mem_nhds hx] with z hz using h.vanishes z hz
  rw [he.fderiv_eq,fderiv_const_apply]

#print axioms closed_radius
#print axioms zero_section_fderiv

end DefinableGradient.Barrier
