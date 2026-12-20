module

public import DefinableGradient.AngularCostLimit

/-! # Excluding the exceptional parameters and radii -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open Formula OMinimal
variable {S : OMinimal} {k : ℕ+} {H V : Set (Point 1)} {a r R A : ℝ}

/-- Lemma 2.56 (nri:s2:angular), the one-dimensional cylindrical cells
of a definable exceptional set of dimension less than one miss an entire
positive germ at zero. -/
theorem thin_line_germ {E : Set (Point 1)} (hd : S.DefSet E) (hthin : dimension E < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), singletonCoord t ∉ E := by
  by_contra h
  have hf : ∃ᶠ t in 𝓝[>] (0 : ℝ), singletonCoord t ∈ E := h
  have he := Unary.right_interval (S.line ((S.defSet_pos one_pos _).mp hd)) hf
  obtain ⟨η,hη,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  let B := (fun x : Point 1 ↦ x 0) ⁻¹' Ioo 0 η
  have hB : IsOpen B := isOpen_Ioo.preimage (EuclideanSpace.proj 0 : Point 1 →L[ℝ] ℝ).continuous
  have hs : B ⊆ E := by
    intro x hx
    have hx' : singletonCoord (x 0) = x := by ext i; rw [Fin.fin_one_eq_zero i]; rfl
    exact hx' ▸ hsub hx
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hη
  have hz := hB.subset_interior_iff.mpr hs (show singletonCoord t ∈ B from ht)
  rw [Boundary.small_interior _ (by simpa using hthin)] at hz
  exact hz

/-- Lemma 2.56 (nri:s2:angular), a definable H whose removal of the
regular V loses only lower dimension cannot accumulate at zero if V contains
no initial interval. -/
theorem angular_parameter_cutoff (hH : S.DefSet H) (hV : S.DefSet V)
    (hd : dimension (H \ V) < 1)
    (hno : ∀ η : ℝ, 0 < η → Ioo 0 η ⊆ singletonCoord ⁻¹' V → False) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Ioo 0 κ, singletonCoord a ∉ H := by
  have havoid := thin_line_germ (S.difference hH hV) hd
  have hposs : ∀ᶠ a in 𝓝[>] (0 : ℝ), singletonCoord a ∉ H := by
    by_contra h
    have hf : ∃ᶠ t in 𝓝[>] (0 : ℝ), singletonCoord t ∈ H := h
    have hVf : ∃ᶠ t in 𝓝[>] (0 : ℝ), singletonCoord t ∈ V :=
      (hf.and_eventually havoid).mono fun _ hh ↦ by_contra fun hn ↦ hh.2 ⟨hh.1,hn⟩
    obtain ⟨η,hη,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (Unary.right_interval (S.line ((S.defSet_pos one_pos _).mp hV)) hVf)
    exact hno η hη hs
  obtain ⟨κ,hκ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hposs
  exact ⟨min κ 1,⟨lt_min hκ one_pos,min_le_right _ _⟩,
    fun _ h ↦ hs ⟨h.1,h.2.trans_le (min_le_left _ _)⟩⟩

/-- Lemma 2.56 (nri:s2:bad-radii), absence of zero from the fiber closure
supplies a positive radius smaller than R on which every violation is absent. -/
theorem angular_radius_cutoff {Y : ℝ → Point k → Prop} (hR : 0 < R)
    (h : (0 : ℝ) ∉ closure {r ∈ Ioo 0 R | ∃ ω, Y r ω}) :
    ∃ δ ∈ Ioo 0 R, ∀ r ∈ Ioo 0 δ, ∀ ω, ¬Y r ω := by
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ {r ∈ Ioo 0 R | ∃ ω, Y r ω} :=
    (not_frequently.mp (fun hf ↦ h (mem_closure_iff_frequently.mpr hf))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨η,hη,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨δ,hδ⟩ := exists_between (lt_min hη hR)
  exact ⟨δ,⟨hδ.1,hδ.2.trans_le (min_le_right _ _)⟩,fun r hr ω hω ↦
    hs ⟨hr.1,hr.2.trans (hδ.2.trans_le (min_le_left _ _))⟩
      ⟨⟨hr.1,hr.2.trans (hδ.2.trans_le (min_le_right _ _))⟩,ω,hω⟩⟩

/-- Lemma 2.56 (nri:s2:violation), translate the lower bound complementary
to the violating strict inequality into the exact rescaled squared inequality. -/
theorem angular_square (v : Point k) (ha : 0 < a) (hr : 0 < r) (hA : 0 < A)
    (h : r * Real.sqrt A * a⁻¹ ≤ ‖v‖) :
    A * a ^ (-2 : ℤ) ≤ ‖r⁻¹ • v‖ ^ 2 := by
  have hlo : Real.sqrt A * a⁻¹ ≤ r⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ hr]
    linarith only [h,mul_assoc r (Real.sqrt A) a⁻¹]
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg A) (inv_nonneg.mpr ha.le)) hlo 2
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),zpow_neg, zpow_ofNat]
  simpa only [mul_pow,Real.sq_sqrt hA.le,inv_pow] using hh

#print axioms thin_line_germ
#print axioms angular_parameter_cutoff
#print axioms angular_radius_cutoff
#print axioms angular_square
end DefinableGradient.Barrier
