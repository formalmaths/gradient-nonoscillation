module

public import DefinableGradient.TangentOriginalRatio
public import DefinableGradient.TangentOriginalVelocity

public import DefinableGradient.VariationEnd

/-! # Pass from the projected ratio to the unit secant -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

/-- Corollary 8.7 (nri:unit-tangent), after eq:obs-ratio.
Normalization is continuous at a unit vector and fixes it. -/
theorem unit_continuous {n : ℕ} {e : Point n} (he : ‖e‖ = 1) :
    ContinuousAt unitMap e ∧ unitMap e = e := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  constructor
  · have h : ContinuousAt (fun v : Point n ↦ ‖v‖⁻¹ • v) e :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_id
    apply h.congr
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn] with v hv
    exact (unitMap_of_ne hv).symm
  rw [unitMap_of_ne hn,he,inv_one,one_smul]

#print axioms unit_continuous

variable (C : Clock) {z : ℝ}
local notation "O" => oriented C.I z
local notation "x" => turn C.θ z
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)
local notation "w" => (fun r ↦ unitMap (z • C.X (x r)))

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-secant. The projected
ratio has the same unit vector as the designated secant. Pass to its
limit, then use the bounded variation clause on the physical domain. -/
theorem secant (hc : ClocksStatement) (hz : z ∈ C.Z)
    (hx : ContDiffOn ℝ 1 x O) {a : ℝ} (ha : a ∈ O) {e : Point C.n} (he : ‖e‖ = 1)
    (hw : ∀ r ∈ O ∩ Ioi a, deriv x r ≠ 0 ∧ w r = ‖deriv x r‖⁻¹ • deriv x r)
    (ht : EndZero O (fun r ↦ ‖w r - e‖)) (q : Point C.n) (hq : C.v z = -1 ∨ q = C.p z) :
    let g := fun r ↦ unitMap (C.v z • (q - x r))
    ∃ b ∈ O ∩ Ioi a, q ∉ x '' (O ∩ Ioi b) ∧
      totalVariation (O ∩ Ioi b) g < ⊤ ∧ EndZero O (fun r ↦ ‖g r - e‖) := by
  intro g
  let h := fun r ↦ ⟪e,x r - q⟫
  have ho := open_end C hz
  have hconv := C.oriented_convex hz
  obtain ⟨hh,l,hl,hproj,ht',hdisp⟩ := projection ho hconv hx ha he hw ht q
  obtain ⟨hsg,hT,_⟩ := C.parameters z hz
  obtain ⟨m,hm,_,hn,hpos,hlim⟩ := ratio (e := e) ho hconv hx hsg hT
    (C.admissible z hz) (hc C z hz).1 hq hl.1 hh
    (fun r hr ↦ (hproj r hr).2.2.1) ht' hdisp
  have hne (r) (hr : r ∈ O ∩ Ioi m) : h r ≠ 0 := fun he ↦ hn ⟨r,hr,he⟩
  have hq' : q ∉ x '' (O ∩ Ioi m) := by
    rintro ⟨r,hr,hq⟩
    exact hne r hr (by simp [h,hq])
  let y := fun r ↦ (h r)⁻¹ • (x r - q)
  have heq (r) (hr : r ∈ O ∩ Ioi m) : unitMap (y r) = g r := by
    have heq' : (-C.v z * h r) • y r = C.v z • (q - x r) := by
      unfold y
      rw [mul_smul,smul_inv_smul₀ (hne r hr),neg_smul,smul_sub,neg_sub,smul_sub]
    rw [← positive_normalization _ _ (hpos r hr)]
    exact congrArg unitMap heq'
  have he' : EndZero O (fun r ↦ ‖g r - e‖) := by
    obtain ⟨hcont,hfix⟩ := unit_continuous he
    have hy : Tendsto y (endFilter O) (𝓝 e) := (converges ho ⟨a,ha⟩).mp hlim
    have hgy := hcont.tendsto.comp hy
    rw [hfix] at hgy
    apply (converges ho ⟨a,ha⟩).mpr
    exact hgy.congr' ((tail ho hm.1).mono heq)
  let k := fun y ↦ unitMap (C.v z • (q - y))
  have hk : C.S.DefMap C.U k := secant_def C.hU.2 q (C.v z)
  have hs : O ∩ Ioi m ⊆ O ∩ x ⁻¹' C.U := fun _ hr ↦ ⟨hr.1,C.turn_maps hz hr.1⟩
  have hb : BddAbove ((fun t ↦ ‖k (x t)‖) '' (O ∩ Ioi m)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨r,_,rfl⟩
    by_cases hn : C.v z • (q - x r) = 0
    · simp [k,hn,unitMap]
    exact (norm_unitMap hn).le
  obtain ⟨b,hb,_,hvar,_⟩ := (variation_end hc C C.n C.U Subset.rfl C.hU.2 k hk).2 z hz m hm.1 hs hb
  have hsb : O ∩ Ioi b ⊆ O ∩ Ioi m := fun _ hr ↦ ⟨hr.1,lt_trans hb.2 hr.2⟩
  exact ⟨b,⟨hb.1,lt_trans hl.2 (lt_trans hm.2 hb.2)⟩,fun hy ↦ hq' (image_mono hsb hy),
    hvar,he'⟩

#print axioms secant

end DefinableGradient.Observations.Tangent
