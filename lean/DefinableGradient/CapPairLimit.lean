module

public import DefinableGradient.CapPairChoice
public import DefinableGradient.CapEndDerivative

/-! # Small rescaled derivatives of the chosen pairs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

open Cap.Endpoint

/-- Lemma 5.8 (lem:cap-controls, after eq:cap-pair-chain). Apply
monotonicity and 2.53 to the chosen map on the entire open cylinder. -/
theorem small_derivative {ϑ : Point (μ + 1) → Point (κ + κ)}
    (hd : B.C.S.DefMap (tube (j := ℓ) (interior (exceptional B)) 1) ϑ)
    (hp : ∀ y ∈ interior (exceptional B), ∀ t ∈ Ioo (0 : ℝ) 1,
      pairs B y (ϑ (concatenate y (singletonCoord t)))) :
    ∃ G ⊆ interior (exceptional B), IsOpen G ∧ B.C.S.DefSet G ∧
      dimension (interior (exceptional B) \ G) < ((μ : ℕ) : EReal) ∧
      ∀ y ∈ G, ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 ε,
        DifferentiableAt ℝ ϑ (concatenate y (singletonCoord t)) ∧
        t * ‖fderiv ℝ (fun b ↦ ϑ (concatenate b (singletonCoord t))) y‖ < 1 := by
  let X := interior (exceptional B)
  let D := tube (j := ℓ) X 1
  have hX := B.C.S.interior_def (exceptional_def B)
  have hD : B.C.S.DefSet D :=
    ((first μ 1).mem (Nat.succ_pos _) (Nat.succ_pos _) hX).conj
      ((second μ 1 0).inSet B.C.S (convex_Ioo 0 1))
  have hb : Bornology.IsBounded (ϑ '' D) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have he := pairs_norm B (hp (readPair x).1 hx.1 (readPair x).2 hx.2)
    have hr : concatenate (readPair x).1 (singletonCoord (readPair x).2) = x := pair_read x
    rw [hr] at he
    nlinarith
  obtain ⟨A,ha,hl⟩ := limit_map (m := ℓ) (k := κ₂) zero_lt_one hX hd hb
  have hs : D ⊆ image2 concatenate X (singletonCoord '' Ioi 0) := by
    intro z hz
    exact ⟨(readPair z).1,hz.1,singletonCoord (readPair z).2,⟨_,hz.2.1,rfl⟩,pair_read z⟩
  have hf (y) (hy : y ∈ X) : Ioo (0 : ℝ) 1 ⊆ Ioi 0 ∧
      Ioo 0 1 = {s ∈ Ioi 0 | concatenate y (singletonCoord s) ∈ D} := by
    refine ⟨Ioo_subset_Ioi_self,?_⟩
    ext s
    exact ⟨fun h ↦ ⟨h.1,(over (j := ℓ)).mpr ⟨hy,h⟩⟩,
      fun h ↦ ((over (j := ℓ)).mp h.2).2⟩
  have hlim (y) (hy : y ∈ X) : (0 : ℝ) ∈ closure (Ioo 0 1) ∧
      Tendsto (fun s ↦ ϑ (concatenate y (singletonCoord s))) (𝓝[Ioo 0 1] 0) (𝓝 (A y)) := by
    rw [closure_Ioo zero_ne_one,nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact ⟨left_mem_Icc.mpr zero_le_one,hl y hy⟩
  obtain ⟨G,hg,hgo,hgd,U,_,hu,_,he,_,hc,h⟩ := Unary.differentiation_original B.C.S μ κ₂ X
    isOpen_interior hX D hs hD _ _ hd ha (fun _ ↦ Ioo 0 1) hf hlim
  refine ⟨G,hg,hgo,hgd,he,fun y hy ↦ ?_⟩
  obtain ⟨δ,hδ,hd',ht⟩ := h y hy
  change Point μ → Point (κ + κ) at A
  let T := fun t ↦ fderiv ℝ (fun b ↦ ϑ (concatenate b (singletonCoord t))) y
  have hzero : Tendsto (fun t ↦ ‖T t - fderiv ℝ A y‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact le_add_of_nonneg_right (mul_nonneg (le_of_lt ht') (norm_nonneg _))
  have ht' : Tendsto T (𝓝[>] 0) (𝓝 (fderiv ℝ A y)) :=
    (tendsto_iff_norm_sub_tendsto_zero).mpr hzero
  have hz : Tendsto (fun t ↦ t * ‖T t‖) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h₀.mul ht'.norm
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
      DifferentiableAt ℝ ϑ (concatenate y (singletonCoord t)) ∧ t * ‖T t‖ < 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT hδ,
      hz.eventually (gt_mem_nhds zero_lt_one)] with t ht1 ht2 ht3
    exact ⟨ht1,(hc.contDiffAt (hu.mem_nhds (hd' t ht2))).differentiableAt one_ne_zero,ht3⟩
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨r,hr,hr'⟩ := exists_between hε
  exact ⟨r,(hh ⟨hr,hr'⟩).1,fun t ht ↦ (hh ⟨ht.1,ht.2.trans hr'⟩).2⟩

#print axioms small_derivative

end DefinableGradient.Bands.Control
