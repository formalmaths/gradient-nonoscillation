module

public import DefinableGradient.ClockTerminalSequence
import Mathlib.Tactic.Linarith

/-! # Transfer of the lower limit and of eventual statements through the clock -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ} {d b : ℝ} {τ : ℝ → ℝ} {y : ℝ → Point C.n}
local notation "J₀" => oriented C.I z
local notation "P₀" => Set.inter (oriented C.I z) (Ioi d)
local notation "K₀" => interior (τ '' P₀)
local notation "O₀" => Set.inter K₀ (Ioi (τ b))

/-- Corollary 8.2 (nri:clocks).
The lifted path stays in the chart on O. The clock images of the
original lower-limit sequence approach the end of K with vanishing
values of the same quantity, giving the required lower limit on O. -/
theorem lifted_cluster (hz : z ∈ C.Z) (hd : d ∈ J₀ ∩ Ioi (C.T z)) (hb : b ∈ P₀)
    (hcof : (∀ r ∈ J₀ ∩ Ioi b, τ r ∈ K₀) ∧
      ∀ u ∈ K₀, ∃ a ∈ J₀ ∩ Ioi b, ∀ r ∈ J₀ ∩ Ioi a, u < τ r)
    (hx : ∀ r ∈ P₀, y (τ r) = turn C.θ z r) :
    (∀ u ∈ O₀, y u - C.p z ∈ chartDomain C.n (C.v z)) ∧
      LowerLimitZero O₀ 1 (fun u ↦ ‖y u - C.p z‖ ^ C.v z) := by
  constructor
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := interior_subset hu.1
    rw [hx _ ht]
    exact C.admissible z hz t ⟨ht.1, lt_trans hd.2 ht.2⟩
  · obtain ⟨r, hr, htop, hlim⟩ := C.lower_sequence hz hb.1
    intro δ hδ u hu
    have hu' : u ∈ O₀ := interior_subset hu
    obtain ⟨a, ha, hl⟩ := hcof.2 u hu'.1
    obtain ⟨i, hai, hi⟩ := ((htop a ha.1).and (hlim.eventually (gt_mem_nhds hδ))).exists
    have hlt := hl (r i) ⟨(hr i).1, hai⟩
    have hmem : τ (r i) ∈ O₀ := ⟨hcof.1 _ (hr i), lt_trans hu'.2 hlt⟩
    refine ⟨τ (r i), ?_, by rwa [one_mul, sub_pos], ?_⟩
    · have ho : IsOpen O₀ := isOpen_interior.inter isOpen_Ioi
      rwa [ho.interior_eq]
    · change ‖y (τ (r i)) - C.p z‖ ^ C.v z < δ
      rw [hx _ ⟨(hr i).1, lt_trans hb.2 (hr i).2⟩]
      exact hi

/-- Corollary 8.2 (nri:clocks).
Take the eventual indicator value on the lifted tail back to a tail
strictly beyond b, and pull back every positive tolerance in the limit. -/
theorem terminal_transfer (hb : b ∈ P₀)
    (hcof : (∀ r ∈ J₀ ∩ Ioi b, τ r ∈ K₀) ∧
      ∀ u ∈ K₀, ∃ a ∈ J₀ ∩ Ioi b, ∀ r ∈ J₀ ∩ Ioi a, u < τ r)
    (hx : ∀ r ∈ P₀, y (τ r) = turn C.θ z r) {A : Set (Point C.n)}
    (htail : RightLimitZero O₀ (fun u ↦ ‖y u - C.p z‖ ^ C.v z) ∧
      ∃ f ∈ O₀, ∃ e ∈ ({0, 1} : Set ℕ), ∀ u ∈ O₀ ∩ Ici f, Blocks.hit y A u = e) :
    EndZero J₀ (fun t ↦ ‖turn C.θ z t - C.p z‖ ^ C.v z) ∧
      ∃ a ∈ J₀ ∩ Ioi b, ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
        ∀ t ∈ J₀ ∩ Ioi a, Blocks.hit (turn C.θ z) A t = e := by
  have hback (u : ℝ) (hu : u ∈ O₀) : ∃ a ∈ J₀ ∩ Ioi b,
      ∀ r ∈ J₀ ∩ Ioi a, τ r ∈ O₀ ∧ u < τ r ∧ y (τ r) = turn C.θ z r := by
    obtain ⟨a, ha, hl⟩ := hcof.2 _ hu.1
    refine ⟨a, ha, ?_⟩
    intro r hr
    have hbr : b < r := lt_trans ha.2 hr.2
    exact ⟨⟨hcof.1 _ ⟨hr.1, hbr⟩, lt_trans hu.2 (hl _ hr)⟩, hl _ hr,
      hx _ ⟨hr.1, lt_trans hb.2 hbr⟩⟩
  obtain ⟨hlim, f, hf, e, he, hi⟩ := htail
  constructor
  · intro δ hδ
    obtain ⟨u, hu, hδu⟩ := hlim δ hδ
    obtain ⟨a, ha, h⟩ := hback u hu
    refine ⟨a, ha.1, ?_⟩
    intro t ht
    obtain ⟨ht', hlt, heq⟩ := h _ ht
    change ‖turn C.θ z t - C.p z‖ ^ C.v z < δ
    rw [← heq]
    exact hδu _ ht' hlt
  · obtain ⟨a, ha, h⟩ := hback f hf
    refine ⟨a, ha, e, he, ?_⟩
    intro t ht
    obtain ⟨ht', hlt, heq⟩ := h _ ht
    have hhit := hi _ ⟨ht', hlt.le⟩
    unfold Blocks.hit at hhit ⊢
    rwa [← heq]

#print axioms lifted_cluster
#print axioms terminal_transfer

end DefinableGradient.Observations.Clock
