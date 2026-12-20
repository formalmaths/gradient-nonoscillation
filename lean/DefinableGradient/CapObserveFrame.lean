module

public import DefinableGradient.CapObserveBlocks
public import DefinableGradient.CapObserveRows
public import DefinableGradient.SphereFieldSpeed

/-! # Frame, radial weight and band derivatives -/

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

open Polar Polar.Comparison

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observed). Bound the two
quantities separately by β⁻¹ times the speed of ψ. -/
theorem frame_control {y} (hy : y ∈ B.C.polarDomain) (v : Point μ) :
    ‖fderiv ℝ B.C.N (fstCoord B.C.m 1 y) (fstCoord B.C.m 1 v)‖ ≤
      (B.C.β : ℝ)⁻¹ * ‖fderiv ℝ B.L.ψ y v‖ ∧
    ‖y‖ ^ ((B.C.β : ℝ)-1) * ‖v‖ ≤ (B.C.β : ℝ)⁻¹ * ‖fderiv ℝ B.L.ψ y v‖ := by
  let q : ℕ+ := ℓ
  let r := Weight.extend (Weight.psi (q := q) B.C.β)
  have h₀ : y ∈ Weight.V q := (radius_data B.C B.L).2.2.2 _ hy
  have ho : IsOpen (Weight.V q) := isOpen_ne_fun continuous_id continuous_const
  have hβ : 0 < (B.C.β : ℝ) := by exact_mod_cast B.C.flow.hβ.1
  have hβ' : (B.C.β : ℝ) ≤ 1 := by exact_mod_cast B.C.flow.hβ.2
  have hr : DifferentiableAt ℝ r y :=
    ((Weight.psi_regular B.C.β).contDiffAt (ho.mem_nhds h₀)).differentiableAt one_ne_zero
  have h := (PolarTests.domain_data B.C).1.mem_nhds hy
  have hf := (((frame_derivative B.C hy).1.contDiffAt h).differentiableAt (by norm_num))
  have he : B.L.ψ =ᶠ[𝓝 y] fun b ↦ concatenate (frameBlock B.C b) (r b) := by
    filter_upwards [h] with b hb
    rw [B.L.packet b hb]
    unfold r
    rw [Weight.extend_psi]
    rfl
  obtain ⟨h₁,h₂⟩ := DiskMetric.concat_derivative hf hr v
  rw [he.fderiv_eq]
  constructor
  · rw [(frame_derivative B.C hy).2] at h₁
    exact ((norm_flat _).trans h₁).trans
      (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hβ).mpr hβ'))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr hβ).le)
    have hψ := (Weight.psi_speed (q := q) B.C.β B.C.flow.hβ ⟨y,h₀⟩ v).1
    rw [fderivWithin_of_isOpen ho h₀] at hψ
    rw [le_inv_mul_iff₀ hβ,← mul_assoc]
    exact hψ

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations). Start with
the frame and weight block followed by the differential rows for σ. -/
theorem first_blocks {V : Set (Point μ)} (hv : V ∈ B.C.polarFamily)
    (ho : IsOpen V) (hs : V ⊆ B.O) {p : ℕ+} {φ : Point μ → Point p}
    (hφ : Bornology.IsBounded (φ '' V) ∧ B.C.S.DefMap V φ ∧ ContDiffOn ℝ 2 φ V)
    (hh : ∀ y ∈ V, ∀ s ∈ Ioo 0 B.radius, ∀ v,
      ‖fderiv ℝ (fun b ↦ B.σ (b, s)) y v‖ ≤
        8 * (B.C.m + 1 : ℝ) * (κ : ℝ) * Real.sqrt κ * ‖fderiv ℝ φ y v‖) :
    ∃ (q : ℕ+) (f : Point μ → Point q), q.val = (B.C.m + κ) * κ + (μ) + p.val ∧
      (Bornology.IsBounded (f '' V) ∧ B.C.S.DefMap V f ∧ ContDiffOn ℝ 1 f V) ∧
      ∀ y ∈ V, ∀ s ∈ Ioo 0 B.radius, ∀ v : Point μ,
        ‖fderiv ℝ B.C.N (fstCoord B.C.m 1 y) (fstCoord B.C.m 1 v)‖ ≤ ‖fderiv ℝ f y v‖ ∧
        ‖y‖ ^ ((B.C.β : ℝ)-1) * ‖v‖ ≤ ‖fderiv ℝ f y v‖ ∧
        ‖fderiv ℝ (fun b ↦ B.σ (b, s)) y v‖ ≤ ‖fderiv ℝ f y v‖ := by
  let d : ℕ+ := ⟨(B.C.m + κ) * κ + (μ),Nat.add_pos_right _ (Nat.succ_pos _)⟩
  have hβ : 0 < (B.C.β : ℝ) := by exact_mod_cast B.C.flow.hβ.1
  obtain ⟨hu,hd⟩ := (polar_tests_original B.C).1.members _ hv
  have hψ := And.intro ((packet_bound B.C B.L).subset (image_mono (hs.trans B.base.2.2)))
    (And.intro (B.C.S.defMap_subset (Nat.succ_pos _) d.pos (packet_def B.C B.L) hd hu)
      ((packet_smooth B.C B.L).mono hu))
  obtain ⟨h₁,e₁⟩ := Levels.WorkOrder.scale_block ho (p := d) hψ (inv_pos.mpr hβ).le
  obtain ⟨h₂,e₂⟩ := Levels.WorkOrder.scale_block ho (p := p) hφ
    (show 0 ≤ 8 * (B.C.m + 1 : ℝ) * (κ : ℝ) * Real.sqrt κ by positivity)
  have h := DiskMetric.concat_data (Nat.succ_pos _) h₁ h₂
  refine ⟨⟨_,Nat.add_pos_left d.pos p.val⟩,_,rfl,⟨h.1,h.2.1,h.2.2.of_le (by norm_num)⟩,?_⟩
  intro y hy s ht v
  obtain ⟨a,b⟩ := DiskMetric.concat_derivative
    ((h₁.2.2.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num))
    ((h₂.2.2.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)) v
  rw [e₁ y hy] at a
  rw [e₂ y hy] at b
  have h' := frame_control B (hu hy) v
  exact ⟨h'.1.trans a,h'.2.trans a,(hh y hy s ht v).trans b⟩

#print axioms frame_control
#print axioms first_blocks

end DefinableGradient.Bands.Control
