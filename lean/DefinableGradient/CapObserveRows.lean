module

public import DefinableGradient.CapObserveSigma

/-! # Applying differential row selection to the band -/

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

/-- Lemma 5.8 (lem:cap-controls, eq:cap-band-rows). Differential
rows with the constant vertical majorant 2k. Write k^(3/2) as k√k. -/
theorem band_rows {G : Set (Point μ)} (hg : G ∈ B.C.polarFamily)
    (ho : IsOpen G) (hs : G ⊆ B.O) :
    ∃ V ∈ B.C.polarFamily, IsOpen V ∧ V ⊆ G ∧
    ∃ (p : ℕ+) (φ : Point μ → Point p), Bornology.IsBounded (φ '' V) ∧
      B.C.S.DefMap V φ ∧ ContDiffOn ℝ 2 φ V ∧
      ∀ y ∈ V, ∀ s ∈ Ioo 0 B.radius, ∀ v,
        ‖fderiv ℝ (fun b ↦ B.σ (b,s)) y v‖ ≤
          8 * (B.C.m + 1 : ℝ) * (κ : ℝ) * Real.sqrt κ * ‖fderiv ℝ φ y v‖ := by
  let Z := {z : Point 1 | z 0 ∈ Ioo 0 B.radius}
  let F := fun p : Point μ × Point 1 ↦ B.σ (p.1,p.2 0)
  obtain ⟨hn,hb,hd,hD,hdD,hc,hF,hfb,hθ⟩ := sigma_data B hg ho hs
  have hk : 1 ≤ (κ : ℝ) := by exact_mod_cast B.C.k.pos
  have ht (y) (hy : y ∈ G) (z) (hz : z ∈ Z) :
      1 ≤ 2 * (κ : ℝ) ∧ ‖fderiv ℝ (fun u ↦ F (y,u)) z‖ ≤ 2 * (κ : ℝ) := by
    refine ⟨by linarith,?_⟩
    have hc' : ContDiffOn ℝ 2 (fun t ↦ B.σ (y,t)) (Ioo 0 B.radius) :=
      B.regular.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ ⟨hs hy,h⟩)
    have h := (hc'.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by norm_num)
    let P : Point 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have he := h.hasDerivAt.hasFDerivAt.comp z (P.hasFDerivAt (x := z))
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [show fderiv ℝ (fun u ↦ F (y,u)) z = _ from he.fderiv]
    change ‖w 0 • deriv (fun t ↦ B.σ (y,t)) (z 0)‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul (B.derivatives y (hs hy) _ hz).2.2.2 (PiLp.norm_apply_le w 0)
      (norm_nonneg _) (by positivity)
  obtain ⟨V,hv,hw,p,φ,hb',hd',hc',h⟩ := differential_rows_original B.C.S ℓ 1 B.C.k G _
    (Levels.WorkPrimitive.restricted (polar_tests_original B.C).1 hg ho) Z hn hb hd (G ×ˢ Z)
    (fun _ h ↦ ⟨h.1,mem_univ _⟩) hD hdD Subset.rfl F hc hF hfb
      (fun _ ↦ 2 * (κ : ℝ)) hθ ht
  refine ⟨V,hv.1,hw,hv.2,p,φ,hb',hd',hc',fun y hy s h' v ↦ ?_⟩
  refine (h y hy (singletonCoord s) h' v).trans_eq ?_
  change 4 * ((B.C.m + 1 : ℕ) : ℝ) * Real.sqrt κ * (2 * (κ : ℝ)) * ‖fderiv ℝ φ y v‖ = _
  apply congrArg (· * ‖fderiv ℝ φ y v‖)
  push_cast
  ring

#print axioms band_rows

end DefinableGradient.Bands.Control
