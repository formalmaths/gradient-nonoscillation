module

public import DefinableGradient.CapLabelRoot

/-! # Implicit regularity and the inverse differential -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.EnergyBands
variable {m : ℕ} {V : Set (Point m)} {b : ℝ}
    {a c L : Point m → ℝ} {B : Set (Point m × ℝ)}
    {g e : Point m × ℝ → ℝ}

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-inverse). Apply the implicit
function theorem to u(y,E) − s v(y)/b. Differentiate that equation
in s to obtain the exact product and its positivity. -/
theorem inverse_regular (hb : 0 < b) (ho : IsOpen V) (hB : IsOpen B)
    (hg : ContDiffOn ℝ 2 g B) (hL : ContDiffOn ℝ 2 L V)
    (hp : ∀ z ∈ B, 0 < deriv (fun r ↦ g (z.1, r)) z.2)
    (hl : ∀ y ∈ V, 0 < L y)
    (hm : ∀ z ∈ V ×ˢ Ioo 0 b, (z.1, e z) ∈ B)
    (he : ∀ z ∈ V ×ˢ Ioo 0 b, ∀ E, (z.1, E) ∈ B →
      (g (z.1, E) = z.2 * (L z.1 / b) ↔ E = e z)) :
    ContDiffOn ℝ 2 e (V ×ˢ Ioo 0 b) ∧
      ∀ y ∈ V, ∀ s ∈ Ioo 0 b,
        let d := deriv (fun t ↦ e (y, t)) s
        let r := deriv (fun t ↦ g (y, t)) (e (y, s))
        0 < d ∧ d = r⁻¹ * (L y / b) ∧ 0 < b * r * d ∧ b * r * d = L y := by
  have hD := ho.prod (isOpen_Ioo (a := (0 : ℝ)) (b := b))
  have hc := implicit_height (L := fun y ↦ L y / b) hB hD hg
    ((hL.div_const b).comp contDiffOn_fst (fun _ hz ↦ hz.1)) hm he
    (fun z hz ↦ hp _ (hm z hz))
  refine ⟨hc,fun y hy s hs ↦ ?_⟩
  intro d r
  have hz : (y, s) ∈ V ×ˢ Ioo 0 b := ⟨hy,hs⟩
  have hr : 0 < r := hp _ (hm _ hz)
  have hc' : DifferentiableAt ℝ (fun t ↦ e (y, t)) s :=
    ((hc.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)).comp s
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hg' : DifferentiableAt ℝ (fun t ↦ g (y, t)) (e (y, s)) :=
    ((hg.contDiffAt (hB.mem_nhds (hm _ hz))).differentiableAt (by norm_num)).comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have heq : (fun t ↦ t * (L y / b)) =ᶠ[𝓝 s] (fun t ↦ g (y, t)) ∘ (fun t ↦ e (y, t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact ((he (y, t) ⟨hy,ht⟩ _ (hm (y, t) ⟨hy,ht⟩)).mpr rfl).symm
  have h' := ((hg'.hasDerivAt.comp s hc'.hasDerivAt).congr_of_eventuallyEq heq).unique
    ((hasDerivAt_id' s).mul_const (L y / b))
  rw [one_mul] at h'
  have h : d = r⁻¹ * (L y / b) := by rw [← h']; exact (inv_mul_cancel_left₀ hr.ne' d).symm
  have hh : b * r * d = L y := by rw [h]; field_simp
  exact ⟨by rw [h]; exact mul_pos (inv_pos.mpr hr) (div_pos (hl _ hy) hb),
    h,hh.symm ▸ hl _ hy,hh⟩

#print axioms inverse_regular

end DefinableGradient.Bands.Atlas
