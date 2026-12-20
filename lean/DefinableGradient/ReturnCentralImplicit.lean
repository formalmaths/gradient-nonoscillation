module

public import DefinableGradient.ReturnCentralChain

/-! # The three implicit derivative identities -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)
variable {y : Point m} {R v : ℝ}
local notation "z₀" => ((y, R), v)
local notation "s₀" => χ ((y, R), v)
local notation "λ₀" => deriv (fun t ↦ H ((y, R), t)) (χ ((y, R), v))
local notation "π₀" => deriv (fun r ↦ H ((y, r), χ ((y, R), v))) R
local notation "D₀" => (fun x ↦ χ ((x, R), v))

/-- Lemma 6.4 (nri:central, eq:central-implicit and eq:central-base).
The two scalar identities and the full gradient relation on the
open implicit domain. -/
theorem root_partials (hP : IsOpen P) (hD : IsOpen D) (hs : D ⊆ E ×ˢ Ioo 0 1)
    (he : ContDiffOn ℝ 2 e (E ×ˢ Ioo 0 1))
    (hH : ContDiffOn ℝ 2 H (P ×ˢ T₀))
    (ho : IsOpen A₀) (hc : ContDiffOn ℝ 2 χ A₀) (ht : MapsTo χ A₀ T₀)
    (hr : ∀ z ∈ A₀, ∀ s ∈ T₀, H (z.1, s) = e (z.1.1, z.2) ↔ s = χ z)
    (hz : z₀ ∈ A₀) :
    λ₀ * deriv (fun t ↦ χ ((y, t), v)) R = -π₀ ∧
    λ₀ * deriv (fun t ↦ χ ((y, R), t)) v = deriv (fun t ↦ e (y, t)) v ∧
    gradient (fun x ↦ H ((x, R), s₀)) y =
      gradient (fun x ↦ e (x, v)) y - λ₀ • gradient D₀ y := by
  have hd := (hH.contDiffAt ((hP.prod isOpen_Ioo).mem_nhds
    (show ((y, R), s₀) ∈ P ×ˢ T₀ from ⟨hz.1, ht hz⟩))).differentiableAt (by norm_num)
  have he' := ((he.mono hs).contDiffAt (hD.mem_nhds
    (show (y, v) ∈ D from hz.2.1))).differentiableAt (by norm_num)
  have hc' := (hc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have h := root_chain hd he' hc' ((ho.eventually_mem hz).mono fun w hw ↦
    (hr w hw _ (ht hw)).mpr rfl)
  obtain ⟨h₁, h₂, h₃⟩ := three_partials hc'
  obtain ⟨g₁, g₂, _⟩ := three_partials hd
  refine ⟨?_, ?_, ?_⟩
  · have hh := h 0 1 0
    rw [g₂, h₂, show ((0 : Point m), (0 : ℝ)) = 0 from rfl, map_zero] at hh
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh)
  · have hh := h 0 0 1
    change fderiv ℝ H ((y, R), s₀) 0 + λ₀ * fderiv ℝ χ z₀ (0, 1) =
      fderiv ℝ e (y, v) (0, 1) at hh
    rwa [map_zero, zero_add, h₃, vertical he'] at hh
  · apply ext_inner_right ℝ
    intro b
    rw [inner_sub_left, real_inner_smul_left, inner_gradient_left,
      inner_gradient_left, inner_gradient_left]
    have hh := h b 0 0
    rw [g₁, h₁, at_fixed he'] at hh
    exact eq_sub_of_add_eq hh

#print axioms root_partials

end DefinableGradient.Return.Central
