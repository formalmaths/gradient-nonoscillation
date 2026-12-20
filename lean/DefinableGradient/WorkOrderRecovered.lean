module

public import DefinableGradient.WorkOrderRetained

/-! # The integrated cost from the clipped derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m r : ℕ} {V : Set (Point m)} {f : Fin r → Point m × ℝ → ℝ}
    {s t δ M : ℝ} {z : ℝ → Point m} {ξ : Fin r → ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-integrand and
eq:work-recovered). Sum the two derivative contributions on the
retained set, integrate and let δ decrease to zero. -/
theorem recovered {S : OMinimal} {R B L : ℝ} {T : Set ℝ} {u g : ℝ → ℝ}
    (hst : s < t) (hM : 1 ≤ M) (hR : 1 ≤ R) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (ho : IsOpen V) (hf : ∀ i, Density S V M (f i))
    (hz : ContDiffOn ℝ 1 z (Icc s t)) (hy : MapsTo z (Icc s t) V)
    (hu : IntervalIntegrable u volume s t) (hg : IntervalIntegrable g volume s t)
    (hg' : ∀ x, 0 ≤ g x)
    (hξ : ∀ i, ContinuousOn (ξ i) (Icc s t) ∧ MapsTo (ξ i) (Icc s t) (Icc 0 1) ∧
      ∀ x ∈ Icc s t, ξ i x ∈ Ioo 0 1 → ContDiffWithinAt ℝ 1 (ξ i) (Icc s t) x)
    (hT : MeasurableSet T)
    (hc : ∀ x ∈ Ioo s t, (∃ i, ξ i x ∈ Ioo 0 1) ∨ x ∈ T)
    (hone : ∀ x ∈ Ioo s t, ∀ i j, ξ i x ∈ Ioo 0 1 → ξ j x ∈ Ioo 0 1 → i = j)
    (hdis : ∀ x ∈ Ioo s t, ∀ i, ξ i x ∈ Ioo 0 1 → x ∉ T)
    (hh : ∀ x ∈ Ioo s t, (∀ i, IntervalIntegrable
      (fun v ↦ |fderiv ℝ (fun a ↦ f i (a, v)) (z x) (deriv z x)|) volume 0 1) ∧
      (∑ i, ∫ v in (0 : ℝ)..1, |fderiv ℝ (fun a ↦ f i (a, v)) (z x) (deriv z x)|) ≤ g x)
    (ha : ∀ x ∈ Ioo s t, ∀ i, ξ i x ∈ Ioo 0 1 →
      f i (z x, ξ i x) * deriv (ξ i) x ≤ -u x / 16 + (R + 1 + L) * g x)
    (ht : ∀ᵐ x : ℝ, x ∈ Ioo s t → x ∈ T → u x ≤ (32 * (B + 1) / 7 + L) * g x) :
    (∑ i, primitive (f i) (z t) (ξ i t)) - (∑ i, primitive (f i) (z s) (ξ i s)) ≤
      -(1 / 16) * (∫ x in s..t, u x) + (R + 16 * (B + 1) + L + 3) * (∫ x in s..t, g x) := by
  refine recover_cost (A := retained s t ξ T)
    (w := fun x ↦ ∑ i, primitive (f i) (z x) (ξ i x)) (F := clipped f z ξ)
    (B := 2 * r * M) hst hu hg (fun δ _ ↦ retained_measurable hT (fun i ↦ (hξ i).1) δ)
    (eventually_retained hc) (fun _ hd _ hx ↦ clipped_error hd hM hf (hy hx)
      (fun i ↦ (hξ i).2.1 hx)) ?_
  intro δ hd
  obtain ⟨hLip,hder⟩ := clipped_derivative (ξ := ξ) ho hd (fun i ↦ (hf i).1) hz hy
    (fun i ↦ ⟨(hξ i).1,(hξ i).2.2⟩)
  refine ⟨hLip,?_⟩
  filter_upwards [ht,hder] with x htx hdx hx
  rw [hdx hx]
  have hi := (horizontal_sum hd (hh x hx).1 (fun i ↦ ξ i x)).trans (hh x hx).2
  have hb := boundary_terms (T := T) (ξ := ξ) (u := u) hd hx (hg' x) hR hB hL
    (fun i ↦ f i (z x,ξ i x) * deriv (ξ i) x)
    (hone x hx) (hdis x hx) (ha x hx) (htx hx)
  exact (add_le_add hi hb).trans_eq (by ring)

#print axioms recovered

end DefinableGradient.Levels.WorkOrder
