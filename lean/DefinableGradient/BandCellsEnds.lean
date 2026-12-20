module

public import DefinableGradient.BandCellsDerivative
public import DefinableGradient.UnaryCoords
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Monotonicity and the two endpoint limits -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), the mean
value theorem gives monotonicity in the indicated direction. Boundedness
gives finite limits at both ends of the open interval. -/
theorem scalar_ends {a c e : ℝ} {g : ℝ → ℝ} (ha : a < c)
    (he : IsSign e) (hb : ∃ M, ∀ x ∈ Ioo a c, |g x| ≤ M)
    (hd : ∀ x ∈ Ioo a c, DifferentiableAt ℝ g x)
    (hs : ∀ x ∈ Ioo a c, e * deriv g x = |deriv g x|) :
    ∃ l h, Tendsto g (𝓝[>] a) (𝓝 l) ∧ Tendsto g (𝓝[<] c) (𝓝 h) := by
  obtain ⟨M,hM⟩ := hb
  have h₁ : BddBelow (g '' Ioo a c) := ⟨-M,by
    rintro _ ⟨x,hx,rfl⟩
    exact (abs_le.mp (hM x hx)).1⟩
  have h₂ : BddAbove (g '' Ioo a c) := ⟨M,by
    rintro _ ⟨x,hx,rfl⟩
    exact (abs_le.mp (hM x hx)).2⟩
  have hD : DifferentiableOn ℝ g (Ioo a c) :=
    fun x hx ↦ (hd x hx).differentiableWithinAt
  have hn := nonempty_Ioo.mpr ha
  rcases he with rfl | rfl
  · have h : AntitoneOn g (Ioo a c) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hD.continuousOn (hD.mono interior_subset)
      intro x hx
      linarith only [hs x (interior_subset hx),abs_nonneg (deriv g x)]
    exact ⟨_,_,h.tendsto_nhdsWithin_Ioo_right hn h₂,h.tendsto_nhdsWithin_Ioo_left hn h₁⟩
  · have h : MonotoneOn g (Ioo a c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hD.continuousOn (hD.mono interior_subset)
      intro x hx
      linarith only [hs x (interior_subset hx),abs_nonneg (deriv g x)]
    exact ⟨_,_,h.tendsto_nhdsWithin_Ioo_right hn h₁,h.tendsto_nhdsWithin_Ioo_left hn h₂⟩

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments, eq:parameter-slice),
assemble the limits and the signed derivative in the original Euclidean coordinates. -/
theorem vector_ends {k : ℕ+} {a c : ℝ} {e : Point k} {g : ℝ → Point k} (ha : a < c)
    (he : ∀ i, IsSign (e i)) (hb : Bornology.IsBounded (g '' Ioo a c))
    (hd : ∀ x ∈ Ioo a c, DifferentiableAt ℝ g x)
    (hs : ∀ x ∈ Ioo a c, ∀ i, e i * deriv (fun t ↦ g t i) x = |deriv (fun t ↦ g t i) x|) :
    ∃ l h : Point k, Tendsto (fun x ↦ ‖g x - l‖) (𝓝[>] a) (𝓝 0) ∧
      Tendsto (fun x ↦ ‖g x - h‖) (𝓝[<] c) (𝓝 0) ∧
      ∀ x ∈ Ioo a c, ⟪e,deriv g x⟫ = ∑ i, |deriv (fun t ↦ g t i) x| := by
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  have hi (i : Fin k) := scalar_ends (g := fun t ↦ g t i) ha (he i) ⟨M,fun t ht ↦ by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (hM _ (mem_image_of_mem _ ht))⟩
    (fun t ht ↦ ((PiLp.proj 2 (fun _ : Fin k ↦ ℝ) i).differentiableAt.comp t (hd t ht)))
    (fun t ht ↦ hs t ht i)
  choose l h hl hh using hi
  refine ⟨WithLp.toLp 2 l,WithLp.toLp 2 h,
    tendsto_iff_norm_sub_tendsto_zero.mp (Unary.tendsto_coords hl),
    tendsto_iff_norm_sub_tendsto_zero.mp (Unary.tendsto_coords hh),?_⟩
  intro x hx
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply,← Unary.deriv_coords g (hd x hx)]
  exact hs x hx i

#print axioms scalar_ends
#print axioms vector_ends

end DefinableGradient.Levels.BandCells
