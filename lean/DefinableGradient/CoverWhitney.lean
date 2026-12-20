module

public import DefinableGradient.CoverLocal
public import DefinableGradient.FourthCoordinate
import Mathlib.Tactic.Positivity

/-! # A uniform estimate for scalar functions on a graph -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {m : ℕ} {E : Set (Point m)} {f : Point m → ℝ} {K : ℝ}

/-- Lemma 2.37 (pre:cover), use bounded derivatives on a possibly thin base.
An arbitrary bounded representative of the relative differential suffices. -/
theorem derivative_local (hd : ∀ x ∈ E, ∃ D : Point m →L[ℝ] ℝ,
    HasFDerivWithinAt f D E x ∧ ‖D‖ ≤ K) : LocalBound E f (1 + K) := by
  intro x hx
  obtain ⟨D,hD,hn⟩ := hd x hx
  filter_upwards [hD.isLittleO.def zero_lt_one] with y hy
  rw [← Real.norm_eq_abs, add_mul]
  exact (norm_le_norm_sub_add (f y - f x) (D (y - x))).trans
    (add_le_add hy ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))))

/-- Lemma 2.37 (pre:cover). The scalar graph embedding preserves an upper
Lipschitz bound after increasing the constant by one. -/
theorem graph_pair {x y : Point m} {u v : ℝ} (h : |u - v| ≤ K * ‖x - y‖) :
    ‖concatenate x (singletonCoord u) - concatenate y (singletonCoord v)‖ ≤
      (1 + K) * ‖x - y‖ := by
  rw [Fourth.cat_sub, add_mul, one_mul]
  have he : ‖singletonCoord u - singletonCoord v‖ = |u - v| := by
    rw [← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    rfl
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Fourth.norm_cat, add_sq]
  linarith [mul_nonneg (norm_nonneg (x - y))
    (norm_nonneg (singletonCoord u - singletonCoord v))]

/-- Lemma 2.37 (pre:cover), graph step of an alternative to the use of
Kurdyka–Parusiński Lemma 1.1. Pull a scalar test back along the graph. -/
theorem whitney_graph (hw : Whitney E) (hk : 0 ≤ K) (hf : LocalBound E f K) :
    Whitney ((fun x ↦ concatenate x (singletonCoord (f x))) '' E) := by
  let φ := fun x ↦ concatenate x (singletonCoord (f x))
  obtain ⟨C,hC,hc⟩ := hw K hk
  have hφ : LipschitzOnWith ⟨1 + C, by positivity⟩ φ E := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact graph_pair (hc f hf x hx y hy)
  intro L hL
  obtain ⟨B,hB,hb⟩ := hw (L * (1 + C)) (by positivity)
  refine ⟨B,hB,?_⟩
  intro g hg
  have hd : LocalBound E (g ∘ φ) (L * (1 + C)) := by
    intro x hx
    have ht := (hφ.continuousOn x hx).tendsto_nhdsWithin (mapsTo_image φ E)
    filter_upwards [ht.eventually (hg (φ x) (mem_image_of_mem φ hx)), self_mem_nhdsWithin]
      with y hy hye
    rw [mul_assoc]
    exact hy.trans (mul_le_mul_of_nonneg_left (graph_pair (hc f hf y hye x hx)) hL)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [Fourth.cat_sub]
  exact (hb _ hd x hx y hy).trans (mul_le_mul_of_nonneg_left (Fourth.norm_first _ _) hB)

#print axioms derivative_local
#print axioms graph_pair
#print axioms whitney_graph

end DefinableGradient.Cover
