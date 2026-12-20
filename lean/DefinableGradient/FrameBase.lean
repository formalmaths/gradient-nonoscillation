module

public import DefinableGradient.FrameSmooth
public import DefinableGradient.BlockUniform
public import DefinableGradient.GraphWall
public import DefinableGradient.PointReference
public import DefinableGradient.LocalEnd
import Mathlib.Tactic.Linarith

/-! # Restricting the metric and the position to a late smooth open set -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}
    (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)

namespace FrameData
open FrameSmooth
include f

theorem position_zero : P 0 = 0 := by
  rw [f.graph, f.zero]
  exact (norm_eq_zero.mp (by
    rw [← sq_eq_zero_iff, Fourth.norm_cat, norm_zero, norm_zero]
    ring))

theorem position_lip : ∃ K, LipschitzWith K P := by
  obtain ⟨K,hK⟩ := LowerGraph.graph_lip f.lipschitz
  exact ⟨K, by rwa [show P = fun u ↦ concatenate u (h u) from funext f.graph]⟩

/-- Lemma 2.46 (nri:s2:frame), the derivative consequence of eq:chart:restriction.
The comparison at distinct points suffices for the Fréchet derivative. -/
theorem restricted_derivative (K : ℝ) (hK : 1 ≤ K) (hL : L ≤ K)
    (hP : ∀ u v, ‖P u - P v‖ ≤ K * ‖u - v‖)
    {W : Set (Point m)} (hs : W ⊆ 𝓤) (ho : IsOpen W) (u : Point m) (hu : u ∈ W)
    (hne : u ≠ 0) :
    ‖fderiv ℝ (M ∘ P) u‖ ≤ K ^ 2 * ‖u‖ ^ ((β : ℝ) - 1) := by
  have hk := zero_lt_one.trans_le hK
  have hsmall : ∀ᶠ v in 𝓝 u, 2 * K * ‖u - v‖ < ‖u‖ :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id).norm).eventually_lt
      continuousAt_const (by simpa using norm_pos_iff.mpr hne)
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [ho.mem_nhds hu,hsmall] with v hv hle
  by_cases he : u = v
  · simp [he]
  have hn := norm_sub_pos_iff.mpr he
  obtain ⟨h₁,h₂⟩ := frame_restriction f K hK hL u v (hs hu) (hs hv) (hP u v)
    (by positivity) hle.le
  rw [Function.comp_apply, Function.comp_apply, norm_sub_rev, norm_sub_rev v u,
    ← f.pullback u (hs hu), ← f.pullback v (hs hv)]
  exact h₁.trans h₂

/-- Lemma 2.46 (nri:s2:frame). Smoothness of the position and of the
metric along the position follows on a common late subset of the ball. -/
theorem smooth_base (hm : 0 < m) (j : ℕ+) (r : ℝ) (hr : 0 < r)
    (hs : Metric.ball (0 : Point m) r ⊆ 𝓤) :
    ∃ W ⊆ Metric.ball (0 : Point m) r, IsOpen W ∧ 𝓢.DefSet W ∧
      J ∩ b ⁻¹' W ∈ 𝓓 ∧ 0 ∉ W ∧ 𝓢.DefMap W P ∧ 𝓢.DefMap W (flatten ∘ M₀) ∧
      ContDiffOn ℝ (j.val + 1 : ℕ) P W ∧ ContDiffOn ℝ j.val (M ∘ P) W := by
  let R := Metric.ball (0 : Point m) r
  have hd := Nat.add_pos_right m k.pos
  have hr' : 𝓢.DefSet R := 𝓢.defBall (n := ⟨m,hm⟩) 0 hr
  have hP := RankAux.position_def (RankAux.restrict_def hr' f.definableH) f.graph
  have hM : 𝓢.DefMap R (flatten ∘ (M ∘ P)) := by
    apply RankAux.compose_def hd hP (F := flatten ∘ M) f.definable
    exact fun u hu ↦ by have := hs hu; rwa [f.base] at this
  obtain ⟨X,hX,hpc⟩ := smooth hm hd Metric.isOpen_ball hr' hP (j.val + 1)
  obtain ⟨Y,hY,hmc⟩ := smooth_matrix hm hd hd Metric.isOpen_ball hr' hM j.val
  have hg := hX.inter hY
  have hR : J ∩ b ⁻¹' R ∈ 𝓓 := by
    apply f.time.upward (f.vanishing r hr) _ inter_subset_left
    exact fun t h ↦ ⟨h.1,Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt h.2)⟩
  have hlate := visits f.time f.complete hr' hR hg
  let W : Set (Point m) := (X ∩ Y) \ {0}
  have hw : 𝓢.DefSet W := 𝓢.difference hg.defSet (𝓢.defSet_origin m)
  have hwr : W ⊆ R := sdiff_subset.trans hg.sub
  have hl : J ∩ b ⁻¹' W ∈ 𝓓 := by
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    have h0 := (f.complete _ (𝓢.defSet_origin m)).2
      (Boundary.small_of_interior _ (interior_singleton _))
    refine f.time.upward (f.time.inter hlate h0) ?_ inter_subset_left
    rintro t ⟨⟨hj,hxy⟩,_,hn⟩
    exact ⟨hj,hxy,fun he ↦ hn ⟨hj,he⟩⟩
  have hmw := 𝓢.defMap_subset hm (Nat.mul_pos hd hd) hM hw hwr
  have he : EqOn (flatten ∘ M₀) (flatten ∘ (M ∘ P)) W :=
    fun u hu ↦ congrArg flatten (f.pullback u (hs (hwr hu)))
  have hmw' : 𝓢.DefMap W (flatten ∘ M₀) := by
    unfold OMinimal.DefMap at *
    rwa [Set.EqOn.image_eq (show EqOn (fun u ↦ concatenate u ((flatten ∘ M₀) u))
        (fun u ↦ concatenate u ((flatten ∘ (M ∘ P)) u)) W from
      fun u hu ↦ congrArg (concatenate u) (he hu))]
  exact ⟨W,hwr,hg.op.sdiff isClosed_singleton,hw,hl,fun h ↦ h.2 rfl,
    𝓢.defMap_subset hm hd hP hw hwr,hmw',hpc.mono (sdiff_subset.trans inter_subset_left),
    hmc.mono (sdiff_subset.trans inter_subset_right)⟩

#print axioms position_zero
#print axioms position_lip
#print axioms restricted_derivative
#print axioms smooth_base
end FrameData

end DefinableGradient.NormalChart
