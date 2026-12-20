module

public import DefinableGradient.GraphCoordinates
public import DefinableGradient.GraphDirection

/-! # Graphs below the reference dimension -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Formula Minimum OMinimal Time
namespace LowerGraph
variable {S : OMinimal} {j k d : ℕ} {m q : ℕ+}

/-- Lemma 2.43 (lem:graph-lower), with the last dimension q named separately
to transport the coordinate decomposition without truncated subtraction. -/
theorem lower (hj : j < m.val) (hd : d = j + q.val) (R : Point d ≃ₗᵢ[ℝ] Point d)
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} (ht : IsTimeFilter J 𝓓)
    {E : Set (Point m)} {γ : Point m → Point d} (hg : S.DefMap E γ) (hi : InjOn γ E)
    (hl : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ E, ∀ b ∈ E, dist a b ≤ C * dist (γ a) (γ b))
    {x : ℝ → Point d} {Q : ℝ → Point m} (hq : MapsTo Q J E)
    (hc : CompleteOpenType S J 𝓓 J Q)
    (hcl : Clearance S 𝓓 J Q (fun t ↦ ‖x t - γ (Q t)‖))
    {h : Point j → Point q} (hh : S.DefMap univ h) (hlip : ∃ C, LipschitzWith C h)
    {Z : Point d → Point q} (hz : ∀ x u v, SplitCoords (R x) u v → Z x = v - h u) :
    HasLimitingDirection 𝓓 J (Z ∘ x) := by
  subst d
  have hd' := Nat.add_pos_right j q.pos
  obtain ⟨T, hT, ⟨K, hk⟩, hleft⟩ :=
    retraction hd' ((ht.nonempty.image Q).mono hq.image_subset) hg hi hl
  have hwall := wall hj R hh hlip hT hk
  have hZ := displacement_def R hh hz
  have hw := compose hd' hg hZ
  obtain ⟨L, hL⟩ := hlip
  let C := max (K : ℝ) (1 + L)
  have hC : 1 ≤ C := le_max_of_le_right (le_add_of_nonneg_right L.coe_nonneg)
  refine graph_direction ht hq hc hwall hw hcl hC ?_ ?_
  · intro u hu
    have hdist := graph_distance R hk hz (γ u)
    rw [hleft _ hu] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro t _
    exact (displacement_lip R hL hz (x t) (γ (Q t))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end LowerGraph

/-- Lemma 2.43 (lem:graph-lower). The dimension inequality for the wall
is obtained by Hausdorff dimension of a Lipschitz image. -/
theorem graph_lower : GraphLowerStatement := by
  intro S d m j R hj hmd J 𝓓 ht E _ γ hg hi hl x Q hq hc hcl h hh hlip Z hz
  have hjd : j < d.val := hj.trans_le hmd
  let q : ℕ+ := ⟨d.val - j, Nat.sub_pos_of_lt hjd⟩
  exact LowerGraph.lower (q := q) hj (Nat.add_sub_of_le hjd.le).symm R ht hg hi hl hq hc hcl
    hh hlip hz

#print axioms LowerGraph.lower
#print axioms graph_lower
end DefinableGradient
