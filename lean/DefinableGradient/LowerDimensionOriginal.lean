module

public import DefinableGradient.LowerDimensionWall

/-! # The original dimension and wall argument for graphs below the reference dimension -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Formula Minimum OMinimal Time

/-- Lemma 2.43 (lem:graph-lower), original proof with the positive normal
dimension given its own index. -/
theorem LowerGraph.lower_original {S : OMinimal} {j d : ℕ} {m q : ℕ+}
    (hj : j < m.val) (hd : d = j + q.val) (R : Point d ≃ₗᵢ[ℝ] Point d)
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
  let G := R.symm '' ((fun u ↦ concatenate u (h u)) '' univ)
  obtain ⟨T,hT,⟨L,hL⟩,hleft⟩ :=
    retraction hd' ((ht.nonempty.image Q).mono hq.image_subset) hg hi hl
  let H := closure (T '' G)
  obtain ⟨C,hC⟩ := hlip
  let K := max (L : ℝ) (1 + C)
  have hK : 1 ≤ K := le_max_of_le_right (le_add_of_nonneg_right C.coe_nonneg)
  have hTlip (z z') : dist (T z) (T z') ≤ K * dist z z' :=
    (hL.dist_le_mul z z').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hZlip (z z') : ‖Z z - Z z'‖ ≤ K * ‖z - z'‖ :=
    (displacement_lip R hC hz z z').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨_,_,_,_,hwall⟩ := wall_dimensions R hj hh ⟨C,hC⟩ hT hL
  have hdist (u) (hu : u ∈ E) : Metric.infDist u H ≤ K * ‖Z (γ u)‖ := by
    obtain ⟨h₁,h₂⟩ := wall_distances R hz hK hTlip (γ u)
    rw [hleft u hu] at h₂
    exact (inv_mul_le_iff₀ (zero_lt_one.trans_le hK)).mp (h₂.trans h₁)
  have hZ := displacement_def R hh hz
  have hw := compose hd' hg hZ
  exact graph_direction ht hq hc (show IsWall S H from hwall) hw hcl hK hdist
    (fun t _ ↦ hZlip (x t) (γ (Q t)))

/-- Lemma 2.43 (lem:graph-lower), original proof. The wall dimension is
computed with definable graph, image, rotation and closure results. -/
theorem graph_lower_original : GraphLowerStatement := by
  intro S d m j R hj hmd J 𝓓 ht E _ γ hg hi hl x Q hq hc hcl h hh hlip Z hz
  have hjd : j < d.val := hj.trans_le hmd
  let q : ℕ+ := ⟨d.val - j,Nat.sub_pos_of_lt hjd⟩
  exact LowerGraph.lower_original (q := q) hj (Nat.add_sub_of_le hjd.le).symm R ht hg hi hl
    hq hc hcl hh hlip hz

#print axioms LowerGraph.lower_original
#print axioms graph_lower_original
end DefinableGradient
