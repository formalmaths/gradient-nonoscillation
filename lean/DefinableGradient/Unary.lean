module

public import DefinableGradient.EuclideanEnd
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiation of limits and the unary case

`FiberDifferentiation` proves the differentiation principle. Its unary application uses only that
principle together with the five o-minimal structure conditions.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DefinableGradient

/-- Lemma 2.53 (nri:s2:diff). The base and the final scalar coordinate are
concatenated. Each vertical limit is taken in its own fiber. -/
def DifferentiationStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (k : ℕ+) (U : Set (Point m)), IsOpen U → S.DefSet U →
  ∀ D : Set (Point (m + 1)),
  D ⊆ image2 concatenate U (singletonCoord '' Ioi 0) → S.DefSet D →
  ∀ (f : Point (m + 1) → Point k) (h : Point m → Point k), S.DefMap D f → S.DefMap U h →
  ∀ r : Point m → Set ℝ, (∀ z ∈ U, r z ⊆ Ioi 0 ∧
    r z = {s ∈ Ioi 0 | concatenate z (singletonCoord s) ∈ D}) →
  (∀ z ∈ U, (0 : ℝ) ∈ closure (r z) ∧
    Tendsto (fun s ↦ f (concatenate z (singletonCoord s))) (𝓝[r z] 0) (𝓝 (h z))) →
  ∃ V ⊆ U, IsOpen V ∧ S.DefSet V ∧ ∃ O ⊆ D, IsOpen O ∧ S.DefSet O ∧
    dimension (U \ V) < (m : EReal) ∧ ContDiffOn ℝ 1 h V ∧ ContDiffOn ℝ 1 f O ∧
    ∀ z ∈ V, ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ Ioo 0 δ, concatenate z (singletonCoord s) ∈ O) ∧
      Tendsto (fun s : ℝ ↦
          ‖fderiv ℝ (fun y ↦ f (concatenate y (singletonCoord s))) z - fderiv ℝ h z‖ +
          s * ‖deriv (fun t ↦ f (concatenate z (singletonCoord t))) s‖) (𝓝[>] 0) (𝓝 0)

/-- Lemma 2.54 (nri:s2:unary). The exact, unconditional statement. -/
def UnaryStatement : Prop :=
  ∀ (S : OMinimal) (k : ℕ+) (a : ℝ), 0 < a →
  ∀ u : ℝ → Point k, Bornology.IsBounded (u '' Ioo 0 a) →
  S.DefMap (singletonCoord '' Ioo 0 a) (fun z ↦ u (z 0)) →
  ∀ v : ℝ → Point k, (∀ s ∈ Ioo 0 a, v s = s • u s) →
  ∃ b ∈ Ioo 0 a, ∃ z : Point k, ContDiffOn ℝ 1 u (Ioo 0 b) ∧
    Tendsto (fun s : ℝ ↦ ‖u s - z‖ + s * ‖deriv u s‖ + ‖deriv v s - z‖) (𝓝[>] 0) (𝓝 0)

namespace Unary

/-- Lemma 2.54 (nri:s2:unary), a direct substitute for the use of monotonicity.
Cofinality of a finite union of convex subsets at zero forces a right interval. -/
theorem right_interval {A : Set ℝ} (ha : FiniteConvexUnion A)
    (hf : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ A) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ A := by
  obtain ⟨P, hp, hc, rfl⟩ := ha
  let _ := hp.fintype
  have he : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ C : P, t ∈ C.val := by
    apply hf.mono
    intro t ht
    obtain ⟨C, hC, ht⟩ := ht
    exact ⟨⟨C, hC⟩, ht⟩
  obtain ⟨C, hC⟩ := frequently_exists.mp he
  obtain ⟨b, hb, hb'⟩ := (hC.and_eventually self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT (show 0 < b from hb')] with t ht
  obtain ⟨u, hu, hu'⟩ := (hC.and_eventually (Ioo_mem_nhdsGT ht.1)).exists
  exact ⟨C.val, C.property, (hc C.val C.property).ordConnected.out hu hb
    ⟨hu'.2.le, ht.2.le⟩⟩

/-- Lemma 2.54 (nri:s2:unary), existence of the limit from boundedness,
compactness and definability of the inverse images of open balls. -/
theorem bounded_limit (S : OMinimal) {k : ℕ+} {a : ℝ} (ha : 0 < a) (u : ℝ → Point k)
    (hb : Bornology.IsBounded (u '' Ioo 0 a))
    (hu : S.DefMap (singletonCoord '' Ioo 0 a) (fun z ↦ u (z 0))) :
    ∃ z, Tendsto u (𝓝[>] 0) (𝓝 z) := by
  have hfreq : ∃ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ closure (u '' Ioo 0 a) := by
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT ha] with s hs
    exact subset_closure (mem_image_of_mem u hs)
  obtain ⟨z, _, hz⟩ := hb.isCompact_closure.exists_mapClusterPt_of_frequently hfreq
  refine ⟨z, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hd := S.defSet_ball_preimage hu z ε hε
  have hset := S.line ((S.defSet_pos one_pos _).mp hd)
  have hf : ∃ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Metric.ball z ε :=
    hz.frequently (Metric.ball_mem_nhds z hε)
  have h := right_interval hset ((hf.and_eventually (Ioo_mem_nhdsGT ha)).mono
    (fun t ht ↦ ⟨mem_image_of_mem _ ht.2, ht.1⟩))
  exact h.mono fun t ht ↦ ht.2

/-- Lemma 2.54 (nri:s2:unary). Appending coordinates to the point. -/
theorem append_point {k : ℕ} (x : Point 0) (w : Point k) :
    HEq (concatenate x w) w := by
  have h : 0 + k = k := zero_add k
  have h' : ∀ (m : ℕ) (he : 0 + k = m) (z : Point m),
      (∀ (i : Fin (0 + k)) (j : Fin m), i.val = j.val → concatenate x w i = z j) →
      HEq (concatenate x w) z := by
    rintro _ rfl z hz
    exact heq_of_eq (by ext i; exact hz i i rfl)
  apply h' _ h
  intro i j hij
  have he : i = j.natAdd 0 := Fin.ext (by simpa using hij)
  rw [he]
  exact Fin.append_right x.ofLp w.ofLp j

/-- Lemma 2.54 (nri:s2:unary). The graph of the constant map over the point
is a singleton in the concatenated coordinates. -/
theorem point_constant (S : OMinimal) {k : ℕ+} (z : Point k) :
    S.DefMap (univ : Set (Point 0)) (fun _ ↦ z) := by
  have h : (fun x : Point 0 ↦ concatenate x z) '' univ = {concatenate 0 z} := by
    ext w
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [Subsingleton.elim x 0]
      exact mem_singleton _
    · rintro rfl
      exact ⟨0, trivial, rfl⟩
  unfold OMinimal.DefMap
  rw [h]
  exact S.defSingleton (n := ⟨0 + k.val, by simp⟩) _

/-- Lemma 2.54 (nri:s2:unary), use Lemma 2.53 with zero base dimension. -/
theorem at_point (hd : DifferentiationStatement) (S : OMinimal) {k : ℕ+} {a : ℝ}
    (ha : 0 < a) (u : ℝ → Point k)
    (hu : S.DefMap (singletonCoord '' Ioo 0 a) (fun z ↦ u (z 0)))
    {z : Point k} (hz : Tendsto u (𝓝[>] 0) (𝓝 z)) :
    ∃ b ∈ Ioo 0 a, ContDiffOn ℝ 1 u (Ioo 0 b) ∧
      Tendsto (fun s ↦ s * ‖deriv u s‖) (𝓝[>] 0) (𝓝 0) := by
  let D := singletonCoord '' Ioo 0 a
  have cat (x : Point 0) (s : ℝ) : concatenate x (singletonCoord s) = singletonCoord s :=
    eq_of_heq (append_point x _)
  have hD : D ⊆ image2 concatenate (univ : Set (Point 0)) (singletonCoord '' Ioi 0) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_image2.mpr ⟨0, trivial, _, mem_image_of_mem _ hs.1, cat 0 s⟩
  have hr (x : Point 0) (_ : x ∈ univ) : Ioo 0 a ⊆ Ioi 0 ∧
      Ioo 0 a = {s ∈ Ioi 0 | concatenate x (singletonCoord s) ∈ D} := by
    refine ⟨Ioo_subset_Ioi_self, ?_⟩
    ext s
    simp only [cat, mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h.1, mem_image_of_mem _ h⟩, ?_⟩
    rintro ⟨_, t, ht, he⟩
    have hh : t = s := congrArg (fun x : Point 1 ↦ x 0) he
    exact hh ▸ ht
  have ht (x : Point 0) (_ : x ∈ univ) :
      (0 : ℝ) ∈ closure (Ioo 0 a) ∧ Tendsto (fun s ↦ u (concatenate x (singletonCoord s) 0))
        (𝓝[Ioo 0 a] 0) (𝓝 z) := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_Ioo_eq_nhdsGT ha]
    simp only [cat]
    exact ⟨inferInstance, hz⟩
  obtain ⟨V, _, _, _, O, _, _, _, hdim, _, hf, hder⟩ :=
    hd S 0 k univ isOpen_univ (S.all_zero _) D hD (S.domain hu) _ _ hu
      (point_constant S z) (fun _ ↦ Ioo 0 a) hr ht
  have hv : (0 : Point 0) ∈ V := by
    by_contra h
    have he : univ \ V = (univ : Set (Point 0)) := by
      ext x
      rw [Subsingleton.elim x 0]
      simp [h]
    rw [he, dimension_point, Nat.cast_zero] at hdim
    exact lt_irrefl _ hdim
  obtain ⟨δ, hδ, hO, hlim⟩ := hder _ hv
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min ha hδ)
  refine ⟨b, ⟨hb, (lt_min_iff.mp hb').1⟩, ?_, ?_⟩
  · have hs : ContDiff ℝ 1 singletonCoord := contDiff_euclidean.mpr fun _ ↦ contDiff_id
    have hm : MapsTo singletonCoord (Ioo 0 b) O := by
      intro s hs'
      rw [← cat 0]
      exact hO _ ⟨hs'.1, hs'.2.trans (lt_min_iff.mp hb').2⟩
    exact hf.comp hs.contDiffOn hm
  · simp only [cat] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (le_of_lt hs) (norm_nonneg _)
    · exact Eventually.of_forall fun s ↦ le_add_of_nonneg_left (norm_nonneg _)

/-- Lemma 2.54 (nri:s2:unary), final product rule and limiting estimate. -/
theorem product_limit {k : ℕ+} {u v : ℝ → Point k} {a b : ℝ} {z : Point k}
    (hv : ∀ s ∈ Ioo 0 a, v s = s • u s) (hba : b ∈ Ioo 0 a)
    (hreg : ContDiffOn ℝ 1 u (Ioo 0 b)) (hz : Tendsto u (𝓝[>] 0) (𝓝 z))
    (hsmall : Tendsto (fun s ↦ s * ‖deriv u s‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ ‖u s - z‖ + s * ‖deriv u s‖ + ‖deriv v s - z‖) (𝓝[>] 0) (𝓝 0) := by
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mp hz
  have hsum : Tendsto (fun s ↦ ‖u s - z‖ + s * ‖deriv u s‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using hzero.add hsmall
  have hvlim : Tendsto (fun s ↦ ‖deriv v s - z‖) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT hba.1] with s hs
    have hsa : s ∈ Ioo 0 a := ⟨hs.1, hs.2.trans hba.2⟩
    have du := (hreg.differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hv' : HasDerivAt v (s • deriv u s + (1 : ℝ) • u s) s := by
      apply ((hasDerivAt_id s).smul du.hasDerivAt).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hsa] with t ht using hv t ht
    rw [hv'.deriv, one_smul, add_sub_assoc, add_comm (s • deriv u s)]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
  simpa using hsum.add hvlim

/-- Lemma 2.54 (nri:s2:unary), the paper's reduction to Lemma 2.53. -/
theorem unary_of_differentiation : DifferentiationStatement → UnaryStatement := by
  intro hd S k a ha u hb hu v hv
  obtain ⟨z, hz⟩ := bounded_limit S ha u hb hu
  obtain ⟨b, hba, hreg, hsmall⟩ := at_point hd S ha u hu hz
  exact ⟨b, hba, z, hreg, product_limit hv hba hreg hz hsmall⟩

#print axioms product_limit
#print axioms right_interval
#print axioms bounded_limit
#print axioms append_point
#print axioms point_constant
#print axioms at_point
#print axioms unary_of_differentiation

end Unary
end DefinableGradient
