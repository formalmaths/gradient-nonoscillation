module

public import DefinableGradient.ProfileDefinitions
public import DefinableGradient.Direction

/-!
# The finite exceptional set argument

Parts of Lemma 3.35 (nri:r3:good). The geometric construction of the
refined reference is an explicit premise below.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Exceptional
open Blocks

variable {d k : ℕ+} {J L : Set ℝ} {𝓓 : Set (Set ℝ)} {S : OMinimal}
  {x : ℝ → Point d} {𝓐 : Set (Set (Point d))}

/-- Lemma 3.35, equation s3-exceptional. L contains the visits to the bounded
profile disk. The values of u are only tested on blocks contained in L. -/
def bad (J L : Set ℝ) (𝓓 : Set (Set ℝ)) (x : ℝ → Point d)
    (𝓐 : Set (Set (Point d))) (u : ℝ → Point k) (K : ℝ) : Set (Point k) :=
  {w ∈ Metric.closedBall 0 K | ∀ D ∈ 𝓓, ∀ l : ℕ+, ∀ ε : ℝ, 0 < ε →
    ∃ I, IsBlock J I ∧ I ⊆ L ∧ I ∉ PieceBlocks J x 𝓐 l ∧ I ⊆ D ∧
      sSup ((fun t ↦ ‖u t - w‖) '' I) < ε}

/-- Lemma 3.35, equation s3-secant. The positions approach p and the
unit secants approach e. -/
def Secants (A : Mat k) (Γ : Set (Point k)) (w : ℕ → Point k) (p e : Point k) : Prop :=
  let f := Matrix.toEuclideanLin A
  ‖e‖ = 1 ∧ (∀ i, w i ∈ Γ ∧ f (w i) ≠ p) ∧
    Tendsto (fun i ↦ f (w i)) atTop (𝓝 p) ∧
    Tendsto (fun i ↦ ‖f (w i) - p‖⁻¹ • (f (w i) - p)) atTop (𝓝 e)

/-- 3.35 (nri:r3:good).
Lemma 3.35, equation s3-secant. First choose distinct positions, then
pass to a convergent subsequence and use compactness of the unit sphere. -/
theorem secants_of_infinite {Γ : Set (Point k)} {K : ℝ} (A : Mat k) (hA : A.det ≠ 0)
    (hΓ : Γ ⊆ Metric.closedBall 0 K) (hi : Γ.Infinite) :
    ∃ w p e, Secants A Γ w p e := by
  let f := Matrix.toEuclideanLin A
  have hf : Function.Injective f := by
    intro a b h
    have he : A.mulVec a.ofLp = A.mulVec b.ofLp :=
      congrArg (fun y : Point k ↦ y.ofLp) h
    have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
    exact PiLp.ext (congrFun (Matrix.mulVec_injective_of_isUnit hunit he))
  let v := fun i ↦ (hi.natEmbedding Γ i).val
  have hv (i : ℕ) : v i ∈ Γ := (hi.natEmbedding Γ i).property
  have hinj : Function.Injective v :=
    fun _ _ he ↦ (hi.natEmbedding Γ).injective (Subtype.ext he)
  obtain ⟨p, _, φ, hφ, hp⟩ := ((isCompact_closedBall (0 : Point k) K).image
    f.continuous_of_finiteDimensional).tendsto_subseq
      (x := fun i ↦ f (v i)) (fun i ↦ mem_image_of_mem f (hΓ (hv i)))
  have hne : ∀ᶠ i in atTop, f (v (φ i)) ≠ p := by
    by_cases he : ∃ i, f (v (φ i)) = p
    · obtain ⟨j, hj⟩ := he
      exact (eventually_ne_atTop j).mono fun i hij heq ↦
        hij (hφ.injective (hinj (hf (heq.trans hj.symm))))
    · exact Eventually.of_forall (not_exists.mp he)
  obtain ⟨a, ha⟩ := eventually_atTop.mp hne
  let w := fun i ↦ v (φ (i + a))
  have hw (i : ℕ) : f (w i) ≠ p := ha _ (Nat.le_add_left a i)
  let z := fun i ↦ ‖f (w i) - p‖⁻¹ • (f (w i) - p)
  have hunit (i : ℕ) : z i ∈ Metric.sphere 0 1 := by
    have h0 := sub_ne_zero.mpr (hw i)
    rw [Metric.mem_sphere, dist_zero_right]
    simpa only [z, ← Time.unitMap_of_ne h0] using Time.norm_unitMap h0
  obtain ⟨e, he, ψ, hψ, hz⟩ := (isCompact_sphere _ _).tendsto_subseq hunit
  rw [Metric.mem_sphere, dist_zero_right] at he
  exact ⟨w ∘ ψ, p, e, he, fun i ↦ ⟨hv _, hw _⟩,
    (hp.comp (tendsto_add_atTop_nat a)).comp hψ.tendsto_atTop, hz⟩

#print axioms bad
#print axioms Secants
#print axioms secants_of_infinite

/-- Lemma 3.35, the geometric step needed between s3-secant and the
application of the induction hypothesis. The dimension d−j is m+1 in that
application. No claim of existence of this construction is made here. -/
def RefinedReference (S : OMinimal) (d j : ℕ+) (J L : Set ℝ)
    (𝓓 : Set (Set ℝ)) (x : ℝ → Point d) (𝓐 : Set (Set (Point d))) : Prop :=
  ∃ 𝓕 : Set (Set ℝ), 𝓓 ⊆ 𝓕 ∧
    (∃ E : Set (Point (d.val - j.val)), ∃ γ Q ξ,
      ReferenceData S (d := d) J x 𝓕 E γ Q ξ) ∧
    ∀ D ∈ 𝓕, ∀ l : ℕ+, ∃ I, IsBlock J I ∧ I ⊆ L ∧ I ∉ PieceBlocks J x 𝓐 l ∧ I ⊆ D

/-- Lemma 3.35 (nri:r3:good). The rank bound and
Corollary 2.23 contradict the existence of the refined reference. -/
theorem no_refined_reference {j : ℕ+} {hj : j ≤ d} {hne : J.Nonempty}
    {ho : IsOpen J} {hi : J.OrdConnected} (hrank : RankBound S d j J x hj hne ho hi)
    (hpart : 𝓐 ∈ Blocks.Part univ) (hfin : 𝓐.Finite) (hdef : ∀ A ∈ 𝓐, S.DefSet A) :
    ¬RefinedReference S d j J L 𝓓 x 𝓐 := by
  rintro ⟨𝓕, _, ⟨E, γ, Q, ξ, hdata⟩, hbad⟩
  have hno (A : Set (Point d)) (hA : A ∈ 𝓐) : ¬UnboundedAlternation J 𝓕 x A := by
    obtain ⟨D, hD, M, hM⟩ := hrank 𝓕 A (hdef _ hA) E γ Q ξ hdata
    intro halt
    obtain ⟨I, hb, hsub, hchain⟩ := halt D hD (M.val + 1) (Nat.succ_pos _)
    exact Nat.not_succ_le_self _ (hM ⟨_, Nat.succ_pos M.val⟩ I hb hsub hchain)
  obtain ⟨D, hD, l, hl⟩ := block_partition d J x 𝓕 hdata.time 𝓐 hpart hfin hno
  obtain ⟨I, hb, _, hfail, hsub⟩ := hbad D hD l
  obtain ⟨P, hp, hf, hc, hk⟩ := hl I hb hsub
  exact hfail ⟨hb, hsub.trans (hdata.time.domain hD), P, hp, hf, hc,
    fun K hK ↦ (hk _ hK).1, fun K hK ↦ (hk _ hK).2⟩

/-- Lemma 3.35(iii) (nri:r3:good), conditional on the existence of the
invertible limit and the geometric construction from a limiting secant.
The previous-rank index j is k−1. -/
theorem finite_exceptions_of_lift {j : ℕ+} {hj : j ≤ d} {hne : J.Nonempty}
    {ho : IsOpen J} {hi : J.OrdConnected} (hrank : RankBound S d j J x hj hne ho hi)
    (hpart : 𝓐 ∈ Blocks.Part univ) (hfin : 𝓐.Finite) (hdef : ∀ A ∈ 𝓐, S.DefSet A)
    (u : ℝ → Point k) (K : ℝ) (_hjk : j.val + 1 = k.val)
    (A : Mat k) (hA : A.det ≠ 0)
    (hlift : ∀ w p e, Secants A (bad J L 𝓓 x 𝓐 u K) w p e →
      RefinedReference S d j J L 𝓓 x 𝓐) :
    ∃ Γ ⊆ Metric.closedBall (0 : Point k) K, Γ.Finite ∧
      ∀ w ∈ Metric.closedBall (0 : Point k) K \ Γ, ∃ D ∈ 𝓓, ∃ l : ℕ+, ∃ ε : ℝ, 0 < ε ∧
      ∀ I, IsBlock J I → I ⊆ D ∩ L →
        sSup ((fun t ↦ ‖u t - w‖) '' I) < ε → I ∈ PieceBlocks J x 𝓐 l := by
  classical
  let Γ := bad J L 𝓓 x 𝓐 u K
  have hsub : Γ ⊆ Metric.closedBall 0 K := fun _ hx ↦ hx.1
  refine ⟨Γ, hsub, ?_, ?_⟩
  · by_contra hinf
    obtain ⟨w, p, e, hw⟩ := secants_of_infinite A hA hsub hinf
    exact no_refined_reference hrank hpart hfin hdef (hlift w p e hw)
  · intro w hw
    by_contra! he
    apply hw.2
    refine ⟨hw.1, ?_⟩
    intro D hD l ε hε
    obtain ⟨I, hI, hsub, hsup, hfail⟩ := he D hD l ε hε
    exact ⟨I, hI, hsub.trans inter_subset_right, hfail, hsub.trans inter_subset_left, hsup⟩

#print axioms RefinedReference
#print axioms no_refined_reference
#print axioms finite_exceptions_of_lift

end DefinableGradient.Exceptional
