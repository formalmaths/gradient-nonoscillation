module

public import DefinableGradient.OpenTime
public import DefinableGradient.OpenMetric
public import DefinableGradient.OpenShift
public import DefinableGradient.ClusterDef

/-! # Lemma 7.1, definable translations and transport of the tail -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
open Blocks Cluster
namespace OpenTime
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {F : Point n → ℝ}
  {p : Point n} {r ε : ℝ} {J : Set ℝ} {θ : ℝ → Point n} {a : ℝ} {τ σ : ℝ → ℝ}
open Formula Minimum

/-- Lemma 7.1 (lem:open-limit), Ω or D as a translated restriction. -/
theorem shift_set {B : Set (Point n)} (hb : S.DefSet B) (hu : S.DefSet U) (p : Point n) :
    S.DefSet {z ∈ B | p + z ∈ U} := by
  have ht : Tuple (fun z : Point n ↦ p + z) := fun i ↦ (Formula.const (p i)).add (coord i)
  exact (show Test S (fun z ↦ z ∈ B) from hb).conj (ht.mem n.pos n.pos hu)

/-- Lemma 7.1 (lem:open-limit), the translated and bounded C¹ potential. -/
theorem shift_domain (ho : IsOpen U) (hu : S.DefSet U) (hf : ContDiffOn ℝ 1 F U)
    (hF : S.DefScalar U F) (p : Point n) (hr : 0 < r) :
    let Ω := {z ∈ Metric.ball (0 : Point n) r | p + z ∈ U}
    let G := fun z ↦ H F (p + z)
    IsOpen Ω ∧ S.DefSet Ω ∧ ContDiffOn ℝ 1 G Ω ∧ Bornology.IsBounded (G '' Ω) ∧
      S.DefScalar Ω G := by
  intro Ω G
  have ht : MapsTo (fun z ↦ p + z) Ω U := fun _ hz ↦ hz.2
  have hd := shift_set (S.defBall (n := n) 0 hr) hu p
  refine ⟨Metric.isOpen_ball.inter (ho.preimage (continuous_const.add continuous_id)),
    hd, (regular F hf).comp (contDiffOn_const.add contDiffOn_id) ht, ?_,
    translate_def S (n := n) (H_def hF) hd p ht⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  rw [Real.norm_eq_abs]
  exact (abs_lt.mpr (H_range F (p + z))).le

/-- Lemma 7.1 (lem:open-limit), approach to the same endpoint in the new clock. -/
theorem shifted_limit (ha : a ∈ J) (ho : IsOpen J) (hm : StrictMonoOn τ (J ∩ Ioi a))
    (hi : ∀ t ∈ J ∩ Ioi a, σ (τ t) = t) (hl : RightLimitZero J (fun t ↦ ‖θ t - p‖)) :
    RightLimitZero (τ '' (J ∩ Ioi a)) (fun u ↦ ‖θ (σ u) - p‖) := by
  intro δ hδ
  obtain ⟨s, hs, ht⟩ := hl δ hδ
  have hmax : max s a ∈ J := by rcases max_choice s a with h | h <;> simp [h, ha, hs]
  have he : (J ∩ Ioi (max s a)).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hmax))
      (self_mem_nhdsWithin (s := Ioi (max s a))))
  obtain ⟨b, hb, hb'⟩ := he
  obtain ⟨hsb, hab⟩ := max_lt_iff.mp hb'
  have hbI : b ∈ J ∩ Ioi a := ⟨hb, hab⟩
  refine ⟨τ b, mem_image_of_mem _ hbI, ?_⟩
  rintro _ ⟨t, hI, rfl⟩ hbt
  dsimp only
  rw [hi _ hI]
  exact ht _ hI.1 (hsb.trans ((hm.lt_iff_lt hbI hI).mp hbt))

/-- Lemma 7.1 (lem:open-limit), transfer equality of indicators on an open
tail to equality to a fixed value on a closed tail of J. -/
theorem transfer {A : Set (Point n)} {D : Set (Point n)} {x : ℝ → Point n}
    (ho : IsOpen (τ '' (J ∩ Ioi a))) (hm : StrictMonoOn τ (J ∩ Ioi a))
    (he : ∀ t ∈ J ∩ Ioi a, hit θ A t = hit x D (τ t))
    (h : ∃ b ∈ τ '' (J ∩ Ioi a), ∀ t ∈ (τ '' (J ∩ Ioi a)) ∩ Ioi b,
      ∀ u ∈ (τ '' (J ∩ Ioi a)) ∩ Ioi b, hit x D t = hit x D u) :
    ∃ s ∈ J, ∃ e ∈ ({0, 1} : Set ℕ), ∀ t ∈ J ∩ Ici s, hit θ A t = e := by
  obtain ⟨b, hb, hb'⟩ := h
  have hc : ((τ '' (J ∩ Ioi a)) ∩ Ioi b).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hb))
      (self_mem_nhdsWithin (s := Ioi b)))
  obtain ⟨_, ⟨s, hs, rfl⟩, hbs⟩ := hc
  refine ⟨s, hs.1, hit x D (τ s), ?_, ?_⟩
  · by_cases hmem : x (τ s) ∈ D <;> simp [hit, hmem]
  · intro t ht
    have ht' : t ∈ J ∩ Ioi a := ⟨ht.1, lt_of_lt_of_le hs.2 ht.2⟩
    exact (he t ht').trans (hb' _ ⟨mem_image_of_mem _ ht',
      lt_of_lt_of_le hbs (hm.monotoneOn hs ht' ht.2)⟩ _ ⟨mem_image_of_mem _ hs, hbs⟩)

#print axioms shift_domain
#print axioms shifted_limit
#print axioms transfer
end OpenTime
end DefinableGradient
