module

public import DefinableGradient.RankTrace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith

/-! # The open visit set of the inverse chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient
open Time

/-- Proposition 2.52 (nri:s2:blocks). Openness of the
visit set follows from continuity on the open time interval. The chain
rule there gives ordinary C¹ regularity of the coordinates of the path. -/
theorem rank_visit_open_regular {n m k : ℕ} {p : ℕ+} {J : Set ℝ}
    {V : Set (Point n)} {x : ℝ → Point n} (R : Point n ≃ₗᵢ[ℝ] Point n)
    {Y : Point n → Point m × Point k} {B : ℝ → Point m} {v : ℝ → Point k}
    (hJ : IsOpen J) (hx : ContDiffOn ℝ 1 x J) (hV : IsOpen V)
    (hY : ContDiffOn ℝ p.val Y V)
    (he : ∀ t ∈ J ∩ (R ∘ x) ⁻¹' V, (B t, v t) = Y (R (x t))) :
    IsOpen (J ∩ (R ∘ x) ⁻¹' V) ∧ ContDiffOn ℝ 1 (fun t ↦ (B t, v t)) (J ∩ (R ∘ x) ⁻¹' V) := by
  have hRx : ContDiffOn ℝ 1 (R ∘ x) J := R.contDiff.comp_contDiffOn hx
  have hvisit := hRx.continuousOn.isOpen_inter_preimage hJ hV
  refine ⟨hvisit,fun t ht ↦ ?_⟩
  have h1 : (1 : WithTop ℕ∞) ≤ p.val := by exact_mod_cast (show 1 ≤ p.val from p.pos)
  have hc := ((hY.of_le h1).contDiffAt (hV.mem_nhds ht.2)).comp t
    (hRx.contDiffAt (hJ.mem_nhds ht.1))
  have heq : (fun s ↦ (B s, v s)) =ᶠ[𝓝 t] Y ∘ (R ∘ x) :=
    (hvisit.eventually_mem ht).mono (fun s hs ↦ he s hs)
  exact (hc.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Proposition 2.52 (nri:s2:blocks). Use the comparison
of the base coordinates on the visit set and the separate normal limit
from Lemma 2.47 to obtain the joint limit on J. -/
theorem rank_chart_joint_limit {m k : ℕ} {J D : Set ℝ} {𝓓 : Set (Set ℝ)}
    (ht : Time.IsTimeFilter J 𝓓) (hD : D ∈ 𝓓) {b B : ℝ → Point m} {w n : ℝ → Point k}
    {H : ℝ} (hH : 1 ≤ H) (hp : ∀ t ∈ D, ‖B t - b t‖ ≤ 2 * H * ‖w t‖)
    (hbw : Time.HasLimit 𝓓 J (fun t ↦ concatenate (b t) (w t)) 0)
    (hn : Time.HasLimit 𝓓 J n 0) :
    Time.HasLimit 𝓓 J (fun t ↦ concatenate (B t) (n t)) 0 := by
  obtain ⟨hb,hw⟩ := RankExact.limits ht hbw
  have hpos : 0 < H := zero_lt_one.trans_le hH
  intro ε hε
  have h₁ := hb (ε / 3) (by positivity)
  have h₂ := hw (ε / (6 * H)) (by positivity)
  have h₃ := hn (ε / 3) (by positivity)
  refine ht.upward (ht.inter hD (ht.inter h₁ (ht.inter h₂ h₃))) ?_ (fun _ h ↦ h.1)
  rintro t ⟨htD, ⟨htJ, hbt⟩, ⟨_, hwt⟩, _, hnt⟩
  refine ⟨htJ,?_⟩
  dsimp only at hbt hwt hnt ⊢
  rw [sub_zero] at hbt hwt hnt ⊢
  have h' := (lt_div_iff₀ (show 0 < 6 * H by positivity)).mp hwt
  have hB := norm_le_norm_sub_add (B t) (b t)
  have hcat : ‖concatenate (B t) (n t)‖ ≤ ‖B t‖ + ‖n t‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Fourth.norm_cat, add_sq]
    linarith only [mul_nonneg (norm_nonneg (B t)) (norm_nonneg (n t))]
  linarith only [hcat,hB,hp t htD,h',hbt,hnt]

/-- Proposition 2.52 (nri:s2:blocks), restricting the final limit and
the two failures to the late domain, as in clauses (xv)(c–e). -/
theorem rank_restrict_failure {m k : ℕ} {J D : Set ℝ} {𝓓 : Set (Set ℝ)}
    (ht : Time.IsTimeFilter J 𝓓) (hD : D ∈ 𝓓) {B : ℝ → Point m} {n : ℝ → Point k}
    (hl : Time.HasLimit 𝓓 J (fun t ↦ concatenate (B t) (n t)) 0)
    (hz : {t ∈ J | n t = 0} ∉ 𝓓) (hn : NoLimitingDirection 𝓓 J n) :
    Time.HasLimit 𝓓 D (fun t ↦ concatenate (B t) (n t)) 0 ∧
    {t ∈ D | n t = 0} ∉ 𝓓 ∧ NoLimitingDirection 𝓓 D n := by
  have hsub := ht.domain hD
  refine ⟨?_,?_,?_⟩
  · intro ε hε
    exact ht.upward (ht.inter hD (hl ε hε)) (fun _ h ↦ ⟨h.1,h.2.2⟩)
      (fun _ h ↦ hsub h.1)
  · exact fun h ↦ hz (ht.upward h (fun _ hu ↦ ⟨hsub hu.1,hu.2⟩) (fun _ hu ↦ hu.1))
  · rintro ⟨e,he,h⟩
    apply hn
    refine ⟨e,he,?_⟩
    intro ε hε
    obtain ⟨F,hF,hs,h'⟩ := h ε hε
    exact ⟨F,hF,hs.trans hsub,h'⟩

#print axioms rank_chart_joint_limit
#print axioms rank_restrict_failure
#print axioms rank_visit_open_regular
end DefinableGradient
