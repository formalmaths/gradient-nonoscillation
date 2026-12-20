module

public import DefinableGradient.TransferBase
public import DefinableGradient.FrameSmooth

/-! # The capped-distance ratio and the frontier tests on visits -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.NormalChart
open Time
variable {S : OMinimal} {m k : ℕ} {J D : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b B : ℝ → Point m} {w n : ℝ → Point k} {U : Set (Point m)} {δ : Point m → ℝ} {H : ℝ}

/-- Lemma 2.47 (eq:chart:distance-function), the base consists of the
points with capped distance in (0,1]. -/
theorem capped_base_range (ho : IsOpen U) (hd : ∀ u, δ u = cappedDistance U u) :
    U = δ ⁻¹' Ioc 0 1 := by
  ext x
  have hx := Set.ext_iff.mp (TransferBase.cap_domain ho) x
  rw [mem_preimage,mem_Ioc,hd]
  exact ⟨fun h ↦ ⟨hx.mp h,(FrameSmooth.cap_range U x).2⟩,fun h ↦ hx.mpr h.1⟩

/-- Lemma 2.47 (eq:chart:boundary), express the smallness from clearance
and the cap as a limit of the quotient on its natural late domain. -/
theorem capped_ratio (ht : IsTimeFilter J 𝓓) (hU : U = δ ⁻¹' Ioc 0 1)
    (hb : J ∩ b ⁻¹' U ∈ 𝓓)
    (hs : ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖w t‖ < ε * δ (b t)} ∈ 𝓓) :
    HasLimit 𝓓 (J ∩ b ⁻¹' U) (fun t ↦ ‖w t‖ / δ (b t)) 0 := by
  intro ε hε
  refine ht.upward (ht.inter hb (hs ε hε)) ?_ (fun _ h ↦ h.1.1)
  rintro t ⟨hbase,_,hs'⟩
  have hd := (hU.subset hbase.2).1
  exact ⟨hbase,by rw [sub_zero,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hd.le)]
                  exact (div_lt_iff₀ hd).mpr hs'⟩

/-- Lemma 2.47 (nri:s2:chart), read a quotient accuracy as an
unscaled tube bound on a filter member. -/
theorem cap_small_of_ratio (ht : IsTimeFilter J 𝓓) (hU : U = δ ⁻¹' Ioc 0 1)
    (hl : HasLimit 𝓓 (J ∩ b ⁻¹' U) (fun t ↦ ‖w t‖ / δ (b t)) 0) :
    ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖w t‖ < ε * δ (b t)} ∈ 𝓓 := by
  intro ε hε
  refine ht.upward (hl ε hε) ?_ (fun _ h ↦ h.1)
  rintro t ⟨⟨hj,hu⟩,he⟩
  have hd : 0 < δ (b t) := (hU.subset hu).1
  rw [sub_zero,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hd.le)] at he
  exact ⟨hj,(div_lt_iff₀ hd).mp he⟩

/-- Lemma 2.47 (eq:chart:tests), empty frontier gives the empty or full
test on Euclidean space. For a nonempty frontier the distance estimate and
the segment intersection rule out changing the result of the test. -/
theorem chart_tests_from_frontier (ht : IsTimeFilter J 𝓓)
    (hwall : ∀ W, IsWall S W →
      {t ∈ J | ‖B t - b t‖ < Metric.infDist (b t) W / 2 ∧
        Metric.infDist (b t) W / 2 ≤ Metric.infDist (B t) W} ∈ 𝓓) :
    ∀ E : Set (Point m), S.DefSet E → {t ∈ J | b t ∈ E ↔ B t ∈ E} ∈ 𝓓 := by
  intro E hE
  rcases (frontier E).eq_empty_or_nonempty with he | hn
  · rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr he) with rfl | rfl <;>
      simpa using ht.self_mem
  · refine ht.upward (hwall _ (TransferBase.frontier_wall hE hn)) ?_ (fun _ h ↦ h.1)
    rintro t ⟨hj,hl,_⟩
    refine ⟨hj,?_⟩
    by_contra h
    obtain ⟨z,hz,hd⟩ := TransferBase.crossing h
    have hs := (Metric.infDist_le_dist_of_mem hz).trans hd
    rw [dist_comm,dist_eq_norm] at hs
    linarith [norm_nonneg (B t - b t)]

#print axioms capped_base_range
#print axioms capped_ratio
#print axioms cap_small_of_ratio
#print axioms chart_tests_from_frontier
end DefinableGradient.NormalChart
