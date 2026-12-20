module

public import DefinableGradient.Reference
public import DefinableGradient.DefinableProjection

/-!
# Limits of bounded observations

Lemma 2.32 of the definable gradient preprint. The inverse image of U under
a time path b is always restricted to J. The graph of f uses its domain U.
-/

@[expose] public section

noncomputable section
open Set

namespace DefinableGradient.Time

/-- Lemma 2.32 (`lem:observation`), first step. Some cluster value has
recurrent visits in every open ball, by Lemma 2.31(i,iii). -/
theorem observation_cluster {m : ℕ} {q : ℕ+} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    (h𝓓 : IsTimeFilter J 𝓓) (b : ℝ → Point m) (U : Set (Point m))
    (hG : J ∩ b ⁻¹' U ∈ 𝓓) (f : Point m → Point q) (hf : Bornology.IsBounded (f '' U)) :
    ∃ v : Point q, ∀ ε : ℝ, 0 < ε →
      Recurrent J 𝓓 ((J ∩ b ⁻¹' U) ∩ (f ∘ b) ⁻¹' Metric.ball v ε) := by
  let G := J ∩ b ⁻¹' U
  let u := f ∘ b
  let K := ⋂ D : 𝓓, closure (u '' (D.val ∩ G))
  have hu : u '' G ⊆ f '' U := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨b t, ht.2, rfl⟩
  obtain ⟨⟨v,hv⟩, _, hrec, _⟩ := compact_filter h𝓓 hG u (hf.subset hu) K rfl
  exact ⟨v, fun _ hε ↦ hrec _ Metric.isOpen_ball ⟨v,hv,Metric.mem_ball_self hε⟩⟩

/-- Lemma 2.32 (`lem:observation`). Every bounded definable observation
of a path of complete open type has a limit on the filter. -/
theorem observation_limit (S : OMinimal) (m : ℕ) (q : ℕ+)
    (J : Set ℝ) (𝓓 : Set (Set ℝ)) (h𝓓 : IsTimeFilter J 𝓓)
    (b : ℝ → Point m) (hb : CompleteOpenType S J 𝓓 J b)
    (U : Set (Point m)) (_hU : S.DefSet U) (hG : J ∩ b ⁻¹' U ∈ 𝓓)
    (f : Point m → Point q) (hf : Bornology.IsBounded (f '' U)) (hdef : S.DefMap U f) :
    ∃ v : Point q, HasLimit 𝓓 (J ∩ b ⁻¹' U) (f ∘ b) v := by
  obtain ⟨v, hrec⟩ := observation_cluster h𝓓 b U hG f hf
  refine ⟨v, ?_⟩
  intro ε hε
  let B := Metric.ball v ε
  have hB : S.DefSet (U ∩ f ⁻¹' B) := S.defSet_ball_preimage hdef v ε hε
  have he : J ∩ b ⁻¹' (U ∩ f ⁻¹' B) = (J ∩ b ⁻¹' U) ∩ (f ∘ b) ⁻¹' B := by
    rw [preimage_inter, ← inter_assoc]
    rfl
  have hd := (hb _ hB).1
  rw [he] at hd
  have hlate := hd.resolve_right (hrec ε hε)
  convert hlate using 1
  ext t
  simp [B, dist_eq_norm]

#print axioms observation_cluster
#print axioms observation_limit

end DefinableGradient.Time
