module

public import DefinableGradient.ReturnExclusionWitnessRetained
public import DefinableGradient.SphereFieldChain
public import DefinableGradient.ReturnExclusionInput

/-! # The actual excursion, derivative identities and first contacts -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open Bands Levels.Choice Levels.EnergyBands ScalarCounts
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
variable {ν : Point D.C.k × ℝ} {W₆ W₈ W₉ : Set (Point D.C.m)}
    {O : Set (Point (D.C.m + 1))} {a : Point D.C.m → ℝ}
    {g : Point D.C.m × ℝ → Point D.C.m × ℝ}
    {E : Fin 2 → Point D.C.m → ℝ} {𝒢 : Set (Point (D.C.m + 1) → ℝ)}
variable {U : Set (Point D.C.m)} {U₀ G L : Set ℝ} {u : ℝ → ℝ}
    {c : ℝ → Point D.C.m} {Δ : Set ℝ} {ρ : ℝ}
local notation "r₀" => Lift.Annulus.quotient a
local notation "v₀" => (Lift.Annulus.quotient a ∘ D.C.Q)

/-- Proposition 6.8 (prop:return, eq:return-contacts). Differentiate
the ratio on the positive polar chart by the chain rule and use
the two velocity identities from Lemma 4.7. -/
theorem radius_velocity (hc : ContDiffOn ℝ 3 a U) (ho : IsOpen U)
    (hp : ∀ x ∈ U, 0 < a x)
    {t : ℝ} (ht : t ∈ D.C.positiveTimes) (hb : D.C.B t ∈ U) :
    DifferentiableAt ℝ v₀ t ∧ deriv v₀ t = witnessRate D a (D.C.Q t) (D.C.ω t) ∧
      deriv D.C.ω t = D.L.Z (D.C.Q t,D.C.ω t) := by
  obtain ⟨hop,_,h⟩ := Comparison.path_smooth D.C
  have hq := ((h.contDiffAt (hop.mem_nhds ht)).fst.differentiableAt one_ne_zero)
  have hb' : Lift.base (D.C.Q t) ∈ U :=
    (Lift.Annulus.projections (D.C.B t) (D.C.ρ t)).1.symm ▸ hb
  have hsm := witness_smooth (O := Lift.base ⁻¹' U) hc hp (mapsTo_preimage _ _)
  have hpr : Continuous (@Lift.base D.C.m) := (unpack D.C.m 1).continuous.fst
  have hd := (hsm.contDiffAt ((ho.preimage hpr).mem_nhds hb')).differentiableAt one_ne_zero
  obtain ⟨hy,hz⟩ := Prod.mk.inj (Comparison.path_derivative D.C D.L ht)
  have hchain := hd.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  exact ⟨hchain.differentiableAt,hchain.deriv.trans (by rw [hy]; rfl),hz⟩

/-- Proposition 6.8 (prop:return, eq:return-actual-arcs).
On the selected times the composed ratio is precisely u. -/
theorem ratio_at {t : ℝ} (hu : u t = (a (D.C.B t))⁻¹ * D.C.ρ t) :
    v₀ t = u t := by
  obtain ⟨hx,hr⟩ := Lift.Annulus.projections (D.C.B t) (D.C.ρ t)
  change (a (Lift.base (Lift.pair (D.C.B t) (D.C.ρ t))))⁻¹ *
    Lift.last (Lift.pair (D.C.B t) (D.C.ρ t)) = _
  rw [hx,hr,hu]

#print axioms radius_velocity
#print axioms ratio_at

/-- Proposition 6.8 (prop:return, eq:return-actual-arcs,
eq:return-incoming and eq:return-contacts). Take the excursion for
the preimage of W₉. Use the variation bound on its entire interval
and then the first contacts at the common retained height. -/
theorem actual_arcs (hc : ContDiffOn ℝ 3 a U) (ho : IsOpen U)
    (hp : ∀ x ∈ U, 0 < a x) (h₉ : W₉ ∈ D.C.baseFamily) (h₉u : W₉ ⊆ U)
    (hν : capTimes D U₀ G u c (E 0) (E 1) ν = D.C.𝓓)
    (hg : G ∩ u ⁻¹' Icc 0 1 ⊆ L) (hu : ∀ t ∈ G, u t = (a (D.C.B t))⁻¹ * D.C.ρ t)
    (h₀ : U₀ ⊆ D.C.positiveTimes) (hρ : ρ < 1 / 25)
    (hvar : ∀ s ∈ U₀, ∀ t ∈ U₀, s < t → Icc s t ⊆ U₀ →
      (∫ r in s..t, ‖deriv D.C.ω r‖) < ρ / 4)
    (hΔ : Δ ⊆ 𝕍) (hvol : ENNReal.ofReal (3 / 20) < volume Δ) :
    ∃ v ∈ Δ, ∃ p : ℝ × ℝ, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U₀ ∩ D.C.ω ⁻¹' D.capAt ν ∧
      ∀ i : Fin 2,
        let t := if i = 0 then p.1 else p.2
        t ∈ G ∩ L ∧ D.C.B t ∈ W₉ ∧ u t = v ∧
        0 < orientation i * deriv v₀ t ∧ ‖deriv D.C.ω t‖ ≤ |deriv v₀ t| ∧
        orientation i * (D.C.energy t - E i (c t)) < 0 := by
  obtain ⟨s₁,_,s₂,_,s₃,_,s₄,_,h₁,h₂,h₃,hs,_,ha,hd,hb,hc',hl,hr⟩ :=
    cap_excursion D hν hg _ h₉.2.2
  have hi : Icc s₁ s₄ ⊆ U₀ := fun _ h ↦ (hs h).1.2
  have he (t) (ht : t ∈ Icc s₁ s₄) : v₀ t = u t := ratio_at D (hu _ (hs ht).1.1.2)
  have h₁₄ := (h₁.trans_le h₂).trans h₃
  have ht₁ := left_mem_Icc.mpr h₁₄.le
  have ht₄ := right_mem_Icc.mpr h₁₄.le
  have ht₂ : s₂ ∈ Icc s₁ s₄ := ⟨h₁.le,h₂.trans h₃.le⟩
  have ht₃ : s₃ ∈ Icc s₁ s₄ := ⟨h₁.le.trans h₂,h₃.le⟩
  have hdiff (t) (ht : t ∈ Icc s₁ s₄) :=
    (radius_velocity D hc ho hp (h₀ (hi ht)) (h₉u (hs ht).1.1.1.2)).1
  obtain ⟨hopen,_,hpath⟩ := Comparison.path_smooth D.C
  have hω : ContinuousOn (deriv D.C.ω) (Icc s₁ s₄) :=
    (hpath.snd.continuousOn_deriv_of_isOpen hopen le_rfl).mono (hi.trans h₀)
  obtain ⟨v,hv,_,hlo,hhi,t₁,ht₁',t₂,ht₂',hlt,_,_,he₁,hp₁,hω₁,he₂,hp₂,hω₂⟩ :=
    contacts h₁ h₂ h₃ hdiff hω ((he _ ht₁).trans ha) ((he _ ht₂).trans hb)
      ((he _ ht₃).trans hc') ((he _ ht₄).trans hd) hρ
      (hvar _ (hi ht₁) _ (hi ht₄) h₁₄ hi) hΔ hvol
  have hsub := Icc_subset_Icc ht₁'.1.le ht₂'.2.le
  refine ⟨v,hv,(t₁,t₂),hlt,fun _ h ↦ ⟨hi (hsub h),(hs (hsub h)).2⟩,?_⟩
  have hv' : v ∈ Icc (3 / 8 : ℝ) 1 := ⟨le_trans (by norm_num) (hΔ hv).1,hhi.le⟩
  have hleg (t) (ht : t ∈ Icc t₁ t₂) (hv₀ : v₀ t = v) :
      t ∈ G ∩ L ∧ D.C.B t ∈ W₉ ∧ u t = v ∧ u t ∈ Icc (3 / 8) 1 := by
    have ht' := (hs (hsub ht)).1.1
    have h := (he _ (hsub ht)).symm.trans hv₀
    exact ⟨⟨ht'.2,hg ⟨ht'.2,show u t ∈ Icc 0 1 by rw [h]; exact ⟨by linarith,hhi.le⟩⟩⟩,
      ht'.1.2,h,by rwa [h]⟩
  intro i
  fin_cases i
  · obtain ⟨ht,hB,h,hI⟩ := hleg t₁ (left_mem_Icc.mpr hlt.le) he₁
    have hlt' := hl t₁ ⟨Ioo_subset_Icc_self ht₁',hI⟩
    exact ⟨ht,hB,h,by simpa [orientation] using hp₁,hω₁,
      by simpa [orientation] using sub_neg.mpr hlt'⟩
  · obtain ⟨ht,hB,h,hI⟩ := hleg t₂ (right_mem_Icc.mpr hlt.le) he₂
    have hlt' := hr t₂ ⟨Ioo_subset_Icc_self ht₂',hI⟩
    exact ⟨ht,hB,h,by simpa [orientation] using hp₂,hω₂,
      by simpa [orientation] using sub_neg.mpr hlt'⟩

#print axioms actual_arcs

/-- Proposition 6.8 (prop:return, following eq:return-contacts).
At an actual contact use the direction ω, the derivative identities,
and the identification of the inverse disk center. The full graph
sign vector is unchanged. -/
theorem witness_contact (hc : ContDiffOn ℝ 3 a U) (ho : IsOpen U)
    (hp : ∀ x ∈ U, 0 < a x)
    (hy : ∀ x ∈ W₈, ∀ v ∈ 𝕍, Lift.pair x (v * a x) ∈ O)
    (i : Fin 2) (𝒢 : Set (Point μ → ℝ)) {t v : ℝ}
    (ht : t ∈ D.C.positiveTimes) (hcap : D.C.ω t ∈ D.capAt ν)
    (hb : D.C.B t ∈ U) (h₈ : D.C.B t ∈ W₈) (hv : v ∈ 𝕍)
    (he : v = (a (D.C.B t))⁻¹ * D.C.ρ t)
    (hleg : 0 < orientation i * deriv v₀ t)
    (hω : ‖deriv D.C.ω t‖ ≤ |deriv v₀ t|)
    (hlevel : orientation i * (D.C.energy t - E i (c t)) < 0)
    (hcenter : (g (D.C.B t, v)).1 = c t) :
    (D.C.B t,v) ∈ witness D ν W₈ O a g E 𝒢 i (actualSigns D 𝒢 t) := by
  obtain ⟨hd,hf⟩ := Comparison.path_values D.C D.L ht
  obtain ⟨_,hr,hz⟩ := radius_velocity D hc ho hp ht hb
  have hy' : D.C.Q t = Lift.pair (D.C.B t) (v * a (D.C.B t)) := by
    rw [he,mul_right_comm,inv_mul_cancel₀ (hp _ hb).ne',one_mul]
    rfl
  have hm : D.C.Q t ∈ O := hy'.symm ▸ hy _ h₈ _ hv
  change 0 < orientation i * deriv v₀ t at hleg
  rw [hr] at hleg hω
  rw [hz] at hω
  rw [hf,← hcenter] at hlevel
  refine ⟨⟨h₈,hv⟩,_,hm,_,⟨hcap,hd⟩,hy',hleg,hω,hlevel,?_⟩
  intro G
  change Real.sign _ = Real.sign (D.C.energy t - G.val (D.C.Q t))
  rw [hf]

#print axioms witness_contact


end DefinableGradient.Polar.Exclusion
