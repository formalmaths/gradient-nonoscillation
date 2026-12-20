module

public import DefinableGradient.ReturnExclusionWitnessGraph

/-! # A simultaneous retained set for both legs and all graph signs -/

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

/-- Proposition 6.8 (prop:return, eq:return-retained). Apply Lemma
6.7 with the two bad-radius families, the independent radial map
and all signed witness tests. Each fiber is taken on its original
closed interval, including its endpoints. -/
theorem retained {U : Set (Point D.C.m)} {𝓣 : Set (Set (Point D.C.m))}
    {A B : Point D.C.m → Set ℝ}
    (hm : 0 < D.C.m) (hT : CompleteOpenFamily (m := ⟨D.C.m, hm⟩) D.C.S U 𝓣)
    (hν : ν ∈ D.parameters)
    (h₆ : W₆ ∈ 𝓣) (ho₆ : IsOpen W₆) (h₈ : W₈ ∈ 𝓣) (ho₈ : IsOpen W₈)
    (ha : D.C.S.DefScalar U a) (hac : ContDiffOn ℝ 3 a U) (hap : ∀ x ∈ U, 0 < a x)
    (hs : MapsTo Lift.base O U) (ho : IsOpen O) (hO : D.C.S.DefSet O)
    (hG : 𝒢.Finite) (hg : ∀ G ∈ 𝒢, D.C.S.DefScalar O G)
    (hE : ∀ i, D.C.S.DefScalar W₆ (E i))
    (hc : Cap.DefGraph D.C.S (W₈ ×ˢ 𝕍) (Prod.fst ∘ g))
    (hv : Cap.DefGraph D.C.S (W₈ ×ˢ 𝕍) (singletonCoord ∘ Prod.snd ∘ g))
    (hr : MapsTo g (W₈ ×ˢ 𝕍) (W₆ ×ˢ 𝔸))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓣, ∀ x ∈ W₈, ∀ v ∈ 𝕍,
      x ∈ V → |(g (x,v)).2 - v| ≤ ε)
    (hA : DefProduct D.C.S {p | p.1 ∈ W₆ ∧ p.2 ∈ A p.1})
    (hB : DefProduct D.C.S {p | p.1 ∈ W₈ ∧ p.2 ∈ B p.1})
    (hA' : ∀ x ∈ W₆, A x ⊆ 𝔸 ∧ volume (A x) ≤ ENNReal.ofReal (1 / 25))
    (hB' : ∀ x ∈ W₈, B x ⊆ 𝕍 ∧ volume (B x) ≤ ENNReal.ofReal (1 / 25)) :
    ∃ W₉ ∈ 𝓣, IsOpen W₉ ∧ W₉ ⊆ W₆ ∩ W₈ ∧
      ∃ Δ ⊆ 𝕍, IsCompact Δ ∧ D.C.S.DefSet (singletonCoord '' Δ) ∧
        ENNReal.ofReal (3 / 20) < volume Δ ∧
        ∀ x ∈ W₉, ∀ x' ∈ W₉, ∀ c ∈ W₉, ∀ v ∈ Δ,
          (g (x,v)).2 ∉ A c ∧ v ∉ B x ∧
          ∀ i σ, ((x,v) ∈ witness D ν W₈ O a g E 𝒢 i σ ↔
            (x',v) ∈ witness D ν W₈ O a g E 𝒢 i σ) := by
  let P₀ := range (fun p : Fin 2 × (𝒢 → SignValue) ↦ witness D ν W₈ O a g E 𝒢 p.1 p.2)
  have hd := witness_gradient hm hac hap ha hs ho hO
  have h : CutsData D.C.S ⟨D.C.m, hm⟩ U 𝓣 W₆ W₈ 𝕍 𝔸
      {p | p.1 ∈ W₆ ∧ p.2 ∈ A p.1} {p | p.1 ∈ W₈ ∧ p.2 ∈ B p.1} (Prod.snd ∘ g) P₀ := by
    refine ⟨hT,h₆,h₈,ho₆,ho₈,rfl,rfl,fun _ hp ↦ ⟨hp.1,(hA' _ hp.1).1 hp.2⟩,
      fun _ hp ↦ ⟨hp.1,(hB' _ hp.1).1 hp.2⟩,hA,hB,?_,fun _ hp ↦ (hr hp).2,
      hv,hu,witness_finite D hG,?_⟩
    · intro c hc' x hx
      refine ⟨le_trans ?_ (hA' c hc').2,le_trans ?_ (hB' x hx).2⟩
      · exact measure_mono (fun _ h ↦ h.2.2)
      · exact measure_mono (fun _ h ↦ h.2.2)
    · rintro _ ⟨⟨i,σ⟩,rfl⟩
      exact ⟨fun _ h ↦ h.1,witness_def D hm hν ha (hT.members _ h₈).1 hd hO hG hg hE hc hr i σ⟩
  obtain ⟨W,hW,hw,hsub,Δ,hΔ,hk,hdef,hvol,hcut⟩ :=
    return_cuts_original _ _ _ _ _ _ _ _ _ _ _ _ h
  refine ⟨W,hW,hw,hsub,Δ,hΔ,hk,hdef,hvol,?_⟩
  intro x hx x' hx' c hc' v hv'
  obtain ⟨hna,hnb,hp⟩ := hcut x hx x' hx' c hc' v hv'
  exact ⟨fun ha' ↦ hna ⟨(hsub hc').1,ha'⟩,fun hb' ↦ hnb ⟨(hsub hx).2,hb'⟩,
    fun i σ ↦ hp _ ⟨(i,σ),rfl⟩⟩

#print axioms retained


end DefinableGradient.Polar.Exclusion
