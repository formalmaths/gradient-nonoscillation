module

public import DefinableGradient.ReturnExclusionWitnessPoint

/-! # Definability of the actual witness sets -/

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

/-- Proposition 6.8 (prop:return, nri:witness). Evaluate the width
and the comparison level at the independent disk center. Substitute
y₀ and quantify the witnesses on the prescribed closed annulus. -/
theorem witness_def {U : Set (Point D.C.m)} (hm : 0 < D.C.m) (hν : ν ∈ D.parameters)
    (ha : D.C.S.DefScalar U a) (hu : W₈ ⊆ U)
    (hd : D.C.S.DefMap O (gradient (Lift.Annulus.quotient a)))
    (hO : D.C.S.DefSet O) (hG : 𝒢.Finite) (hg : ∀ G ∈ 𝒢, D.C.S.DefScalar O G)
    (hE : ∀ i, D.C.S.DefScalar W₆ (E i))
    (hc : Cap.DefGraph D.C.S (W₈ ×ˢ 𝕍) (Prod.fst ∘ g))
    (hr : MapsTo g (W₈ ×ˢ 𝕍) (W₆ ×ˢ 𝔸))
    (i : Fin 2) (σ : 𝒢 → SignValue) :
    DefProduct D.C.S (witness D ν W₈ O a g E 𝒢 i σ) := by
  let B := Cap.pair '' (W₈ ×ˢ 𝕍)
  let x := fstCoord D.C.m 1
  let v := fun z ↦ last D.C.m 1 z 0
  have he : D.C.S.DefScalar B (fun z ↦ E i (g (readPair z)).1) := by
    apply RankAux.compose_def hm (graph_iff.mp hc) (hE i)
    rintro _ ⟨p,hp,rfl⟩
    simp only [Function.comp_apply,read_pair]
    exact (hr hp).1
  let y := fun z r ↦ Lift.pair (x z) (v z * r)
  have ht : Test D.C.S (fun t : Point μ ↦ ∃ r b : ℝ, (x t ∈ U ∧ r = a (x t)) ∧
      (t ∈ B ∧ b = E i (g (readPair t)).1) ∧
      y t r ∈ O ∧ ∃ z ∈ D.capAt ν ∩ D.dirs (y t r),
      0 < orientation i * witnessRate D a (y t r) z ∧
      ‖D.L.Z (y t r,z)‖ ≤ |witnessRate D a (y t r) z| ∧
      orientation i * (D.L.f (y t r,z) - b) < 0 ∧
      ∀ G : 𝒢, Real.sign (D.L.f (y t r,z) - G.val (y t r)) = (σ G).val) := by
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have hx := ((first D.C.m 1).lift 1).lift 1
    have hv := ((second D.C.m 1 0).lift 1).lift 1
    have ha' := (second μ 1 0).lift 1
    have hy := hx.cat (hv.mul ha').single
    exact (scalar ha (Nat.succ_pos _) hm hx ha').conj
      ((scalar he (Nat.succ_pos _) (Nat.succ_pos _) ((first μ 1).lift 1) (second _ 1 0)).conj
        (witness_point D hν hd hO hG hg i σ (Nat.succ_pos _) hy (second _ 1 0)))
  apply iff_test ht
  intro t
  have hval : y t (a (x t)) = Lift.pair (readPair t).1 ((readPair t).2 * a (readPair t).1) :=
    rfl
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,⟨ht,rfl⟩,ho,z,hz,hh⟩
    exact ⟨readPair t,⟨by rw [← Both.pair_mem,pair_read]; exact ht,
      _,ho,z,hz,hval,hh⟩,pair_read _⟩
  · rintro ⟨p,⟨hp,_,ho,z,hz,rfl,hh⟩,rfl⟩
    rw [read_pair]
    refine ⟨a p.1,E i (g p).1,?_,⟨mem_image_of_mem _ hp,rfl⟩,?_,z,?_,?_⟩
    all_goals simp only [x,y,v,Cap.pair,fstCoord_concat,last_concat]
    · exact ⟨hu hp.1,trivial⟩
    · exact ho
    · exact hz
    · exact hh

#print axioms witness_def


end DefinableGradient.Polar.Exclusion
