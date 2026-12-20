module

public import DefinableGradient.ReturnExclusionRootIndependentLocal
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the definable graph of the inverse placement -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Return Levels.Choice Levels.EnergyBands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (A : Anchored)
    {W₆ W₇ W₈ : Set (Point A.m)} {g : Point A.m × ℝ → Point A.m × ℝ}

/-- Proposition 6.8 (prop:return), eq:return-independent. On the
selected annulus identify the inverse by its radial equation.
Injectivity of ζ on its open domain gives the converse graph
inclusion, with no uniqueness condition imposed outside that domain. -/
theorem independent_graph (hk : A.K = 1) (h₈ : W₈ ∈ A.family)
    (hm : MapsTo g (W₈ ×ˢ 𝕍) (A.W ×ˢ 𝔸))
    (hg : ∀ p ∈ W₈ ×ˢ 𝕍, A.ζ (g p) = (p.1, p.2 * A.a p.1)) :
    Cap.DefGraph A.S (W₈ ×ˢ 𝕍) (Cap.pair ∘ g) := by
  let m := A.m
  let d := m + 1 + (m + 1)
  let p := fun z ↦ readPair (fstCoord (m+1) (m+1) z)
  let w := last (m+1) (m+1)
  have hn : 0 < d := Nat.succ_pos _
  have hx : Tuple (fun z ↦ (p z).1) := fun i ↦ first _ _ (i.castAdd 1)
  have hv : Term (fun z ↦ (p z).2) := first _ _ ((0 : Fin 1).natAdd m)
  have ht : Test A.S (fun z ↦ p z ∈ W₈ ×ˢ 𝕍 ∧ ∃ a : ℝ,
      ((p z).1 ∈ A.U ∧ a = A.a (p z).1) ∧
      w z ∈ Cap.pair '' (A.W ×ˢ Ioo 0 2) ∧
      Cap.pair ((p z).1,(p z).2 * a) = Cap.pair (A.ζ (readPair (w z)))) := by
    apply ((hx.mem hn A.positiveDim h₈.2.1).conj (hv.inSet A.S (convex_Icc _ _))).conj
    apply exists_real hn
    have hlast := second d 1 0
    apply (scalar A.width.2.2 (Nat.succ_pos _) A.positiveDim (hx.lift 1) hlast).conj
    exact graph (graph_iff.mp (radial_def A hk)) (Nat.succ_pos _) (Nat.succ_pos _)
      ((second (m+1) (m+1)).lift 1) ((hx.lift 1).cat ((hv.lift 1).mul hlast).single)
  have hi : A.W ×ˢ Ioo (0 : ℝ) 2 ⊆ A.W ×ˢ A.I := by
    rw [A.interval,hk]
    exact Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hsub : A.W ×ˢ 𝔸 ⊆ A.W ×ˢ Ioo (0 : ℝ) 2 :=
    Set.prod_mono Subset.rfl (Icc_subset_Ioo (by norm_num) (by norm_num))
  apply graph_iff.mpr
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨hp,_,⟨_,rfl⟩,hw,he⟩
    have hw' : readPair (w z) ∈ A.W ×ˢ Ioo 0 2 := by
      apply (Both.pair_mem _).mp
      rw [pair_read]
      exact hw
    have h : A.ζ (g (p z)) = A.ζ (readPair (w z)) := by
      rw [hg _ hp]
      simpa only [read_pair] using congrArg readPair he
    have hu := radial_inj A (hi (hsub (hm hp))) (hi hw') h
    refine ⟨⟨p z,hp,pair_read _⟩,?_⟩
    exact (pair_read _).symm.trans (congrArg Cap.pair hu.symm)
  · rintro ⟨⟨x,hx',he⟩,hw⟩
    have hp : p z ∈ W₈ ×ˢ 𝕍 := by unfold p; rw [← he,read_pair]; exact hx'
    change w z = Cap.pair (g (p z)) at hw
    refine ⟨hp,_,⟨h₈.1 hp.1,rfl⟩,?_,?_⟩
    · rw [hw]
      exact mem_image_of_mem _ (hsub (hm hp))
    · rw [hw,read_pair,hg _ hp]

#print axioms independent_graph

/-- Proposition 6.8 (prop:return), eq:return-independent. The two
coordinate graphs used for witnesses and cuts come from the same
definable inverse. -/
theorem independent_parts (hd : Cap.DefGraph A.S (W₈ ×ˢ 𝕍) (Cap.pair ∘ g)) :
    Cap.DefGraph A.S (W₈ ×ˢ 𝕍) (Prod.fst ∘ g) ∧
    Cap.DefGraph A.S (W₈ ×ˢ 𝕍) (singletonCoord ∘ Prod.snd ∘ g) := by
  have h := graph_iff.mp hd
  have hd' : A.S.DefMap univ (fstCoord A.m 1) := by
    apply map_of_test
    apply (Test.true_test A.S _).conj
    exact (second (A.m+1) A.m).eq (fun i ↦ first (A.m+1) A.m (i.castAdd 1)) A.S
  have hh := RankAux.compose_def (Nat.succ_pos _) h hd' (fun _ _ ↦ mem_univ _)
  constructor
  · apply graph_iff.mpr
    simpa only [Function.comp_def,Cap.pair,fstCoord_concat] using hh
  · apply graph_iff.mpr
    have hh' := RankAux.coord_def (Nat.succ_pos _) (Nat.succ_pos _) h ((0 : Fin 1).natAdd A.m)
    have he : (fun x ↦ (((Cap.pair ∘ g) ∘ readPair) x) ((0 : Fin 1).natAdd A.m)) =
        fun x ↦ (g (readPair x)).2 := funext fun _ ↦ Fin.append_right _ _ (0 : Fin 1)
    rw [he] at hh'
    exact hh'

#print axioms independent_parts

end DefinableGradient.Polar.Exclusion
