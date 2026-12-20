module

public import DefinableGradient.Return
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Countable injective pieces for the one-dimensional area formula -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return.Central

variable {f : ℝ → ℝ} {U : Set ℝ}

/-- Lemma 6.3 (nri:centralmeasure, eq:return-multiplicities). In the
one-dimensional area formula, the noncritical points can be partitioned
into countably many measurable sets on which the function is injective. -/
theorem area_pieces (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ A : ℕ → Set ℝ, (⋃ i, A i) = {x ∈ U | deriv f x ≠ 0} ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ ∀ i, MeasurableSet (A i) ∧ InjOn f (A i) := by
  classical
  let V := {x ∈ U | deriv f x ≠ 0}
  have hv : IsOpen V :=
    (hf.continuousOn_deriv_of_isOpen ho le_rfl).isOpen_inter_preimage ho
      (isOpen_compl_singleton (x := (0 : ℝ)))
  have hloc (x : ℝ) (hx : x ∈ V) : ∃ W ∈ 𝓝 x, IsOpen W ∧ W ⊆ V ∧ InjOn f W := by
    have h := (hf.contDiffAt (ho.mem_nhds hx.1)).hasStrictDerivAt_deriv one_ne_zero
    obtain ⟨W,hw,hw',hx'⟩ := mem_nhds_iff.mp
      (inter_mem (hv.mem_nhds hx) (h.eventually_left_inverse hx.2))
    exact ⟨W,hw'.mem_nhds hx',hw',fun _ ht ↦ (hw ht).1,
      Set.LeftInvOn.injOn (f₁' := h.localInverse f (deriv f x) x hx.2) (fun _ ht ↦ (hw ht).2)⟩
  choose! W hn hw hs hi using hloc
  obtain ⟨t,ht,hc,hu⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := W) (s := V) (fun x hx ↦ mem_nhdsWithin_of_mem_nhds (hn x hx))
  rcases t.eq_empty_or_nonempty with he|he
  · subst t
    have hV : V = ∅ := by simpa using hu
    change ∃ A : ℕ → Set ℝ, (⋃ i, A i) = V ∧ _
    exact ⟨fun _ ↦ ∅,by simp [hV],fun _ _ _ ↦ by simp,
      fun _ ↦ ⟨MeasurableSet.empty,injOn_empty _⟩⟩
  obtain ⟨a,rfl⟩ := hc.exists_eq_range he
  let A := fun i ↦ W (a i)
  have ha (i) := ht (mem_range_self i)
  refine ⟨disjointed A,?_,disjoint_disjointed A,fun i ↦
    ⟨MeasurableSet.disjointed (fun j ↦ (hw _ (ha j)).measurableSet) i,
      (hi _ (ha i)).mono (disjointed_le A i)⟩⟩
  rw [iUnion_disjointed]
  exact Subset.antisymm (iUnion_subset fun i ↦ hs _ (ha i)) (by simpa only [biUnion_range] using hu)

#print axioms area_pieces

end DefinableGradient.Return.Central
