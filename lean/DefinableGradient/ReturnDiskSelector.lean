module

public import DefinableGradient.ReturnDiskReserveGraph
public import DefinableGradient.ReturnDiskChainOriginal

/-! # Definable labels and positive reserve -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WorkOrder FrameCalc
variable (C : Levels.Comparison) {V : Set (Point C.m)} {n : ℕ+} {j : Point C.m → Point n}
local notation "𝓔" => (Set.ofPred (fun z ↦ z ∈ C.E ∧ z ∈ Set.prod V (Set.univ : Set ℝ)))

/-- Lemma 6.5 (lem:return-work, eq:return-label, eq:return-reserve).
Pull the two selected vectors and the full-level reserve to the same
smooth parameter domain for the application of Lemma 6.4. -/
theorem label_graphs {e : Point C.m × ℝ → ℝ} {D : Set (Point C.m × ℝ)}
    (hs : D ⊆ V ×ˢ Ioo 0 1) (hd : DefProduct C.S D)
    (he : Cap.DefGraph C.S (V ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hl : ∀ y ∈ V, ∀ t ∈ Ioo 0 1, (y, e (y, t)) ∈ C.E)
    (hμ : Cap.DefGraph C.S (C.E ∩ (V ×ˢ univ)) (singletonCoord ∘ reserveValue C j)) :
    let Q := fun z : Point C.m × ℝ ↦ (z.1, e z)
    Cap.DefGraph C.S D (C.qstar ∘ Q) ∧ Cap.DefGraph C.S D (C.Astar ∘ Q) ∧
    Cap.DefGraph C.S D (singletonCoord ∘ reserveValue C j ∘ Q) := by
  intro Q
  let A := Cap.pair '' D
  let p : ℕ+ := ⟨C.m.val + 1, Nat.succ_pos _⟩
  let b := Q ∘ readPair
  have hy : C.S.DefMap A (fstCoord C.m 1) := base_projection C.toProfile hd
  have he' : C.S.DefScalar A (e ∘ readPair) :=
    C.S.defMap_subset p.pos one_pos (graph_iff.mp he) hd (image_mono hs)
  have hb := ChainRule.parameter_def C.toProfile (p := p) (b := b) hy he' (fun _ _ ↦ rfl)
  have hm : MapsTo b A (C.E ∩ (V ×ˢ univ)) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [show b (Cap.pair z) = Q z by simp [b, read_pair]]
    exact ⟨hl _ (hs hz).1 _ (hs hz).2, (hs hz).1, mem_univ _⟩
  have hm' := hm.mono_right inter_subset_left
  have hq := ChainRule.selected_def C.toProfile (p := p) (b := b) C.definitions.2.1 hb hm'
  have hA := ChainRule.selected_def C.toProfile (p := p) (b := b) C.definitions.2.2.1 hb hm'
  refine ⟨graph_iff.mpr hq, graph_iff.mpr hA, graph_iff.mpr ?_⟩
  have h := RankAux.compose_def p.pos hb (graph_iff.mp hμ)
    (fun _ hx ↦ mem_image_of_mem _ (hm hx))
  have heq : ((singletonCoord ∘ reserveValue C j) ∘ readPair) ∘ (Cap.pair ∘ b) =
      (singletonCoord ∘ reserveValue C j ∘ Q) ∘ readPair := by
    funext x
    simp only [Function.comp_apply, read_pair, b]
  exact (congrArg (C.S.DefMap A) heq).mp h

#print axioms label_graphs

/-- Lemma 6.5 (lem:return-work, eq:return-speed). Positivity follows
from the derivative identity. Cancel no possibly vanishing label. -/
theorem reserve_pos {y : Point C.m} {E a t : ℝ} (ht : 0 < t)
    (he : t = C.a y * a * reserveValue C j (y, E)) :
    0 < reserveValue C j (y, E) := by
  have h : 0 ≤ reserveValue C j (y, E) := Real.sqrt_nonneg _
  refine h.lt_of_ne (fun h0 ↦ ?_)
  rw [← h0, mul_zero] at he
  exact ht.ne he.symm

#print axioms reserve_pos

end DefinableGradient.Return.DiskWork
