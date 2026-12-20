module

public import DefinableGradient.ReturnDiskChainCoordinate

/-! # A common base member for all smooth label domains -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {V : Set (Point C.m)} {e : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {D : Set (Point C.m × ℝ)}
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, eq:return-chain). Take a common
open base member for all labels. On each smooth definable domain the
level chain rule holds, and the omitted fibers are finite there. -/
theorem chain_domains {r : ℕ} {e : Fin r → Point C.m × ℝ → ℝ}
    {σ : Fin r → Point C.m × ℝ → Point C.k} (hv : V ∈ C.T) (ho : IsOpen V)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) (V ×ˢ T₀))
    (hd : ∀ i, Cap.DefGraph C.S (V ×ˢ T₀) (singletonCoord ∘ e i))
    (hm : ∀ i, ∀ y ∈ V, ∀ t ∈ T₀, (y, e i (y, t)) ∈ C.E)
    (hp : ∀ i, ∀ y ∈ V, ∀ t ∈ T₀, 0 < deriv (fun w ↦ e i (y, w)) t)
    (hσ : ∀ i, ∀ y ∈ V, ∀ t ∈ T₀, σ i (y, t) = C.σ (y, e i (y, t))) :
    ∃ X ∈ C.T, IsOpen X ∧ X ⊆ V ∧ ∃ D : Fin r → Set (Point C.m × ℝ), ∀ i,
      D i ⊆ V ×ˢ T₀ ∧ IsOpen (D i) ∧ DefProduct C.S (D i) ∧
      (∀ y ∈ X, {t ∈ T₀ | (y, t) ∉ D i}.Finite) ∧
      ∀ y t, (y, t) ∈ D i → Levels.Chain C.toProfile (e i) (σ i) y t (e i (y, t)) := by
  choose A ha D hs hD hdD hf hfin using fun i ↦ smooth_fibers C hv ho (hd i) (hm i)
  obtain ⟨X,hx,hX,hXV,hXA⟩ := WorkOrder.common C hv ho ha
  refine ⟨X,hx,hX,hXV,D,fun i ↦ ⟨hs i,hD i,hdD i,?_,?_⟩⟩
  · exact fun y hy ↦ hfin i y (hXA i hy)
  · exact label_chain C (he i) (hd i) (hm i) (hp i) (hσ i) (hs i) (hD i) (hdD i) (hf i)

#print axioms chain_domains

end DefinableGradient.Return.DiskWork
