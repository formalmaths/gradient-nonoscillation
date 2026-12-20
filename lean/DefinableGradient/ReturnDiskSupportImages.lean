module

public import DefinableGradient.ReturnDiskChainOriginal
public import DefinableGradient.GraphWall

/-! # The support of the work density -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {V : Set (Point C.m)} {r : ℕ}
  {μ : Point C.m × ℝ → ℝ} {e : Fin r → Point C.m × ℝ → ℝ}
  {D : Fin r → Set (Point C.m × ℝ)}
local notation "T₀" => Ioo (0 : ℝ) 1

open scoped Classical in
/-- Lemma 6.5 (lem:return-work, eq:return-h). The reciprocal cost
on the union of the selected label images and zero elsewhere. -/
def workDensity (μ : Point C.m × ℝ → ℝ) (e : Fin r → Point C.m × ℝ → ℝ)
    (D : Fin r → Set (Point C.m × ℝ)) (z : Point C.m × ℝ) : ℝ :=
  if z ∈ ⋃ i, (fun x ↦ (x.1, e i x)) '' D i then (C.a z.1 * μ z)⁻¹ else 0

local notation "P₀" => (⋃ i, (fun x : Point C.m × ℝ ↦ (Prod.fst x, e i x)) '' D i)

/-- Lemma 6.5 (lem:return-work, eq:return-h). Positive density gives
an actual label on one of the smooth domains. -/
theorem workDensity_pos {y : Point C.m} {E : ℝ} (h : 0 < workDensity C μ e D (y, E)) :
    ∃ i t, (y, t) ∈ D i ∧ E = e i (y, t) ∧ workDensity C μ e D (y, E) = (C.a y * μ (y, E))⁻¹ := by
  have hp : (y,E) ∈ P₀ := by
    by_contra hn
    simp only [workDensity,hn,↓reduceIte] at h
    exact h.false
  obtain ⟨i,⟨x,t⟩,ht,hxy⟩ := mem_iUnion.mp hp
  obtain ⟨hx,he⟩ := Prod.mk.inj hxy
  change x = y at hx
  subst x
  exact ⟨i,t,ht,he.symm,by simp only [workDensity,hp,↓reduceIte]⟩

/-- Lemma 6.5 (lem:return-work, eq:return-h). Project the definable
graph of each label map on its smooth domain. The finite union of the
images is definable and lies in the restricted levels. -/
theorem support_def (hs : ∀ i, D i ⊆ V ×ˢ T₀)
    (hd : ∀ i, DefProduct C.S (D i))
    (hm : ∀ i, ∀ y ∈ V, ∀ t ∈ T₀, (y, e i (y, t)) ∈ C.E)
    (he : ∀ i, Cap.DefGraph C.S (V ×ˢ T₀) (singletonCoord ∘ e i)) :
    DefProduct C.S P₀ ∧ P₀ ⊆ C.E ∩ (V ×ˢ univ) := by
  let Q := fun i (x : Point C.m × ℝ) ↦ (x.1,e i x)
  let p : ℕ+ := ⟨C.m.val+1,Nat.succ_pos _⟩
  have hq (i : Fin r) : DefProduct C.S (Q i '' D i) := by
    have hg : C.S.DefScalar (Cap.pair '' D i) (e i ∘ readPair) :=
      C.S.defMap_subset (Nat.succ_pos _) one_pos
        (graph_iff.mp (he i)) (hd i) (image_mono (hs i))
    have hp := ChainRule.parameter_def C.toProfile (p := p) (b := Q i ∘ readPair)
      (base_projection C.toProfile (hd i)) hg (fun _ _ ↦ rfl)
    have hh : C.S.DefSet ((Cap.pair ∘ Q i ∘ readPair) '' (Cap.pair '' D i)) :=
      LowerGraph.image_def p.pos p.pos hp
    rw [image_image] at hh
    unfold DefProduct
    rw [image_image]
    simpa only [Function.comp_apply,Choice.read_pair] using! hh
  constructor
  · unfold DefProduct
    rw [image_iUnion]
    apply iff_test (Test.ex (fun i x ↦ x ∈ Cap.pair '' (Q i '' D i)) hq)
    exact fun _ ↦ mem_iUnion.symm
  · intro z hz
    obtain ⟨i,⟨y,t⟩,ht,rfl⟩ := mem_iUnion.mp hz
    exact ⟨hm i y (hs i ht).1 t (hs i ht).2,(hs i ht).1,mem_univ _⟩

#print axioms workDensity
#print axioms workDensity_pos
#print axioms support_def

end DefinableGradient.Return.DiskWork
