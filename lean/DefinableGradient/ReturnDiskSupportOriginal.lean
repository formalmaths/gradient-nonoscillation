module

public import DefinableGradient.ReturnDiskSupportReciprocal

/-! # Definability of the work density at every energy -/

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

local notation "P₀" => (⋃ i, (fun x : Point C.m × ℝ ↦ (Prod.fst x, e i x)) '' D i)

/-- Lemma 6.5 (lem:return-work, eq:return-h). Join the graph of the
reciprocal on the label images to the zero graph on their complement
in the entire cylinder over V. -/
theorem workDensity_def (hv : V ∈ C.T)
    (hμ : Cap.DefGraph C.S (C.E ∩ (V ×ˢ univ)) (singletonCoord ∘ μ)) (hs : ∀ i, D i ⊆ V ×ˢ T₀)
    (hd : ∀ i, DefProduct C.S (D i))
    (hm : ∀ i, ∀ y ∈ V, ∀ t ∈ T₀, (y, e i (y, t)) ∈ C.E)
    (he : ∀ i, Cap.DefGraph C.S (V ×ˢ T₀) (singletonCoord ∘ e i)) :
    Cap.DefGraph C.S (V ×ˢ univ) (singletonCoord ∘ workDensity C μ e D) := by
  let P := P₀
  let B := V ×ˢ (univ : Set ℝ)
  obtain ⟨hp,hsub⟩ := support_def C hs hd hm he
  have hf := reciprocal_def C hv hμ hp hsub
  have hsB : Cap.pair '' P ⊆ Cap.pair '' B := image_mono (hsub.trans inter_subset_right)
  have hb : C.S.DefSet (Cap.pair '' B) := by
    apply iff_test ((first C.m 1).mem (Nat.succ_pos _) C.m.pos (C.family.members _ hv).2)
    intro z
    constructor
    · exact fun h ↦ ⟨readPair z,⟨h,mem_univ _⟩,pair_read z⟩
    · rintro ⟨z,hz,rfl⟩
      rw [Cap.pair,fstCoord_concat]
      exact hz.1
  have hx (x) : x ∈ Cap.pair '' P ↔ readPair x ∈ P := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [read_pair]
    · exact fun h ↦ ⟨_,h,pair_read x⟩
  let m := C.m.val+1
  have hm₀ := Nat.succ_pos C.m.val
  have hm₁ := Nat.succ_pos m
  apply graph_iff.mpr
  change C.S.DefScalar (Cap.pair '' B) (workDensity C μ e D ∘ readPair)
  apply scalar_of_test
  apply iff_test ((scalar hf hm₁ hm₀ (first m 1) (second m 1 0)).disj
    (((first m 1).mem hm₁ hm₀ (C.S.difference hb hp)).conj
      ((second m 1 0).eq (Formula.const 0) C.S)))
  intro z
  let x := fstCoord m 1 z
  let t := Formula.last m 1 z 0
  change (x ∈ Cap.pair '' P ∧ t = (C.a (readPair x).1 * μ (readPair x))⁻¹) ∨
    (x ∈ Cap.pair '' B \ Cap.pair '' P ∧ t = 0) ↔
    (x ∈ Cap.pair '' B ∧ t = workDensity C μ e D (readPair x))
  unfold workDensity
  split_ifs with hP
  · have h := (hx x).mpr hP
    simp [h,hsB h]
  · have h := mt (hx x).mp hP
    simp [h]

#print axioms workDensity_def

end DefinableGradient.Return.DiskWork
