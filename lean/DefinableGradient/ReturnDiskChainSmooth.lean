module

public import DefinableGradient.ReturnCentralRadial
public import DefinableGradient.FrameSmooth
public import DefinableGradient.CoverExceptional
public import DefinableGradient.WorkOrderSelection

/-! # Smooth loci of the selected comparison triples -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {V : Set (Point C.m)} {e : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {D : Set (Point C.m × ℝ)}
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, eq:return-chain). Compose the selected
triple with the label map, then take the open C¹ locus of full dimension
in the encoded product. -/
theorem smooth_label (hv : V ∈ C.T) (ho : IsOpen V)
    (hd : Cap.DefGraph C.S (V ×ˢ T₀) (singletonCoord ∘ e))
    (hm : ∀ y ∈ V, ∀ t ∈ T₀, (y, e (y, t)) ∈ C.E) :
    ∃ A, Generic.Good C.S (Cap.pair '' (V ×ˢ T₀)) A ∧
      ContDiffOn ℝ 1 (fun z ↦ C.f (z.1, e z)) (Cap.pair ⁻¹' A) := by
  let B := V ×ˢ T₀
  let p : ℕ+ := ⟨C.m.val + 1,Nat.succ_pos _⟩
  let b := fun z : Point C.m × ℝ ↦ (z.1,e z)
  have hvd := (C.family.members _ hv).2
  have hB : C.S.DefSet (Cap.pair '' B) := unit_domain C.m.pos hvd
  have hBo : IsOpen (Cap.pair '' B) := (splitHomeo C.m).isOpenMap _ (ho.prod isOpen_Ioo)
  have he : C.S.DefScalar (Cap.pair '' B) (e ∘ Choice.readPair) := graph_iff.mp hd
  have hb := ChainRule.parameter_def C.toProfile (p := p) (b := b ∘ Choice.readPair)
    (base_projection C.toProfile hB) he (fun _ _ ↦ rfl)
  have hE : MapsTo (b ∘ Choice.readPair) (Cap.pair '' B) C.E := by
    rintro _ ⟨z,hz,rfl⟩
    rw [Function.comp_apply,Choice.read_pair]
    exact hm z.1 hz.1 z.2 hz.2
  have hf := ChainRule.selected_def C.toProfile (p := p)
    (g := triple ∘ C.f) C.definitions.2.2.2.2.1 hb hE
  obtain ⟨A,ha,hc⟩ := FrameSmooth.smooth p.pos (Nat.add_pos_left C.k.pos _) hBo hB hf 1
  refine ⟨A,ha,?_⟩
  have hp : ContDiff ℝ 1 (@Cap.pair C.m) := (Cover.patchSplit C.m).symm.contDiff
  have hc' : ContDiffOn ℝ 1 ((triple ∘ C.f) ∘ (b ∘ Choice.readPair)) A := by
    simpa only [Nat.cast_one] using! hc
  apply ((Choice.coordinates C.m C.k).contDiff.comp_contDiffOn
    (hc'.comp hp.contDiffOn (fun _ h ↦ h))).congr
  intro x _
  simp only [Function.comp_apply,Choice.read_pair,Choice.read_triple]
  rfl

#print axioms smooth_label

end DefinableGradient.Return.DiskWork
