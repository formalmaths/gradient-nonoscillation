module

public import DefinableGradient.EnergyBandsInverseDef

/-! # Profile smoothness, definability and speed after the energy change -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}
variable {e : Point C.m × ℝ → ℝ}

/-- Lemma 3.25 (lem:bands, it:band-functions, it:band-triple).
Substitution of the increasing coordinate into the selected triple
and its position. -/
theorem profile_data (hv : C.S.DefSet V)
    (he : ContDiffOn ℝ 2 e (V ×ˢ Ioo (0 : ℝ) 1))
    (hd : Cap.DefGraph C.S (V ×ˢ Ioo (0 : ℝ) 1) (singletonCoord ∘ e))
    (hs : B ⊆ C.E) (hf : ContDiffOn ℝ 2 C.f B)
    (hm : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ B) :
    let D := V ×ˢ Ioo (0 : ℝ) 1
    let σ := fun z ↦ C.σ (z.1, e z)
    ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e z)) D ∧
    ContDiffOn ℝ 2 σ D ∧ MapsTo σ D C.K ∧ Cap.DefGraph C.S D σ := by
  let D := V ×ˢ Ioo (0 : ℝ) 1
  let p : ℕ+ := ⟨C.m.val + 1,Nat.succ_pos _⟩
  let b := fun z : Point C.m × ℝ ↦ (z.1,e z)
  have hc : ContDiffOn ℝ 2 (C.f ∘ b) D := hf.comp (contDiffOn_fst.prodMk he) hm
  have hσ : ContDiffOn ℝ 2 (C.σ ∘ b) D :=
    hc.fst.congr fun z hz ↦ (congrArg Prod.fst (C.selected _ (hs (hm z hz)))).symm
  have hE : MapsTo b D C.E := fun z hz ↦ hs (hm z hz)
  refine ⟨hc,hσ,C.definitions.2.2.2.1.comp hE,graph_iff.mpr ?_⟩
  have he' : C.S.DefScalar (Cap.pair '' D) (e ∘ Choice.readPair) := graph_iff.mp hd
  have hb := ChainRule.parameter_def C (p := p) (b := b ∘ Choice.readPair)
    (base_projection C (unit_domain C.m.pos hv)) he' (fun _ _ ↦ rfl)
  apply ChainRule.selected_def C (p := p) C.definitions.1 hb
  rintro _ ⟨z,hz,rfl⟩
  change b (Choice.readPair (Cap.pair z)) ∈ C.E
  rw [Choice.read_pair]
  exact hE hz

/-- Lemma 3.25 (lem:bands, eq:band-speed). The chain rule gives
the new speed, which is at most ℓ by the original speed comparison. -/
theorem speed {g : Point C.m × ℝ → ℝ} {y : Point C.m} {v L : ℝ}
    (ho : IsOpen B) (hs : B ⊆ C.E) (hf : ContDiffOn ℝ 2 C.f B) (hm : (y, e (y, v)) ∈ B)
    (he : DifferentiableAt ℝ (fun t ↦ e (y, t)) v)
    (hp : 0 < deriv (fun t ↦ e (y, t)) v)
    (hd : deriv (fun t ↦ e (y, t)) v = (deriv (fun t ↦ g (y, t)) (e (y, v)))⁻¹ * L)
    (hg : 0 < deriv (fun t ↦ g (y, t)) (e (y, v)))
    (hb : ‖deriv (fun t ↦ C.σ (y, t)) (e (y, v))‖ ≤ deriv (fun t ↦ g (y, t)) (e (y, v))) :
    ‖deriv (fun t ↦ C.σ (y, e (y, t))) v‖ ≤ L := by
  have hc : ContDiffOn ℝ 2 C.σ B :=
    hf.fst.congr fun _ hz ↦ (congrArg Prod.fst (C.selected _ (hs hz))).symm
  have hσ : DifferentiableAt ℝ (fun t ↦ C.σ (y,t)) (e (y,v)) :=
    ((hc.contDiffAt (ho.mem_nhds hm)).differentiableAt (by norm_num)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have h := (hσ.hasDerivAt.scomp v he.hasDerivAt).deriv
  rw [Function.comp_def] at h
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans_eq ?_
  rw [hd,mul_comm, mul_inv_cancel_left₀ hg.ne']

#print axioms profile_data
#print axioms speed

end DefinableGradient.Levels.EnergyBands
