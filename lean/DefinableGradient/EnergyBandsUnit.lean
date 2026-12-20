module

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import DefinableGradient.EnergyBandsProduct

/-! # Unit identity for the selected profile on each band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:band-unit, eq:band-chain). Apply the
differential to the unit direction of the second coordinate. -/
theorem vertical {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {F : Point m × ℝ → E} {y : Point m} {t : ℝ}
    (hd : DifferentiableAt ℝ F (y, t)) :
    fderiv ℝ F (y, t) (0, 1) = deriv (fun r ↦ F (y, r)) t :=
  (hd.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t y) (hasDerivAt_id' t))).deriv.symm

/-- Lemma 3.25 (lem:bands). The projection onto the energy is definable
on the entire open band. -/
theorem energy_def (hd : C.S.DefSet (Cap.pair '' B)) :
    Cap.DefGraph C.S B (singletonCoord ∘ Prod.snd) := by
  let m := C.m.val
  have ht : C.S.DefMap (Cap.pair '' B) (last m 1) := by
    apply map_of_test
    have hy : Tuple (fun z ↦ last m 1 (fstCoord (m+1) 1 z)) :=
      fun j ↦ first (m+1) 1 (j.natAdd m)
    exact ((first _ _).mem (Nat.succ_pos _) (Nat.succ_pos _) hd).conj
      ((second _ _).eq hy C.S)
  unfold DefMap at ht
  rw [image_image] at ht
  simp only [Cap.pair,m,last_concat] at ht
  exact ht

/-- Lemma 3.25 (lem:bands, eq:band-unit). Take e(y, E)=E and b the
identity in Lemma 3.23. This is the unit identity at every band point. -/
theorem band_unit (hs : B ⊆ C.E) (ho : IsOpen B) (hd : C.S.DefSet (Cap.pair '' B))
    (hf : ContDiffOn ℝ 2 C.f B) {y : Point C.m} {E : ℝ} (h : (y, E) ∈ B) :
    1 = C.a y * ⟪C.Astar (y, E), deriv (fun r ↦ C.σ (y, r)) E⟫ := by
  have hp : ContDiffOn ℝ 2 C.σ B :=
    hf.fst.congr fun _ hz ↦ (congrArg Prod.fst (C.selected _ (hs hz))).symm
  have hh := product_chain C (e := Prod.snd) ho hd contDiffOn_snd (energy_def C hd)
    (fun _ hz ↦ hs hz) hf _ h (0,1)
  change fderiv ℝ (@Prod.snd (Point C.m) ℝ) (y, E) (0,1) =
    ⟪C.qstar (y, E),(0 : Point C.m)⟫ + C.a y * ⟪C.Astar (y, E),fderiv ℝ C.σ (y, E) (0,1)⟫ at hh
  rw [vertical (differentiableAt_snd (p := (y, E))),
    vertical ((hp.contDiffAt (ho.mem_nhds h)).differentiableAt (by norm_num)),
    inner_zero_right,zero_add] at hh
  simpa using hh

#print axioms vertical
#print axioms energy_def
#print axioms band_unit

end DefinableGradient.Levels.EnergyBands
