module

public import DefinableGradient.EnergyBandsDerivative
public import DefinableGradient.JetRow

/-! # Definability and regularity of the two signed pairings -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

open Choice

/-- Lemma 3.25 (lem:bands). Packed coordinates preserve the graph on
the exact open domain, without taking its closure. -/
theorem graph_iff {m n : ℕ} {S : OMinimal} {B : Set (Point m × ℝ)}
    {f : Point m × ℝ → Point n} :
    Cap.DefGraph S B f ↔ S.DefMap (Cap.pair '' B) (f ∘ readPair) := by
  unfold DefMap
  rw [image_image]
  simp only [Function.comp_apply,read_pair]
  rfl

/-- Lemma 3.25 (lem:bands). The base projection is definable on each
encoded band. -/
theorem base_projection (hd : C.S.DefSet (Cap.pair '' B)) :
    C.S.DefMap (Cap.pair '' B) (fstCoord C.m 1) := by
  have hN := Nat.add_pos_left (Nat.succ_pos C.m.val) C.m.val
  have hu : Tuple (fun i ↦ fstCoord C.m 1 (fstCoord (C.m.val+1) C.m.val i)) :=
    fun j ↦ first _ _ (j.castAdd 1)
  apply map_of_test
  exact ((first _ _).mem hN (Nat.succ_pos _) hd).conj ((second _ _).eq hu C.S)

/-- Lemma 3.25 (lem:bands). Both g and ℓ use the signed pairing of
the difference of definable vector functions. -/
theorem signed_def {d k : ℕ} {S : OMinimal} {W : Set (Point d)}
    {f g : Point d → Point k} (hd : 0 < d) (hk : 0 < k)
    (hf : S.DefMap W f) (hg : S.DefMap W g) (ε : Point k) :
    S.DefScalar W (fun z ↦ ⟪ε, f z - g z⟫) := by
  let x := fstCoord d 1
  let r := fun z ↦ last d 1 z 0
  have h : Test S (fun z ↦ ∃ u v : Point k, (x z ∈ W ∧ u = f (x z)) ∧
      (x z ∈ W ∧ v = g (x z)) ∧ r z = ⟪ε,u-v⟫) := by
    apply exists_point (Nat.succ_pos _) hk
    apply exists_point (Nat.add_pos_right _ hk) hk
    have hN := Nat.add_pos_right (d + 1 + k) hk
    have hu := (second (d+1) k).lift k
    have hv := second (d+1+k) k
    have hx := ((first d 1).lift k).lift k
    have hε : Tuple (fun _ : Point (d+1+k+k) ↦ ε) := fun _ ↦ Formula.const _
    exact (graph hf hN hd hx hu).conj ((graph hg hN hd hx hv).conj
      ((((second d 1 0).lift k).lift k).eq (ProfileJet.inner_term hε (hu.sub hv)) S))
  apply scalar_of_test
  apply iff_test h
  intro z
  exact ⟨fun ⟨_,_,⟨hz,rfl⟩,⟨_,rfl⟩,hr⟩ ↦ ⟨hz,hr⟩,
    fun ⟨hz,hr⟩ ↦ ⟨_,_,⟨hz,rfl⟩,⟨hz,rfl⟩,hr⟩⟩

/-- Lemma 3.25 (lem:bands, eq:band-coordinate). The height and
endpoint increment are definable and C² on their respective domains. -/
theorem signed_maps (ε : Point C.k) (hs : B ⊆ C.E) (hd : C.S.DefSet (Cap.pair '' B))
    (hm : ∀ z ∈ B, z.1 ∈ V) (hf : ContDiffOn ℝ 2 C.f B)
    (hl : ContDiffOn ℝ 2 l V) (hld : C.S.DefMap V l)
    (hu : ContDiffOn ℝ 2 u V) (hud : C.S.DefMap V u) :
    ContDiffOn ℝ 2 (height C ε l) B ∧
    C.S.DefScalar (Cap.pair '' B) (height C ε l ∘ readPair) ∧
    ContDiffOn ℝ 2 (span C ε l u) V ∧ C.S.DefScalar V (span C ε l u) := by
  have hσ : ContDiffOn ℝ 2 C.σ B :=
    hf.fst.congr fun _ hz ↦ (congrArg Prod.fst (C.selected _ (hs hz))).symm
  have hσd := C.S.defMap_subset (Nat.succ_pos _) C.k.pos
    (graph_iff.mp C.definitions.1) hd (image_mono hs)
  have hld' := RankAux.compose_def C.m.pos (base_projection C hd) hld (by
    rintro _ ⟨z,hz,rfl⟩
    rw [Cap.pair,fstCoord_concat]
    exact hm _ hz)
  exact ⟨(innerSL ℝ ε).contDiff.comp_contDiffOn (hσ.sub (hl.comp contDiffOn_fst hm)),
    signed_def (Nat.succ_pos _) C.k.pos hσd hld' ε,
    (innerSL ℝ ε).contDiff.comp_contDiffOn (hu.sub hl),signed_def C.m.pos C.k.pos hud hld ε⟩

#print axioms graph_iff
#print axioms base_projection
#print axioms signed_def
#print axioms signed_maps

end DefinableGradient.Levels.EnergyBands
