module

public import DefinableGradient.ReturnCentralRootSmooth

/-! # A definable test for the implicit equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum Levels EnergyBands Choice

variable {m : ℕ} {S : OMinimal} {P D : Set (Point m × ℝ)} {ρ : ℝ}
  {H : (Point m × ℝ) × ℝ → ℝ} {e : Point m × ℝ → ℝ} {E : Set (Point m)}

/-- Lemma 6.4 (nri:central, eq:central-domain). Linear coordinates for
the three blocks in DefHeight, in manuscript order. -/
def tripleSplit (m : ℕ) : Point (m+1+1) ≃L[ℝ] (Point m × ℝ) × ℝ :=
  (Cover.patchSplit (m+1)).trans
    ((Cover.patchSplit m).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

/-- Lemma 6.4 (nri:central, eq:central-domain). The graph convention
for three blocks is the usual graph on the packed domain. -/
theorem height_iff {q : ℕ} {A : Set ((Point m × ℝ) × ℝ)}
    {f : (Point m × ℝ) × ℝ → Point q} :
    DefHeight S A f ↔ S.DefMap ((tripleSplit m).symm '' A) (f ∘ tripleSplit m) := by
  unfold DefMap
  rw [image_image]
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Lemma 6.4 (nri:central, eq:central-root). Express the root condition
as a quantified equality of the two definable scalar values, on their
exact graph domains. -/
theorem root_test (hd : DefProduct S D) (hs : D ⊆ E ×ˢ Ioo 0 1)
    (hed : Cap.DefGraph S (E ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hHd : DefHeight S (P ×ˢ Ioo 0 ρ) (singletonCoord ∘ H)) :
    let x := fun t ↦ tripleSplit m (fstCoord (m+1+1) 1 t)
    let s := fun t ↦ last (m+1+1) 1 t 0
    Test S (fun t ↦ (x t).1 ∈ P ∧ ((x t).1.1,(x t).2) ∈ D ∧ s t ∈ Ioo 0 ρ ∧
      H ((x t).1,s t) = e ((x t).1.1,(x t).2)) := by
  intro x s
  let d := m+1+1+1
  let y := fun t ↦ ((x t).1.1,(x t).2)
  let u := fun t ↦ ((x t).1,s t)
  let v := fun t ↦ Cap.pair (y t)
  let w := fun t ↦ (tripleSplit m).symm (u t)
  have hl : Tuple (fun t ↦ (x t).1.1) := fun i ↦
    first (m+1+1) 1 ((i.castAdd 1).castAdd 1)
  have hr : Term (fun t ↦ (x t).1.2) := first (m+1+1) 1 (((0 : Fin 1).natAdd m).castAdd 1)
  have ht : Term (fun t ↦ (x t).2) := first (m+1+1) 1 ((0 : Fin 1).natAdd (m+1))
  have hv : Tuple v := hl.cat ht.single
  have hw : Tuple w := (hl.cat hr.single).cat (second (m+1+1) 1 0).single
  have he' : S.DefScalar (Cap.pair '' (E ×ˢ Ioo 0 1)) (e ∘ readPair) := graph_iff.mp hed
  have hH' : S.DefScalar ((tripleSplit m).symm '' (P ×ˢ Ioo 0 ρ))
      (H ∘ tripleSplit m) := height_iff.mp hHd
  have h : Test S (fun t ↦ v t ∈ Cap.pair '' D ∧ ∃ a : ℝ,
      (v t ∈ Cap.pair '' (E ×ˢ Ioo 0 1) ∧ a = e (readPair (v t))) ∧
      (w t ∈ (tripleSplit m).symm '' (P ×ˢ Ioo 0 ρ) ∧ a = H (tripleSplit m (w t)))) := by
    refine (hv.mem (Nat.succ_pos _) (Nat.succ_pos _) hd).conj ?_
    apply exists_real (Nat.succ_pos _)
    exact (scalar he' (Nat.succ_pos _) (Nat.succ_pos _) (hv.lift 1) (second d 1 0)).conj
      (scalar hH' (Nat.succ_pos _) (Nat.succ_pos _) (hw.lift 1) (second d 1 0))
  apply iff_test h
  intro t
  have hi : Function.Injective (Cap.pair (n := m)) :=
    Function.LeftInverse.injective (show Function.LeftInverse readPair Cap.pair from read_pair)
  simp only [v,w,hi.mem_set_image,read_pair,(tripleSplit m).symm.injective.mem_set_image,
    ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨fun ⟨hD,_,⟨_,rfl⟩,⟨hP,hρ⟩,h⟩ ↦ ⟨hP,hD,hρ,h.symm⟩,
    fun ⟨hP,hD,hρ,h⟩ ↦ ⟨hD,_,⟨hs hD,rfl⟩,⟨hP,hρ⟩,h.symm⟩⟩

#print axioms tripleSplit
#print axioms height_iff
#print axioms root_test

end DefinableGradient.Return.Central
