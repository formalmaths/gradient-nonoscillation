module

public import DefinableGradient.EnergyBandsMaps

/-! # Definable inverse on the open unit band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable {m : ℕ} {V : Set (Point m)} {a c L : Point m → ℝ}
  {B : Set (Point m × ℝ)} {g e : Point m × ℝ → ℝ}

open Choice
variable {S : OMinimal}

/-- Lemma 3.25 (lem:bands). The open unit interval over V in packed
coordinates. -/
theorem unit_domain (hm : 0 < m) (hv : S.DefSet V) :
    S.DefSet (Cap.pair '' (V ×ˢ Ioo (0 : ℝ) 1)) := by
  have ht := second m 1 0
  apply iff_test (((first m 1).mem (Nat.succ_pos _) hm hv).conj
    (((Formula.const 0).lt ht S).conj (ht.lt (Formula.const 1) S)))
  intro x
  constructor
  · exact fun hx ↦ ⟨readPair x,⟨hx.1,hx.2⟩,pair_read x⟩
  · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
    rw [Cap.pair,fstCoord_concat,last_concat]
    exact ⟨hy,ht⟩

/-- Lemma 3.25 (lem:bands, eq:band-coordinate). The graph is given
by the defining equation on the actual band. The proof uses uniqueness
only among the heights that belong to that band. -/
theorem inverse_def (hm : 0 < m) (hv : S.DefSet V) (hL : S.DefScalar V L)
    (hg : S.DefScalar (Cap.pair '' B) (g ∘ readPair))
    (hin : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ B)
    (he : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, ∀ E, (z.1, E) ∈ B → (g (z.1, E) = z.2 * L z.1 ↔ E = e z)) :
    Cap.DefGraph S (V ×ˢ Ioo (0 : ℝ) 1) (singletonCoord ∘ e) := by
  let d := m+1
  let y := fun z : Point (d+1) ↦ fstCoord m 1 (fstCoord d 1 z)
  let v := fun z : Point (d+1) ↦ last m 1 (fstCoord d 1 z) 0
  let E := fun z : Point (d+1) ↦ last d 1 z 0
  let D := V ×ˢ Ioo (0 : ℝ) 1
  have hy : Tuple y := fun j ↦ first d 1 (j.castAdd 1)
  have ht : Term v := first d 1 ((0 : Fin 1).natAdd m)
  have h : Test S (fun z ↦ fstCoord d 1 z ∈ Cap.pair '' D ∧ ∃ r : ℝ,
      (y z ∈ V ∧ r = L (y z)) ∧
      (Cap.pair (y z,E z) ∈ Cap.pair '' B ∧ v z * r = g (readPair (Cap.pair (y z,E z))))) := by
    apply ((first d 1).mem (Nat.succ_pos _) (Nat.succ_pos _) (unit_domain hm hv)).conj
    apply exists_real (Nat.succ_pos _)
    have hr := second (d+1) 1 0
    exact (scalar hL (Nat.succ_pos _) hm (hy.lift 1) hr).conj
      (scalar hg (Nat.succ_pos _) (Nat.succ_pos _)
        ((hy.cat (second d 1 0).single).lift 1) ((ht.lift 1).mul hr))
  apply graph_iff.mpr
  change S.DefScalar (Cap.pair '' D) (e ∘ readPair)
  apply scalar_of_test
  apply iff_test h
  intro z
  apply and_congr_right
  intro hz
  have hx : (y z,v z) ∈ D := by
    change readPair (fstCoord d 1 z) ∈ D
    obtain ⟨w,hw,hz⟩ := hz
    rw [← hz,read_pair]
    exact hw
  constructor
  · rintro ⟨_,⟨_,rfl⟩,⟨w,hw,heq⟩,hg⟩
    have he' := congrArg readPair heq
    rw [read_pair,read_pair] at he'
    subst w
    rw [read_pair] at hg
    exact (he _ hx _ hw).mp hg.symm
  · intro hz'
    change E z = e (y z,v z) at hz'
    have hb : (y z,E z) ∈ B := by rw [hz']; exact hin _ hx
    exact ⟨_,⟨hx.1,rfl⟩,mem_image_of_mem _ hb,
      by rw [read_pair]; exact ((he _ hx _ hb).mpr hz').symm⟩

#print axioms unit_domain
#print axioms inverse_def

end DefinableGradient.Levels.EnergyBands
