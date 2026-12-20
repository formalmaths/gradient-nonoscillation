module

public import DefinableGradient.ReturnExclusionAtlasData

/-! # Component data on a common open base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-component-data). A run
from Lemma 5.2 is convex, independently of its endpoint flags. -/
theorem component_convex {a b : ℝ} (hab : a ≤ b) (u v : Bool) :
    Convex ℝ (Components.runImage a b u v) := by
  have hs : Components.runImage a b u v ⊆ Icc a b := by
    rintro x ((h|⟨rfl,_⟩)|⟨rfl,_⟩)
    · exact Ioo_subset_Icc_self h
    · exact left_mem_Icc.mpr hab
    exact right_mem_Icc.mpr hab
  rw [convex_iff_ordConnected,ordConnected_iff]
  intro x hx y hy _ z hz
  rcases hz.1.eq_or_lt with h|h
  · exact h ▸ hx
  rcases hz.2.eq_or_lt with h'|h'
  · exact h' ▸ hy
  exact Or.inl (Or.inl ⟨(hs hx).1.trans_lt h,h'.trans_le (hs hy).2⟩)

/-- Proposition 6.8 (prop:return, eq:return-component-data). The
graph of a run, including each of the two independently flagged
endpoints, is definable on the smaller base. -/
theorem component_def {m : ℕ} {S : OMinimal} {U W : Set (Point m)}
    {α β : Point m → ℝ} (hm : 0 < m) (hw : S.DefSet W) (hs : W ⊆ U)
    (ha : S.DefScalar U α) (hb : S.DefScalar U β) (u v : Bool)
    {I : Point m → Set ℝ} (hi : ∀ y ∈ U, I y = Components.runImage (α y) (β y) u v) :
    Return.DefProduct S {p : Point m × ℝ | p.1 ∈ W ∧ p.2 ∈ I p.1} := by
  let y := fstCoord m 1
  let t := fun z ↦ last m 1 z 0
  have hy := first m 1
  have ht := second m 1 0
  have hf (flag : Bool) : Test S (fun _ : Point (m+1+1+1) ↦ flag = true) := by
    cases flag
    · simpa using (Test.true_test S (m+1+1+1)).neg
    simpa using Test.true_test S (m+1+1+1)
  have h : Test S (fun z ↦ y z ∈ W ∧ ∃ a b : ℝ, (y z ∈ U ∧ a = α (y z)) ∧
      (y z ∈ U ∧ b = β (y z)) ∧ t z ∈ Components.runImage a b u v) := by
    apply (hy.mem (Nat.succ_pos _) hm hw).conj
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have a := (second (m+1) 1 0).lift 1
    have b := second (m+1+1) 1 0
    have w := (ht.lift 1).lift 1
    exact (scalar ha (Nat.succ_pos _) hm ((hy.lift 1).lift 1) a).conj
      ((scalar hb (Nat.succ_pos _) hm ((hy.lift 1).lift 1) b).conj
        ((((a.lt w S).conj (w.lt b S)).disj ((w.eq a S).conj (hf u))).disj
          ((w.eq b S).conj (hf v))))
  unfold Return.DefProduct
  apply iff_test h
  intro z
  constructor
  · rintro ⟨hz,_,_,⟨hu,rfl⟩,⟨_,rfl⟩,h⟩
    refine ⟨readPair z,⟨hz,?_⟩,pair_read z⟩
    change t z ∈ I (y z)
    rwa [hi _ hu]
  · rintro ⟨⟨x,E⟩,⟨hx,hE⟩,rfl⟩
    dsimp only [y,t,Cap.pair]
    rw [fstCoord_concat,last_concat]
    exact ⟨hx,α x,β x,⟨hs hx,rfl⟩,⟨hs hx,rfl⟩,hi x (hs hx) ▸ hE⟩

variable (D : CapData) {ν : Point D.C.k × ℝ}

/-- Proposition 6.8 (prop:return, eq:return-components and
eq:return-component-arc). Use Lemma 5.2 at the actual parameter
and restrict both the intervals and the arc assertion to any
smaller definable base. -/
theorem components (hν : ν ∈ D.parameters) :
    ∃ U ∈ D.C.polarFamily, IsOpen U ∧ ∃ (l : ℕ) (I : Fin l → Point (D.C.m+1) → Set ℝ),
      ∀ W ⊆ U, D.C.S.DefSet W →
      (∀ i, (∀ y ∈ W, (I i y).Nonempty ∧ Convex ℝ (I i y)) ∧
        Return.DefProduct D.C.S {p : Point (D.C.m+1) × ℝ | p.1 ∈ W ∧ p.2 ∈ I i p.1}) ∧
      (∀ y ∈ W, D.energies (D.capAt ν) y = ⋃ i, I i y) ∧
      ∀ J : Set ℝ, Convex ℝ J → J ⊆ times D.C W → J.Nonempty →
        MapsTo D.C.ω J (D.capAt ν) → ∃ i, ∀ t ∈ J, D.C.energy t ∈ I i (D.C.Q t) := by
  let B : CapData := ⟨D.C,D.L,ν.1,ν.2,hν.1,hν.2⟩
  obtain ⟨U,hU,ho,_,l,α,β,u,v,I,_,ha,hb,_,_,_,he,hi,_,harc⟩ := components_original B
  refine ⟨U,hU,ho,l,I,?_⟩
  intro W hs hw
  refine ⟨?_,fun y hy ↦ he y (hs hy),?_⟩
  · intro i
    refine ⟨fun y hy ↦ ?_,?_⟩
    · obtain ⟨hne,hle,h⟩ := hi y (hs hy) i
      exact ⟨hne,h.symm ▸ component_convex hle (u i) (v i)⟩
    have hl : 0 < l := Nat.zero_lt_of_lt i.isLt
    exact component_def (Nat.succ_pos _) hw hs
      (RankAux.coord_def (Nat.succ_pos _) hl ha i) (RankAux.coord_def (Nat.succ_pos _) hl hb i)
      (u i) (v i) (fun y hy ↦ (hi y hy i).2.2)
  · intro J hj ht
    exact harc J hj (fun _ h ↦ ⟨(ht h).1,hs (ht h).2⟩)

#print axioms component_convex
#print axioms component_def
#print axioms components

end DefinableGradient.Polar.Exclusion
