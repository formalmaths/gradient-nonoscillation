module

public import DefinableGradient.CoverPlanePieces
public import DefinableGradient.CoverSeparated
public import DefinableGradient.CoverFiberUniform
public import DefinableGradient.DistanceTests

/-! # Removing the graphs of uniformly finite planar fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open Formula OMinimal Minimum
variable {S : OMinimal} {E : Set (Point 2)}

/-- Lemma 2.37 (pre:cover), scalar fiber over a base value. -/
def slice (E : Set (Point 2)) (x : ℝ) : Set ℝ :=
  {t | concatenate (singletonCoord x) (singletonCoord t) ∈ E}

/-- Lemma 2.37 (pre:cover). Strip one definably chosen point from every
nonempty vertical fiber. The remainder has a strictly smaller uniform bound. -/
theorem plane_sheets (hd : S.DefSet E) (hf : ∀ x, (slice E x).Finite)
    (N : ℕ) (hb : ∀ x, (slice E x).ncard ≤ N) : PlanePieces S E := by
  classical
  induction N generalizing E with
  | zero =>
    refine ⟨∅,finite_empty,by simp,?_⟩
    intro z hz
    have h : (slice E (z 0)).Nonempty := ⟨z 1,by
      change concatenate (n := 1) (m := 1) _ _ ∈ E
      rwa [plane_split]⟩
    exact ((ncard_pos (hf _)).mpr h).not_ge (hb _) |>.elim
  | succ N ih =>
    let P (x : Point 1) := {v : Point 1 | concatenate x v ∈ E}
    let D := fstCoord 1 1 '' E
    have hp : Fibers S P := by
      apply iff_test (P := fun z : Point 2 ↦ z ∈ E) hd
      intro z
      change z ∈ E ↔ concatenate (fstCoord 1 1 z) (last 1 1 z) ∈ E
      rw [split_coords]
    have hne : ∀ u ∈ D, (P u).Nonempty := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨last 1 1 z,by change concatenate (n := 1) (m := 1) _ _ ∈ E; rwa [split_coords]⟩
    obtain ⟨f,hf',hs⟩ := hp.choice one_pos one_pos (S.project (m := 1) hd) hne
    let G := (fun x ↦ concatenate x (f x)) '' D
    have hd' := S.difference hd (show S.DefSet G from hf')
    have hs' (x : ℝ) : slice (E \ G) x ⊆ slice E x := fun _ h ↦ h.1
    have hb' (x : ℝ) : (slice (E \ G) x).ncard ≤ N := by
      by_cases he : (slice E x).Nonempty
      · have hD : singletonCoord x ∈ D := by
          obtain ⟨v,hv⟩ := he
          exact ⟨concatenate _ (singletonCoord v),hv,fstCoord_concat _ _⟩
        let u := singletonCoord x
        have hfu : singletonCoord (f u 0) = f u := by
          ext i
          rw [Fin.fin_one_eq_zero i]
          rfl
        have hlt : slice (E \ G) x ⊂ slice E x := by
          apply (ssubset_iff_of_subset (hs' x)).mpr
          refine ⟨f u 0,?_,?_⟩
          · change concatenate u (singletonCoord (f u 0)) ∈ E
            rw [hfu]
            exact hs u hD
          · intro h
            exact h.2 ⟨u,hD,congrArg (concatenate u) hfu.symm⟩
        exact Nat.le_of_lt_succ ((ncard_lt_ncard hlt (hf x)).trans_le (hb x))
      · have he' := (hs' x).trans (not_nonempty_iff_eq_empty.mp he).subset
        simp [subset_empty_iff.mp he']
    refine (ih hd' (fun x ↦ (hf x).subset (hs' x)) hb').join (plane_graph hf') ?_
    intro z hz
    by_cases h : z ∈ G
    · exact Or.inr h
    · exact Or.inl ⟨hz,h⟩

/-- Lemma 2.37 (pre:cover), o-minimality gives a finite number of sheets
over the entire real axis when every fiber is finite. -/
theorem finite_slices (hd : S.DefSet E) (hf : ∀ x, (slice E x).Finite) : PlanePieces S E := by
  have h : S.DefSet {z : Point 2 | z 1 ∈ slice E (z 0)} := by
    simpa only [slice,mem_ofPred_eq,plane_split,ofPred_mem_eq] using hd
  obtain ⟨N,hN⟩ := planar_uniform h hf (planar_separated h hf) (planar_test h)
  exact plane_sheets hd hf N hN

/-- Lemma 2.37 (pre:cover), the finitely many exceptional vertical lines. -/
theorem exceptional_lines (S : OMinimal) {B : Set ℝ} (hb : B.Finite) :
    PlanePieces S {z : Point 2 | z 0 ∈ B} := by
  let L (x : ℝ) := {z : Point 2 | z 0 = x}
  refine ⟨L '' B,hb.image _,?_,fun z hz ↦ ⟨L (z 0),mem_image_of_mem L hz,rfl⟩⟩
  rintro _ ⟨x,_,rfl⟩
  refine ⟨(coord 0).eq (Formula.const x) S,Or.inr ?_⟩
  intro u hu v hv
  change u 0 = x at hu
  change v 0 = x at hv
  rw [hu,hv,sub_self,abs_zero]
  exact abs_nonneg _

#print axioms slice
#print axioms plane_sheets
#print axioms finite_slices
#print axioms exceptional_lines

end DefinableGradient.Cover
