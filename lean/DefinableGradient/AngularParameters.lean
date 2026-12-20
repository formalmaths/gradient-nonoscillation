module

public import DefinableGradient.AngularViolation
public import DefinableGradient.FiberGerm

/-! # Parameters with bad radii accumulating at zero -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Cover

/-- Lemma 2.56 (nri:s2:angular), nri:s2:bad-radii. -/
def badRadii {k : ℕ+} (R A : ℝ) (G : Point k → ℝ) : Set (Point (1 + 1)) :=
  {z | (violations R A G z).Nonempty}

/-- Lemma 2.56 (nri:s2:angular), H as defined immediately after nri:s2:bad-radii. -/
def badParameters (R : ℝ) (E : Set (Point (1 + 1))) : Set (Point 1) :=
  {x | x 0 ∈ Ioo 0 1 ∧ (0 : ℝ) ∈ closure {r ∈ Ioo 0 R | concatenate x (singletonCoord r) ∈ E}}

/-- Lemma 2.56 (nri:s2:angular), epsilon form of the closure test for H. -/
theorem positive_closure {T : Set ℝ} (ht : T ⊆ Ioi 0) :
    (0 : ℝ) ∈ closure T ↔ ∀ e > (0 : ℝ), ∃ r ∈ Ioo 0 e, r ∈ T := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h e he
    obtain ⟨r,hr,hd⟩ := h e he
    have hp : 0 < r := ht hr
    exact ⟨r,⟨hp,by simpa [Real.dist_eq,abs_of_pos hp] using hd⟩,hr⟩
  · intro h e he
    obtain ⟨r,hr,ht'⟩ := h e he
    exact ⟨r,ht',by simpa [Real.dist_eq,abs_of_pos hr.1] using hr.2⟩

/-- Lemma 2.56 (nri:s2:angular). Project E, test closure at zero in each fiber,
then restrict E to the interior of H. -/
theorem bad_parameters_def {S : OMinimal} {k : ℕ+} {R A : ℝ} {G : Point k → ℝ}
    (hY : Fibers S (violations R A G)) :
    let E := badRadii R A G
    let H := badParameters R E
    let U := interior H
    let Q := {z ∈ E | fstCoord 1 1 z ∈ U ∧ last 1 1 z 0 ∈ Ioo 0 R}
    S.DefSet E ∧ S.DefSet H ∧ IsOpen U ∧ S.DefSet U ∧ dimension (H \ U) < (1 : EReal) ∧
      S.DefSet Q ∧ (∀ x ∈ U, (0 : ℝ) ∈ closure {r ∈ Ioi (0 : ℝ) |
        concatenate x (singletonCoord r) ∈ Q}) ∧
      ∃ v, S.DefMap Q v ∧ ∀ z ∈ Q, v z ∈ violations R A G z := by
  dsimp only
  let E := badRadii R A G
  let H := badParameters R E
  let U := interior H
  let Q := {z ∈ E | fstCoord 1 1 z ∈ U ∧ last 1 1 z 0 ∈ Ioo 0 R}
  have hE : S.DefSet E := exists_point (by decide : 0 < 1 + 1) k.pos hY
  let x := (first 1 1).lift 1
  let r := second 2 1 0
  let e := (second 1 1 0).lift 1
  have ht := exists_real (by decide : 0 < 2)
    (P := fun z t ↦ t ∈ Ioo 0 (last 1 1 z 0) ∧ t ∈ Ioo 0 R ∧
      concatenate (fstCoord 1 1 z) (singletonCoord t) ∈ E)
    ((((Formula.const 0).lt r S).conj (r.lt e S)).conj ((r.inSet S (convex_Ioo 0 R)).conj
      ((x.cat r.single).mem (by decide) (by decide) hE)))
  have hH : S.DefSet H := by
    apply iff_test (((coord 0).inSet S (convex_Ioo 0 1)).conj (all_reals one_pos
      (P := fun x e ↦ 0 < e → ∃ t ∈ Ioo 0 e, t ∈ Ioo 0 R ∧
        concatenate x (singletonCoord t) ∈ E)
      (both ((Formula.const 0).lt (second 1 1 0) S) ht)))
    intro b
    exact and_congr_right fun _ ↦ (positive_closure
      (T := {r ∈ Ioo 0 R | concatenate b (singletonCoord r) ∈ E}) (fun _ ht ↦ ht.1.1)).symm
  have hU := S.interior_def hH
  have hQ : S.DefSet Q := (show Test S (fun z ↦ z ∈ E) from hE).conj
    (((first 1 1).mem (by decide) one_pos hU).conj ((second 1 1 0).inSet S (convex_Ioo 0 R)))
  have hs : dimension (H \ interior H) < (1 : EReal) := by
    have hi := dimension_diff_interior_lt (m := ⟨1,one_pos⟩) H
    change dimension (H \ interior H) < ((1 : ℕ) : EReal) at hi
    rwa [Nat.cast_one] at hi
  refine ⟨hE,hH,isOpen_interior,hU,hs,hQ,?_,
    hY.choice (by decide) k.pos hQ (fun z hz ↦ hz.1)⟩
  intro b hb
  have hcl := (show b ∈ H from interior_subset hb).2
  apply closure_mono _ hcl
  intro t ht
  exact ⟨ht.1.1,ht.2,by simpa only [fstCoord_concat] using hb,
    by simpa only [last_concat,singletonCoord,WithLp.ofLp_toLp] using ht.1⟩

#print axioms bad_parameters_def
end DefinableGradient.Barrier
