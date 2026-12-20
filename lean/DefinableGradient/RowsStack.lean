module

public import DefinableGradient.RowsCells

/-! # The packet with one leading zero and the selected blocks -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open WithLp
variable {m r d : ℕ} {S : OMinimal} {V : Set (Point m)}

/-- Lemma 3.10 (lem:rows), the output length 1 + rd, including r = 0. -/
def length (r d : ℕ) : ℕ+ := ⟨1 + r * d,Nat.add_pos_left one_pos _⟩

/-- Lemma 3.10 (lem:rows), the leading zero followed by r blocks of length d. -/
def stack (w : Fin r → Point d) : Point (1 + r * d) :=
  concatenate (0 : Point 1) (flatten (Matrix.of (fun l j ↦ w l j)))

/-- Lemma 3.10 (lem:rows), linear extraction of each component of the packet. -/
def extract (l : Fin r) : Point (1 + r * d) →L[ℝ] Point d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ block (last 1 (r * d) x) l
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

theorem extract_stack (w : Fin r → Point d) (l : Fin r) : extract l (stack w) = w l := by
  change block (last 1 (r * d) (stack w)) l = w l
  rw [stack,last_concat,block,unflat_flatten]
  rfl

/-- Lemma 3.10 (lem:rows), the sum of squares in the row-major coordinate order. -/
theorem blocks_sq (v : Point (r * d)) :
    ‖v‖^2 = ∑ i : Fin r, ‖block v i‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← (finProdFinEquiv (m := r) (n := d)).sum_comp
    (fun j ↦ ‖v j‖ ^ 2),Fintype.sum_prod_type]
  rfl

/-- Lemma 3.10 (lem:rows), a packet coordinate projection cannot increase length. -/
theorem extract_bound (x : Point (1 + r * d)) (l : Fin r) : ‖extract l x‖ ≤ ‖x‖ := by
  have hh : ‖last 1 (r * d) x‖ ≤ ‖x‖ :=
    (chart_second_bound _ _).trans_eq (congrArg norm (split_coords _))
  refine le_trans ?_ hh
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),blocks_sq]
  exact Finset.single_le_sum (f := fun i : Fin r ↦ ‖block (last 1 (r * d) x) i‖^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)

/-- Lemma 3.10 (lem:rows), stacking bounded data gives a bounded packet. -/
theorem stack_bound (w : Fin r → Point d) {K : ℝ} (h : ∀ l, ‖w l‖ ≤ K) :
    ‖stack w‖ ≤ Real.sqrt (r * K^2) := by
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),stack,Fourth.norm_cat,norm_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add,blocks_sq]
  refine le_trans (b := ∑ _ : Fin r, K^2) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  rw [block,unflat_flatten]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

/-- Lemma 3.10 (lem:rows), the joint definable graph of the selected pairs. -/
theorem stack_def (hm : 0 < m) (hd : S.DefSet V) {w : Fin r → Point m → Point d}
    (hw : ∀ l, S.DefMap V (w l)) : S.DefMap V (fun y ↦ stack (fun l ↦ w l y)) := by
  let p := 1 + r * d
  let y := first m p
  let x := last m p
  have ht := Nat.add_pos_left hm p
  have hf : Tuple (fun z ↦ fstCoord 1 (r * d) (x z)) := fun j ↦ second m p (j.castAdd (r * d))
  have hl : Tuple (fun z ↦ last 1 (r * d) (x z)) := fun j ↦ second m p (j.natAdd 1)
  have hz : Tuple (fun _ : Point (m + p) ↦ (0 : Point 1)) := fun _ ↦ Formula.const 0
  have h := (y.mem ht hm hd).conj ((hf.eq hz S).conj
    (Test.all _ (fun l ↦ graph (hw l) ht hm y (block_terms hl l))))
  apply map_of_test
  apply iff_test h
  intro z
  constructor
  · rintro ⟨hy,he,hb⟩
    refine ⟨hy,?_⟩
    let A := Matrix.of (fun l j ↦ w l (fstCoord m p z) j)
    have ha : unflat r d (last 1 (r * d) (x z)) = A := by
      ext l j
      exact congrArg (fun v : Point d ↦ v j) (hb l).2
    change x z = concatenate (0 : Point 1) (flatten A)
    exact (split_coords (n := 1) (m := r * d) (x z)).symm.trans
      (by rw [he,← ha,FrameCalc.flatten_decode])
  · rintro ⟨hy,he⟩
    change x z = _ at he
    rw [he]
    refine ⟨hy,by rw [stack,fstCoord_concat],fun l ↦ ⟨hy,?_⟩⟩
    exact extract_stack _ _

#print axioms length
#print axioms stack
#print axioms extract
#print axioms extract_stack
#print axioms blocks_sq
#print axioms extract_bound
#print axioms stack_bound
#print axioms stack_def

end DefinableGradient.NormalChart.Rows
