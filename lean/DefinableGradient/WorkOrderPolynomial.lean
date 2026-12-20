module

public import DefinableGradient.WorkOrderRegular

/-! # Polynomial operations in the density denominator -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m b k n : ℕ} {S : OMinimal} {D : Set (Point m)}

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
Substitute two definable maps in the polynomial operations of the
denominator, in particular a matrix action or a squared norm. -/
theorem binary_map {q : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    {f : Point m → Point k} {g : Point m → Point n}
    (hf : S.DefMap D f) (hg : S.DefMap D g) (P : Point k → Point n → Point q)
    (hP : ∀ {l : ℕ} {x : Point l → Point k} {y : Point l → Point n},
      Tuple x → Tuple y → Tuple (fun z ↦ P (x z) (y z))) :
    S.DefMap D (fun x ↦ P (f x) (g x)) := by
  let x := fstCoord m q
  let t := last m q
  have h : Test S (fun z ↦ ∃ u v, (x z ∈ D ∧ u = f (x z)) ∧
      (x z ∈ D ∧ v = g (x z)) ∧ t z = P u v) := by
    apply exists_point (Nat.add_pos_left hm _) hk
    apply exists_point (Nat.add_pos_right _ hk) hn
    have hN := Nat.add_pos_right (m+q+k) hn
    have hx := ((first m q).lift k).lift n
    have hu := (second (m+q) k).lift n
    have hv := second (m+q+k) n
    exact (graph hf hN hm hx hu).conj ((graph hg hN hm hx hv).conj
      ((((second m q).lift k).lift n).eq (hP hu hv) S))
  apply map_of_test
  apply iff_test h
  intro z
  exact ⟨fun ⟨_,_,⟨hz,rfl⟩,⟨_,rfl⟩,hr⟩ ↦ ⟨hz,hr⟩,
    fun ⟨hz,hr⟩ ↦ ⟨_,_,⟨hz,rfl⟩,⟨hz,rfl⟩,hr⟩⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
Action of a definable rectangular matrix on a definable vector. -/
theorem action_def (hm : 0 < m) (hb : 0 < b) (hk : 0 < k)
    {A : Point m → Matrix (Fin b) (Fin k) ℝ} {v : Point m → Point k}
    (hA : FrameCalc.MDef S D A) (hv : S.DefMap D v) :
    S.DefMap D (fun x ↦ toEuclideanLin (A x) (v x)) := by
  have h := binary_map hm (Nat.mul_pos hb hk) hk hA hv
    (fun a w ↦ toEuclideanLin (unflat b k a) w) (fun hu hw ↦ action_terms hu hw)
  simpa only [Function.comp_apply,unflat_flatten] using h

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
The polynomial expression for the square of aμ. -/
theorem denominator_def (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    {a : Point m → ℝ} {A : Point m → Point k} {w : Point m → Point n}
    (ha : S.DefScalar D a) (hA : S.DefMap D A) (hw : S.DefMap D w) :
    S.DefScalar D (fun x ↦ a x ^ 2 * (‖A x‖ ^ 2 + a x ^ 2 * ‖w x‖ ^ 2)) := by
  have hh := binary_map hm one_pos hk ha hA concatenate (fun hu hv ↦ hu.cat hv)
  let P := fun (u : Point (1+k)) (v : Point n) ↦ singletonCoord
    ((fstCoord 1 k u 0)^2 * (‖last 1 k u‖^2 + (fstCoord 1 k u 0)^2 * ‖v‖^2))
  have hP {l : ℕ} {u : Point l → Point (1+k)} {v : Point l → Point n}
      (hu : Tuple u) (hv : Tuple v) : Tuple (fun z ↦ P (u z) (v z)) := by
    have hx : Term (fun z ↦ fstCoord 1 k (u z) 0) := hu ((0 : Fin 1).castAdd k)
    have hy : Tuple (fun z ↦ last 1 k (u z)) := fun i ↦ hu (i.natAdd 1)
    exact (hx.sq.mul (hy.sq.add (hx.sq.mul hv.sq))).single
  have hh' := binary_map hm (Nat.add_pos_left one_pos _) hn hh hw P hP
  simp only [P,Function.comp_apply,fstCoord_concat,last_concat] at hh'
  exact hh'

#print axioms binary_map
#print axioms action_def
#print axioms denominator_def

end DefinableGradient.Levels.WorkOrder
