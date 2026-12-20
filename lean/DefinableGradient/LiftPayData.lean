module

public import DefinableGradient.LiftPayCompression

/-! # Regularity and definability of the compactified observations -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {π : Fin (C.m + 1) → Fin C.q} {υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)}
    {w : Point C.m → Point (C.m + 1)}
open Bands

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). The scalar observation φ. -/
def phi (i : Fin C.q) (w : Point C.m → Point (C.m + 1)) (b : Point C.m) := C.f (w b) i

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). The displacement τ. -/
def tau (w : Point C.m → Point (C.m + 1)) (b : Point C.m) := displacement C b (w b)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). The normalized displacement θ. -/
def theta (w : Point C.m → Point (C.m + 1)) (y : Point (C.m + 1)) :=
  (C.u y)⁻¹ • tau C w (base y)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). Regularity of the three ingredients of Z. -/
theorem packet_smooth (hU : U ∈ C.family)
    (hc : ContDiffOn ℝ 1 w U) (hm : MapsTo w U C.O) (i : Fin C.q) :
    ContDiffOn ℝ 1 (phi C i w) U ∧ ContDiffOn ℝ 1 (tau C w) U ∧
    ContDiff ℝ 1 (compactify : Point (C.m + 1) → Point (C.m + 1)) := by
  refine ⟨(contDiffOn_euclidean.mp C.obs.1 i).comp hc hm,?_,?_⟩
  · have ha : ContDiffOn ℝ 1 C.a U := (C.width.1.of_le (by norm_num)).mono hU.1
    exact (ha.inv (fun b hb ↦ (C.width.2.1 _ (hU.1 hb)).ne')).smul
      (hc.sub horizontal.contDiff.contDiffOn)
  · have hr : ContDiff ℝ 1 (fun x : Point (C.m + 1) ↦ 1 + ‖x‖^2) :=
      contDiff_const.add (contDiff_id.norm_sq (𝕜 := ℝ))
    exact ((hr.sqrt (fun x ↦ by positivity)).inv (fun x ↦ by positivity)).smul contDiff_id

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). Eliminate the reciprocal in the graph of τ. -/
theorem tau_def (hU : U ∈ C.family) (hd : C.S.DefMap U w) :
    C.S.DefMap U (tau C w) := by
  let p := C.m + 1
  let d := C.m + p
  let x := first C.m p
  let z := second C.m p
  have hk : 0 < d := Nat.add_pos_right _ (Nat.succ_pos _)
  have hi : Tuple (fun y ↦ horizontal (fstCoord C.m p y)) := x.cat (Formula.const 0).single
  have h : Test C.S (fun y : Point d ↦ ∃ t : ℝ,
      (fstCoord C.m p y ∈ C.U ∧ t = C.a (fstCoord C.m p y)) ∧
      (fstCoord C.m p y ∈ U ∧ horizontal (fstCoord C.m p y) + t • Formula.last C.m p y =
        w (fstCoord C.m p y))) := by
    apply exists_real hk
    have hl := Nat.succ_pos d
    refine (scalar C.width.2.2 hl C.positiveDim (x.lift _) (second _ _ 0)).conj
      (graph hd hl C.positiveDim (x.lift _) ?_)
    exact fun j ↦ ((hi j).lift 1).add ((second _ _ 0).mul ((z j).lift 1))
  apply map_of_test
  apply iff_test h
  intro y
  constructor
  · rintro ⟨_,⟨hu,rfl⟩,hb,he⟩
    refine ⟨hb,?_⟩
    unfold tau displacement
    rw [← he,add_sub_cancel_left,inv_smul_smul₀ (C.width.2.1 _ hu).ne']
  · rintro ⟨hb,he⟩
    refine ⟨_,⟨hU.1 hb,rfl⟩,hb,?_⟩
    change Formula.last C.m p y = _ at he
    rw [he,tau,displacement,smul_inv_smul₀ (C.width.2.1 _ (hU.1 hb)).ne',add_sub_cancel]

/-- Lemma 4.11 (nri:pk:lift). The positive square root gives the graph of ζ. -/
theorem compact_def (S : OMinimal) {n : ℕ} (hn : 0 < n) :
    S.DefMap univ (compactify : Point n → Point n) := by
  have h : Test S (fun y : Point (n+n) ↦ ∃ t : ℝ, 0 < t ∧
      t^2 = 1 + ‖fstCoord n n y‖^2 ∧ t • Formula.last n n y = fstCoord n n y) := by
    apply exists_real (Nat.add_pos_left hn _)
    have ht := second (n+n) 1 0
    have hx := (first n n).lift 1
    have hz := (second n n).lift 1
    exact ((Formula.const 0).lt ht S).conj
      ((ht.sq.eq ((Formula.const 1).add hx.sq) S).conj
        (Tuple.eq (fun i ↦ ht.mul (hz i)) hx S))
  apply map_of_test
  apply iff_test h
  intro y
  have hp : 0 < 1 + ‖fstCoord n n y‖^2 := by positivity
  constructor
  · rintro ⟨t,ht,hs,he⟩
    refine ⟨mem_univ _,?_⟩
    unfold compactify
    rw [← hs,Real.sqrt_sq ht.le]
    exact (inv_smul_eq_iff₀ ht.ne').mpr he.symm |>.symm
  · rintro ⟨_,he⟩
    refine ⟨_,Real.sqrt_pos_of_pos hp,Real.sq_sqrt hp.le,?_⟩
    rw [he,compactify,smul_inv_smul₀ (Real.sqrt_pos_of_pos hp).ne']

#print axioms phi
#print axioms tau
#print axioms theta
#print axioms packet_smooth
#print axioms tau_def
#print axioms compact_def

end DefinableGradient.Lift.Sample
