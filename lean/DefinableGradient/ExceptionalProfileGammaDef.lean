module

public import DefinableGradient.ExceptionalProfileGraph

/-! # Definability of the reference domain and graph -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {b : ℝ → Point C.m} {ζ v : ℝ → Point C.k}
open Visits
open Exceptional Blocks
variable {p e : Point C.k} {𝓐 : Set (Set (Point (dim C.m C.k)))}
  {w : ℕ → Point C.k} {f g : Point C.m → ℝ} {θ : ℝ}
open ScalarCounts

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph), the width condition
on the base and the closed height interval define E'. -/
theorem domain_def : C.S.DefSet (graphDomain C) := by
  have h : Test C.S (fun q : Point (C.m + 1) ↦ ∃ a : ℝ,
      (base C.m q ∈ C.U ∧ a = C.a (base C.m q)) ∧ a ∈ Ioc (0 : ℝ) 1) := by
    apply exists_real (Nat.succ_pos _)
    exact (scalar C.width.2.2 (Nat.succ_pos _) C.positiveDim ((first C.m 1).lift 1)
      (second _ _ 0)).conj ((second _ _ 0).inSet C.S (convex_Ioc _ _))
  have hr : Term (fun q ↦ height C.m q) := second C.m 1 0
  apply iff_test (h.conj (hr.inSet C.S (convex_Icc (-1) 1)))
  intro q
  constructor
  · rintro ⟨⟨_,⟨hu,rfl⟩,ha⟩,hr'⟩
    exact ⟨hu,ha,hr'⟩
  · exact fun hq ↦ ⟨⟨_,⟨hq.1,rfl⟩,hq.2.1⟩,hq.2.2⟩

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph), definability of the
reference map for arbitrary real p and e. -/
theorem gamma_def (p e : Point C.k) : C.S.DefMap (graphDomain C) (gamma C p e) := by
  let d := C.m + C.k.val
  let n := C.m + 1 + d
  let q := fstCoord (C.m + 1) d
  have hn : 0 < n := Nat.add_pos_left (Nat.succ_pos _) _
  have h : Test C.S (fun z : Point n ↦ ∃ w : Point C.k, ∃ a : ℝ,
      (base C.m (q z) ∈ C.U ∧ w = C.h (base C.m (q z))) ∧
      (base C.m (q z) ∈ C.U ∧ a = C.a (base C.m (q z))) ∧
      last (C.m + 1) d z = concatenate (base C.m (q z))
        (height C.m (q z) • e + Polar.project e (w + a • p))) := by
    apply exists_point hn C.k.pos
    apply exists_real (Nat.add_pos_left hn _)
    have hx := (((first C.m 1).lift d).lift C.k.val).lift 1
    have hw := (second n C.k.val).lift 1
    have ha := second (n + C.k.val) 1 0
    have hr := (((second C.m 1 0).lift d).lift C.k.val).lift 1
    have he : Tuple (fun _ : Point (n + C.k.val + 1) ↦ e) :=
      fun i ↦ Formula.const (e i)
    have hu : Tuple (fun z : Point (n + C.k.val + 1) ↦
        last n C.k.val (fstCoord _ 1 z) + last _ 1 z 0 • p) :=
      fun i ↦ (hw i).add (ha.mul (Formula.const (p i)))
    have hi := ProfileJet.inner_term he hu
    exact (graph C.graph.2.1 (Nat.succ_pos _) C.positiveDim hx hw).conj
      ((scalar C.width.2.2 (Nat.succ_pos _) C.positiveDim hx ha).conj
        ((((second (C.m + 1) d).lift C.k.val).lift 1).eq
          (hx.cat (fun i ↦ (hr.mul (he i)).add ((hu i).sub (hi.mul (he i))))) C.S))
  apply map_of_test
  apply iff_test (((first (C.m + 1) d).mem hn (Nat.succ_pos _) (domain_def C)).conj h)
  intro z
  apply and_congr_right
  intro hq
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,hh⟩
    exact hh
  · exact fun hh ↦ ⟨_,_,⟨hq.1,rfl⟩,⟨hq.1,rfl⟩,hh⟩

#print axioms domain_def
#print axioms gamma_def

end DefinableGradient.NormalChart.ExceptionalProfile
