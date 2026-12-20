module

public import DefinableGradient.LiftPayData

/-! # The bounded observation map in scalar-first order -/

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
open Rows

/-- Lemma 4.11 (nri:pk:lift). Each row of Z consists of the scalar followed by ζ(τ). -/
def packet (π : Fin (C.m + 1) → Fin C.q)
    (υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)) (b : Point C.m) :
    Point ((C.m + 1) * (C.m + 1 + 1)) :=
  flatten (Matrix.of (fun j ↦ Fin.cons (phi C (π j) (υ j) b)
    (fun k ↦ compactify (tau C (υ j) b) k) : Fin (C.m + 1) → Fin (C.m + 1 + 1) → ℝ))

/-- Lemma 4.11 (nri:pk:lift). Reading Z in its row-major order. -/
theorem read_packet (π : Fin (C.m + 1) → Fin C.q)
    (υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)) (b : Point C.m) (j : Fin (C.m + 1)) :
    block (packet C π υ b) j 0 = phi C (π j) (υ j) b ∧
    ∀ k, block (packet C π υ b) j k.succ = compactify (tau C (υ j) b) k := by
  simp [block,packet,unflat_flatten]

/-- Lemma 4.11 (nri:pk:lift). Definability of Z by testing the scalar and vector in each block. -/
theorem packet_def (hU : U ∈ C.family)
    (hw : ∀ j, C.S.DefMap U (υ j) ∧ ContDiffOn ℝ 1 (υ j) U ∧ MapsTo (υ j) U C.O)
    (π : Fin (C.m + 1) → Fin C.q) : C.S.DefMap U (packet C π υ) := by
  let p := C.m + 1
  let d := p * (p + 1)
  have hp := Nat.succ_pos C.m
  have hk := Nat.add_pos_left C.positiveDim d
  let x := first C.m d
  let z := second C.m d
  have h : Test C.S (fun y : Point (C.m + d) ↦ fstCoord C.m d y ∈ U ∧
      ∀ j : Fin p, (fstCoord C.m d y ∈ U ∧ block (Formula.last C.m d y) j 0 =
        phi C (π j) (υ j) (fstCoord C.m d y)) ∧
        (fstCoord C.m d y ∈ U ∧
          toLp 2 (fun k : Fin p ↦ block (Formula.last C.m d y) j k.succ) =
            compactify (tau C (υ j) (fstCoord C.m d y)))) := by
    refine (x.mem hk C.positiveDim hU.2.1).conj (Test.all _ fun j ↦ ?_)
    have hd := RankAux.compose_def hp (hw j).1 C.obs.2.2 (hw j).2.2
    have ht := RankAux.compose_def hp (tau_def C hU (hw j).1)
      (compact_def C.S hp) (fun _ _ ↦ mem_univ _)
    exact (scalar (RankAux.coord_def C.positiveDim C.q.pos hd (π j))
      hk C.positiveDim x (block_terms z j 0)).conj
        (graph ht hk C.positiveDim x (fun k ↦ block_terms z j k.succ))
  apply map_of_test
  apply iff_test h
  intro y
  apply and_congr_right
  intro hb
  constructor
  · intro he
    change Formula.last C.m d y = packet C π υ _
    ext k
    obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv (m := p) (n := p + 1)).surjective k
    have hr := read_packet C π υ (fstCoord C.m d y) j
    cases l using Fin.cases with
    | zero => exact (he j).1.2.trans hr.1.symm
    | succ t => exact (congrArg (fun u : Point p ↦ u t) (he j).2.2).trans (hr.2 t).symm
  · intro he
    change Formula.last C.m d y = packet C π υ _ at he
    rw [he]
    intro j
    have hr := read_packet C π υ (fstCoord C.m d y) j
    exact ⟨⟨hb,hr.1⟩,hb,by ext k; exact hr.2 k⟩

/-- Lemma 4.11 (nri:pk:lift). Z is C¹ by the chain rule, one coordinate at a time. -/
theorem packet_contDiff (hU : U ∈ C.family)
    (hw : ∀ j, C.S.DefMap U (υ j) ∧ ContDiffOn ℝ 1 (υ j) U ∧ MapsTo (υ j) U C.O)
    (π : Fin (C.m + 1) → Fin C.q) : ContDiffOn ℝ 1 (packet C π υ) U := by
  apply contDiffOn_euclidean.mpr
  intro k
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv (m := C.m + 1) (n := C.m + 1 + 1)).surjective k
  obtain ⟨hf,ht,hz⟩ := packet_smooth C hU (hw j).2.1 (hw j).2.2 (π j)
  cases l using Fin.cases with
  | zero => exact hf.congr (fun b _ ↦ (read_packet C π υ b j).1)
  | succ t =>
    exact (contDiffOn_euclidean.mp (hz.comp_contDiffOn ht) t).congr
      (fun b _ ↦ (read_packet C π υ b j).2 t)

#print axioms packet
#print axioms read_packet
#print axioms packet_def
#print axioms packet_contDiff

end DefinableGradient.Lift.Sample
