module

public import DefinableGradient.LiftGrowthLoci
public import DefinableGradient.TransferOriginalEntries

/-! # The uniform jet estimate on the retained open window -/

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
    {i₀ : Fin (C.m + 1)} {s : Bool} {t : ℝ}

/-- Lemma 4.11 (nri:pk:lift, it:lift-jet). On the good interior use
α≤R and triangularity. The largest entry is at most R^p. -/
theorem jet_at (hb : b ∈ C.U) (ht : (delta C E l b).IsUpperTriangular)
    (hα : alpha C E b ≤ scale C) :
    C.a b * ‖fderiv ℝ E b (EuclideanSpace.single l 1) * (E b)⁻¹‖ ≤ C.K := by
  let p : ℕ+ := ⟨C.m + 1,Nat.succ_pos _⟩
  have hr := (constants C).2.1
  have hp := zero_lt_one.trans_le hr
  have hmax : largestEntry (k := p) (delta C E l b) ≤ scale C ^ p.val := by
    apply Finset.sup'_le
    rintro ⟨i,j⟩ _
    change |delta C E l b i j| ≤ _
    rcases le_or_gt i j with h|h
    · refine (entry_le C E l b h).trans ?_
      refine (mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ scale C ^ (j.val-i.val))).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ hr (by omega)
    rw [ht h,abs_zero]
    positivity
  have h := (norm_le_largestEntry (k := p) (delta C E l b)).trans
    (mul_le_mul_of_nonneg_left hmax (by positivity))
  change ‖delta C E l b‖ ≤ (↑(C.m + 1 : ℕ) : ℝ) * scale C ^ (C.m + 1) at h
  have hs (M : Mat (C.m+1)) : ‖C.a b • M‖ = C.a b * ‖M‖ := by
    rw [l2_opNorm_def,l2_opNorm_def,map_smul]
    change ‖C.a b • (toEuclideanLin M).toContinuousLinearMap‖ = _
    rw [norm_smul,Real.norm_of_nonneg (C.width.2.1 _ hb).le]
    rfl
  rw [delta,hs] at h
  simpa only [DataLift.K,scale,mu,Nat.cast_add,Nat.cast_one] using h

/-- Lemma 4.11 (nri:pk:lift, it:lift-jet). The open good set G for
every partial derivative at once. Construct S from 3.8, apply the
mean value argument and remove the finite union of large-entry loci. -/
theorem jet_window (hU : U ∈ C.family) (ho : IsOpen U) (hc : ContDiffOn ℝ 1 E U)
    (ht : ∀ x ∈ U, (E x).IsUpperTriangular ∧ ∀ i, 0 < E x i i)
    (hcomp : ∀ x ∈ U, ∀ v, (2 * Real.sqrt (C.m + 1 : ℝ))⁻¹ * gauge C x v ≤
      ‖toEuclideanLin (E x) v‖ ∧
      ‖toEuclideanLin (E x) v‖ ≤ Real.sqrt (C.m + 1 : ℝ) * gauge C x v)
    (hd : C.S.DefMap U (flatten ∘ E)) :
    ∃ G ∈ C.family, IsOpen G ∧ G ⊆ U ∧ ∀ b ∈ G, ∀ l : Fin C.m,
      C.a b * ‖fderiv ℝ E b (EuclideanSpace.single l 1) * (E b)⁻¹‖ ≤ C.K := by
  obtain ⟨S,hS,hs,hball⟩ := balls C hU ho
  have hu (b) (h : b ∈ U) := (Cholesky.det_positive (ht b h).1 (ht b h).2).ne'
  have hdef := large_def C (score_def C hU ho hc hd hu)
  have hn := fun b (h : b ∈ S) ↦ no_ball C hU ho hc ht hcomp (hs h) (hball b h)
  obtain ⟨hG,hsub,hα⟩ := remove_large C hU hS hs hdef hn
  refine ⟨_,hG,isOpen_interior,hsub,?_⟩
  intro b hb l
  have h := hsub hb
  exact jet_at C (hU.1 h) (delta_triangle C ho hc (fun x hx ↦ (ht x hx).1)
    h (ht b h).2 l) (hα b hb)

#print axioms jet_at
#print axioms jet_window

end DefinableGradient.Lift.Sample
