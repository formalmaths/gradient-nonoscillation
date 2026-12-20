module

public import DefinableGradient.GenericSmooth
public import DefinableGradient.FiberLimits
import DefinableGradient.DimensionOriginal

/-! # Removing the closures of the finitely many exceptional sets -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open Generic Minimum OMinimal

/-- Lemma 2.53 (nri:s2:diff), the complement of a small subset in an
open set is dense there. -/
theorem dense_of_small_complement {m : ℕ} {U W : Set (Point m)}
    (ho : IsOpen U) (hs : dimension (U \ W) < (m : EReal)) : U ⊆ closure W := by
  intro x hx
  apply mem_closure_iff.mpr
  intro T hT hxt
  by_contra! h
  have hsub : T ∩ U ⊆ U \ W := fun y hy ↦
    ⟨hy.2,fun hw ↦ (eq_empty_iff_forall_notMem.mp h y) ⟨hy.1,hw⟩⟩
  have hxin : x ∈ interior (U \ W) :=
    interior_mono hsub ((hT.inter ho).interior_eq.symm ▸ (show x ∈ T ∩ U from ⟨hxt,hx⟩))
  rwa [Boundary.small_interior _ hs] at hxin

/-- Lemma 2.53 (nri:s2:diff), nri:s2:diff-good. Remove exactly the union
of closures of the exceptional sets from W. The discarded part of U
still has dimension strictly smaller than m, including the empty index family. -/
theorem discard_exceptions {S : OMinimal} {m : ℕ} {U W : Set (Point m)}
    (ho : IsOpen U) (hWU : W ⊆ U) (hW : IsOpen W) (hdW : S.DefSet W)
    (hs : dimension (U \ W) < (m : EReal))
    {ι : Type*} [Finite ι] (E : ι → Set (Point m)) (hd : ∀ i, S.DefSet (E i))
    (hsmall : ∀ i, dimension (E i) < (m : EReal)) :
    let V := W \ ⋃ i, closure (E i)
    Generic.Good S W V ∧ dimension (U \ V) < (m : EReal) := by
  intro V
  have closed (i) := @isClosed_closure _ _ (E i)
  have small (i) : dimension (closure (E i)) < (m : EReal) := by
    rw [(Boundary.dimension_original S m _ (hd i)).2]
    exact hsmall i
  have dense (i) : Dense (closure (E i))ᶜ := by
    exact interior_eq_empty_iff_dense_compl.mp (Boundary.small_interior _ (small i))
  have hvo : IsOpen V := hW.sdiff (isClosed_iUnion_of_finite closed)
  have hvd : S.DefSet V := S.difference hdW (by
    have ht : Test S (fun x ↦ ∃ i, x ∈ closure (E i)) :=
      Test.ex _ (fun i ↦ S.closure_def (hd i))
    exact Formula.iff_test ht (fun _ ↦ mem_iUnion.symm))
  have hv : Good S W V := by
    refine ⟨sdiff_subset,hvo,hvd,?_⟩
    classical
    let _ := Fintype.ofFinite ι
    have hfin (I : Finset ι) : Dense {x | ∀ i ∈ I, x ∉ closure (E i)} := by
      induction I using Finset.induction_on with
      | empty => simp
      | insert i I hi ih =>
        apply ((dense i).inter_of_isOpen_left ih (closed i).isOpen_compl).mono
        rintro x ⟨hx,hI⟩ j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hx
        · exact hI j hj
    have hnot := hfin Finset.univ
    intro x hx
    apply mem_closure_iff.mpr
    intro T hT hxt
    obtain ⟨y,hy',hy⟩ := hnot.exists_mem_open (hT.inter hW) ⟨x,hxt,hx⟩
    exact ⟨y,hy.1,hy.2,fun h ↦ by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hy' i (Finset.mem_univ _) hi⟩
  have hgood : Good S U W := ⟨hWU,hW,hdW,dense_of_small_complement ho hs⟩
  exact ⟨hv,(hgood.trans hv).exceptional⟩

#print axioms dense_of_small_complement
#print axioms discard_exceptions
end DefinableGradient.Unary
