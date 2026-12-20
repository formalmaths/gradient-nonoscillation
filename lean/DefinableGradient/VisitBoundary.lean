module

public import DefinableGradient.VisitWorkOriginal
public import DefinableGradient.EuclideanEnd

/-! # Order at the two boundary visits -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits
open Matrix OMinimal Formula Minimum NormalChart Time

/-- Corollary 3.42 (nri:fi:boundary). Compare the work on the
definable section at the two boundary visits. -/
theorem boundary_original : BoundaryStatement := by
  intro C hp O hO f hf ε hε
  let τ := ε / 48
  have hτ : 0 < τ := by unfold τ; positivity
  have hI := C.toWidth.complete_family.interior_mem hO
  have hb : Bornology.IsBounded ((fun _ : Point C.m ↦ (0 : Point 1)) '' interior O) :=
    (isCompact_singleton (x := (0 : Point 1))).isBounded.subset (fun _ ⟨_,_,he⟩ ↦ he.symm)
  obtain ⟨E,hE,_,_,_,w,_,_,_,_,_,hs,_,hm,hl,hcost⟩ :=
    work_original C hp 1 (interior O) hI isOpen_interior (fun _ ↦ 0)
      contDiffOn_const hb
      (C.S.defConst (n := ⟨C.m,C.positiveDim⟩) (m := 1) hI.2.1 0)
  have hEO : E ⊆ O := (hs.trans inter_subset_left).trans interior_subset
  obtain ⟨a,ha⟩ := hl f (C.S.defMap_subset C.positiveDim one_pos hf hE.2.1 hEO)
  obtain ⟨B₁,h₁,hinc,horder⟩ := hcost τ hτ
  obtain ⟨A,hA,hgap⟩ := ha τ hτ
  let B₀ := B₁ ∩ (C.𝓙 ∩ C.B ⁻¹' E) ∩ (C.𝓙 ∩ C.B ⁻¹' A)
  have h₀ : B₀ ∈ C.𝓓 := C.time.inter (C.time.inter h₁ hE.2.2) hA.2.2
  have gap (v) (hv : v ∈ B₀) : |w (C.B v,f (C.B v)) - a| ≤ τ := by
    have h := hgap (C.B v) hv.1.2.2 (by
      have he : fstCoord C.m 0 (C.B v) = C.B v := by
        ext i
        exact congrArg (fun j ↦ C.B v j) (Fin.ext rfl)
      change fstCoord C.m 0 (C.B v) ∈ A
      rw [he]
      exact hv.2.2)
    simpa only [Real.norm_eq_abs,mul_one] using h
  refine ⟨B₀,h₀,fun _ hv ↦ ⟨hv.1.2.1,hEO hv.1.2.2⟩,?_⟩
  intro s hs' t ht hst hi hρs hρt hes het
  have hsub : B₀ ∩ C.Ldisk ⊆ B₁ ∩ C.Ldisk := fun _ h ↦ ⟨h.1.1.1,h.2⟩
  have hys := (disk_boundary C s (hinc (hsub hs')).1 hρs).1
  have hyt := (disk_boundary C t (hinc (hsub ht)).1 hρt).1
  have hlow : -2 * τ ≤ w (C.B t,f (C.B t)) - w (C.B s,f (C.B s)) := by
    linarith only [(abs_le.mp (gap t ht.1)).1,(abs_le.mp (gap s hs'.1)).2]
  have hend : w (C.B t,f (C.B t)) - w (C.B s,f (C.B s)) ≤
      w (C.y t,C.energyAt t) - w (C.y s,C.energyAt s) := by
    rw [hyt,hys]
    exact sub_le_sub (hm _ ht.1.1.2.2 _ _ het) (hm _ hs'.1.1.2.2 _ _ hes)
  have high := horder _ (hsub hs') _ (hsub ht) hst (hi.trans hsub)
  have h48 : 48 * τ = ε := by unfold τ; ring
  linarith only [hlow,hend,high,h48]

#print axioms boundary_original

end DefinableGradient.Visits
