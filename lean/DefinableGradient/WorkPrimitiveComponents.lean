module

public import DefinableGradient.WorkPrimitiveUniform
public import DefinableGradient.CoverSamples

/-! # Counting connected intervals of the scalar fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open Cover

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation, eq:kernel-mass).
The uniform finiteness input for the actual connected components, including
empty fibers. Each component is represented by a definable sample. -/
theorem components_uniform {S : OMinimal} {m : ℕ} {B : Point m → Set ℝ}
    (hd : ScalarFamily S B) :
    ∃ N : ℕ+, ∀ y, (connectedComponentIn (B y) '' B y).Finite ∧
      (connectedComponentIn (B y) '' B y).ncard ≤ N.val := by
  have hf (y : Point m) : (sampleSet (B y)).Finite := by
    apply sampleSet_finite
    let E := {z : Point (m + 1) | z (Fin.last m) ∈ B (fstCoord m 1 z)}
    have he : B y = {t | concatenate y (singletonCoord t) ∈ E} := by
      ext t
      have hl : concatenate y (singletonCoord t) (Fin.last m) = t :=
        Fin.append_right _ (singletonCoord t).ofLp 0
      simp only [E,mem_ofPred_eq,fstCoord_concat,hl]
    rw [he]
    exact vertical_def S hd y
  obtain ⟨N,hN⟩ := finite_uniform S m _ hd.sample hf
  refine ⟨⟨N + 1,Nat.succ_pos _⟩,fun y ↦ ?_⟩
  have he : connectedComponentIn (B y) '' B y =
      connectedComponentIn (B y) '' sampleSet (B y) := by
    refine Subset.antisymm ?_ (image_mono (fun _ h ↦ h.1))
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨u,hu,h⟩ := sampleSet_meets ht
    exact ⟨u,hu,(connectedComponentIn_eq (component_iff.mpr h)).symm⟩
  rw [he]
  exact ⟨(hf y).image _,(ncard_image_le (hf y)).trans ((hN y).trans (Nat.le_succ _))⟩

/-- Lemma 3.29 (lem:work-primitive), every component of a bounded
open scalar fiber is a nonempty open interval. -/
theorem component_interval {A J : Set ℝ} {s t : ℝ} (ho : IsOpen A) (hs : A ⊆ Ioo s t)
    (hj : J ∈ connectedComponentIn A '' A) :
    J ⊆ A ∧ IsConnected J ∧ J = Ioo (sInf J) (sSup J) := by
  obtain ⟨u,hu,rfl⟩ := hj
  have h := connectedComponentIn_subset A u
  have hc : IsConnected (connectedComponentIn A u) :=
    ⟨⟨u,mem_connectedComponentIn hu⟩,isPreconnected_connectedComponentIn⟩
  have hb := bddBelow_Ioo.mono (h.trans hs)
  have ha := bddAbove_Ioo.mono (h.trans hs)
  refine ⟨h,hc,Subset.antisymm ?_ (hc.Ioo_csInf_csSup_subset hb ha)⟩
  intro x hx
  obtain ⟨a,b,hx',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.connectedComponentIn.mem_nhds hx)
  obtain ⟨l,hl,hlx⟩ := exists_between hx'.1
  obtain ⟨r,hxr,hr⟩ := exists_between hx'.2
  exact ⟨(csInf_le hb (hab ⟨hl,hlx.trans hx'.2⟩)).trans_lt hlx,
    hxr.trans_le (le_csSup ha (hab ⟨hx'.1.trans hxr,hr⟩))⟩

#print axioms components_uniform
#print axioms component_interval

end DefinableGradient.Levels.WorkPrimitive
