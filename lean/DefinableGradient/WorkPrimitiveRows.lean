module

public import DefinableGradient.WorkPrimitiveCoordinates

/-! # Pointwise differential rows for primitives of a scalar density -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open Barrier

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-payment), the complete
open family on the given open member V. -/
theorem restricted (hT : CompleteOpenFamily S U T) (hv : V ∈ T) (ho : IsOpen V) :
    CompleteOpenFamily S V {E ∈ T | E ⊆ V} := by
  obtain ⟨hu,hd⟩ := hT.members _ hv
  refine ⟨ho,hd,fun E h ↦ ⟨h.2,(hT.members E h.1).2⟩,fun _ h ↦ hT.full _ h.1,?_,?_⟩
  · intro E he F hf D hd hD hs
    exact ⟨hT.supersets E he.1 F hf.1 D (hd.trans hu) hD hs,hd⟩
  · intro E he hE
    rcases hT.choice E (he.trans hu) hE with h | h
    · exact Or.inl ⟨h,he⟩
    · have hh : V ∩ (U \ E) = V \ E := by
        ext y
        exact ⟨fun hy ↦ ⟨hy.1,hy.2.2⟩,fun hy ↦ ⟨hy.1,hu hy.1,hy.2⟩⟩
      exact Or.inr ⟨hh ▸ hT.inter_mem hv h,sdiff_subset⟩

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-payment), apply 3.10
to the scalar density and weight, with both coordinate dimensions one. -/
theorem rows (hT : CompleteOpenFamily S U T) (hv : V ∈ T) (ho : IsOpen V)
    (hf : Density S V M f) :
    ∃ W ∈ T, IsOpen W ∧ W ⊆ V ∧ ∃ (p : ℕ+) (j : Point m → Point p),
      ContDiffOn ℝ 2 j W ∧ Bornology.IsBounded (j '' W) ∧ S.DefMap W j ∧
      ∀ y ∈ W, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ b, |fderiv ℝ (fun x ↦ f (x,t)) y b| ≤
        4 * m.val * (1 + |deriv (fun v ↦ f (y,v)) t|) * ‖fderiv ℝ j y b‖ := by
  let Z := {z : Point 1 | z 0 ∈ Ioo (0 : ℝ) 1}
  let F := fun p : Point m × Point 1 ↦ singletonCoord (f (p.1,p.2 0))
  let θ := fun p : Point m × Point 1 ↦ 1 + |deriv (fun u ↦ f (p.1,u)) (p.2 0)|
  obtain ⟨hn,hb,hd,hD,hdD,hc,hF,hfb⟩ := interval_data ho hf
  have ht (y) (hy : y ∈ V) (z) (hz : z ∈ Z) :
      1 ≤ θ (y,z) ∧ ‖fderiv ℝ (fun u ↦ F (y,u)) z‖ ≤ θ (y,z) := by
    have hy' : ContDiffOn ℝ 1 (fun t ↦ f (y,t)) (Ioo 0 1) :=
      hf.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ ⟨hy,h⟩)
    have hh := (hy'.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt one_ne_zero
    exact ⟨le_add_of_nonneg_right (abs_nonneg _),
      (vertical_bound (z := z) hh).trans (le_add_of_nonneg_left zero_le_one)⟩
  obtain ⟨W,hW,hw,p,j,hbj,hdj,hcj,hj⟩ :=
    differential_rows_original S m 1 1 V _ (restricted hT hv ho) Z hn hb hd (V ×ˢ Z)
      (fun _ h ↦ ⟨h.1,mem_univ _⟩) hD hdD Subset.rfl F hc hF hfb θ (weight_def m.pos ho hf) ht
  refine ⟨W,hW.1,hw,hW.2,p,j,hcj,hbj,hdj,?_⟩
  intro y hy t htv b
  have hd' : ContDiffOn ℝ 1 (fun x ↦ f (x,t)) V :=
    hf.1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ h ↦ ⟨h,htv⟩)
  have hx := (hd'.contDiffAt (ho.mem_nhds (hW.2 hy))).differentiableAt one_ne_zero
  have he : ‖fderiv ℝ (fun x ↦ F (x,singletonCoord t)) y b‖ =
      |fderiv ℝ (fun x ↦ f (x,t)) y b| := by
    change ‖fderiv ℝ (scalarIsometry.toContinuousLinearMap ∘ (fun x ↦ f (x,t))) y b‖ = _
    rw [scalarIsometry.toContinuousLinearMap.fderiv_comp_left hx]
    exact (scalarIsometry.norm_map _).trans (Real.norm_eq_abs _)
  rw [← he]
  simpa only [PNat.val_ofNat, Nat.cast_one,Real.sqrt_one,mul_one] using!
    hj y hy (singletonCoord t) htv b

#print axioms restricted
#print axioms rows

end DefinableGradient.Levels.WorkPrimitive
