module

public import DefinableGradient.SphereFieldRadius
public import DefinableGradient.DiskMetricLift

/-! # Orthogonal splitting into radial and tangent components -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field). R_z in the orthogonal splitting
of a joint vector, with the radial component last in the first block. -/
def split (m : ℕ) (z : Point k) (v : Point (m + k)) : Point (m + 1) × Point k :=
  (concatenate (fstCoord m k v) (singletonCoord ⟪z,last m k v⟫),project z (last m k v))

/-- Lemma 4.7 (lem:sphere-field). Evaluation of R_z on two blocks. -/
theorem split_cat (z : Point k) (u : Point m) (v : Point k) :
    split m z (concatenate u v) =
      (concatenate u (singletonCoord ⟪z,v⟫),project z v) := by
  rw [split,fstCoord_concat,last_concat]

/-- Lemma 4.7 (lem:sphere-field). Pythagoras for the radial
and tangential components, in Euclidean product norm. -/
theorem split_norm {z : Point k} (hz : ‖z‖ = 1) (v : Point (m + k)) :
    ‖(split m z v).1‖ ^ 2 + ‖(split m z v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (unpack m k).symm.surjective v
  change ‖(split m z (concatenate u w)).1‖ ^ 2 + ‖(split m z (concatenate u w)).2‖ ^ 2 =
    ‖concatenate u w‖ ^ 2
  have hs : ‖singletonCoord ⟪z,w⟫‖ ^ 2 = ⟪z,w⟫ ^ 2 := by
    change ‖Barrier.scalarIsometry ⟪z,w⟫‖ ^ 2 = _
    rw [Barrier.scalarIsometry.norm_map,Real.norm_eq_abs,sq_abs]
  rw [split_cat]
  simp only [Fourth.norm_cat,hs,project,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm z w,norm_smul,hz,mul_one,Real.norm_eq_abs,sq_abs]
  ring

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-pull). Linearity of
the splitting in its argument. -/
theorem split_sub (z : Point k) (v w : Point (m + k)) :
    split m z (v - w) = split m z v - split m z w := by
  have h₁ : fstCoord m k (v-w) = fstCoord m k v - fstCoord m k w := rfl
  have h₂ : last m k (v-w) = last m k v - last m k w := rfl
  apply Prod.ext
  · simp only [split,h₁,h₂,inner_sub_right,Prod.fst_sub,Fourth.cat_sub]
    rfl
  simp only [split,h₂,Prod.snd_sub,project,inner_sub_right,sub_smul]
  abel

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-covector). The radial
component pairs with a scalar displacement in the base slot. -/
theorem split_inner (z : Point k) (v : Point (m + k)) (b : Point m) (s : ℝ) :
    ⟪(split m z v).1,concatenate b (singletonCoord s)⟫ =
      ⟪v,concatenate b (s • z)⟫ := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (unpack m k).symm.surjective v
  change ⟪(split m z (concatenate u w)).1,_⟫ = ⟪concatenate u w,_⟫
  rw [split_cat]
  simp only [Barrier.inner_concat,real_inner_smul_right,real_inner_comm w z]
  congr 1
  simp [PiLp.inner_apply,singletonCoord]

#print axioms split
#print axioms split_cat
#print axioms split_norm
#print axioms split_sub
#print axioms split_inner

end DefinableGradient.Polar.Comparison
