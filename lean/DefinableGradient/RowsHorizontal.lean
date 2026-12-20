module

public import DefinableGradient.RowsBasic
public import DefinableGradient.NoReturnScalars

/-! # Defining the horizontal derivative test -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix
variable {S : OMinimal} {m n q : ℕ} {D : Set (Point m × Point n)}
  {f : Point m × Point n → Point q}

def packed (D : Set (Point m × Point n)) := (unpack m n) ⁻¹' D
def joint (f : Point m × Point n → Point q) := f ∘ unpack m n

/-- Lemma 3.10 (lem:rows), pair graphs in a single Euclidean domain. -/
theorem packed_def (hd : DefPairMap S D f) : S.DefMap (packed D) (joint f) := by
  have he : (fun x ↦ concatenate x (joint f x)) '' packed D =
      (fun x ↦ concatenate (concatenate x.1 x.2) (f x)) '' D := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨unpack m n x,hx,by simp only [cat_unpack,joint,Function.comp_apply]⟩
    · rintro ⟨⟨y,z⟩,hx,rfl⟩
      exact ⟨concatenate y z,by simpa only [packed,mem_preimage,unpack_cat] using hx,
        by simp only [joint,Function.comp_apply,unpack_cat]⟩
  unfold OMinimal.DefMap
  rwa [he]

/-- Lemma 3.10 (lem:rows), the horizontal action inside the full Jacobian. -/
theorem horizontal_action (x : Point (m + n)) (hf : DifferentiableAt ℝ (joint f) x)
    (b : Point m) :
    toEuclideanLin (jacobian (joint f) x) (concatenate b (0 : Point n)) =
      horizontal f (fstCoord m n x) (last m n x) b := by
  let L := (unpack m n).symm.toContinuousLinearMap
  have hh := L.hasFDerivAt.comp (fstCoord m n x)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (last m n x) _))
  have h : DifferentiableAt ℝ (joint f) (concatenate (fstCoord m n x) (last m n x)) := by
    rwa [split_coords]
  have he : (fun y ↦ f (y, last m n x)) =
      joint f ∘ (L ∘ fun y ↦ (id y,last m n x)) := by
    funext y
    change f (y, last m n x) = f (unpack m n (concatenate y (last m n x)))
    rw [unpack_cat]
  have hv : fderiv ℝ (fun y ↦ f (y, last m n x)) (fstCoord m n x) b =
      fderiv ℝ (joint f) (concatenate (fstCoord m n x) (last m n x))
        (concatenate b (0 : Point n)) := by
    rw [he]
    have hd := h.hasFDerivAt.comp (f := L ∘ fun y ↦ (id y,last m n x)) (fstCoord m n x) hh
    exact DFunLike.congr_fun hd.fderiv b
  rw [split_coords] at hv
  simp only [horizontal,hv,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]

/-- Lemma 3.10 (lem:rows), definability of the norm in the row witness
inequality using all horizontal directions. -/
theorem horizontal_norm (hm : 0 < m) (hq : 0 < q) (ho : IsOpen D) (hc : ContDiffOn ℝ 1 f D)
    (hd : DefPairMap S D f) :
    S.DefScalar (packed D) (fun x ↦ ‖horizontal f (fstCoord m n x) (last m n x)‖) := by
  have hmn := Nat.add_pos_left hm n
  have hop : IsOpen (packed D) := ho.preimage (unpack m n).continuous
  have hcp : ContDiffOn ℝ 1 (joint f) (packed D) :=
    hc.comp (unpack m n).contDiff.contDiffOn (fun _ hx ↦ hx)
  have hj := RankAux.jacobian_def hq hop (packed_def hd) hcp
  apply Barrier.NoReturn.by_bounds
  intro k hk x r hx hr
  let d := q * (m+n)
  have hd' : 0 < d := Nat.mul_pos hq hmn
  have ht : Test S (fun w ↦ ∃ v : Point d,
      (x w ∈ packed D ∧ v = flatten (jacobian (joint f) (x w))) ∧ 0 ≤ r w ∧
      ∀ b : Point m, ‖b‖ ^ 2 = 1 →
        ‖toEuclideanLin (unflat q (m+n) v) (concatenate b (0 : Point n))‖ ^ 2 ≤ r w ^ 2) := by
    apply exists_point hk hd'
    refine Test.conj (graph hj (Nat.add_pos_right _ hd') hmn (hx.lift _) (second _ _))
      (((Formula.const 0).le (hr.lift _) S).conj ?_)
    apply all_points (Nat.add_pos_right _ hd') hm
    have h0 : Tuple (fun _ : Point (k+d+m) ↦ (0 : Point n)) := fun _ ↦ Formula.const 0
    exact both ((second _ _).sq.eq (Formula.const 1) S)
      ((action_terms (a := q) (b := m+n) ((second k d).lift _) ((second _ _).cat h0)).sq.le
        ((hr.lift d).lift m).sq S)
  apply iff_test ht
  intro w
  constructor
  · rintro ⟨_,⟨hw,rfl⟩,hr',hu⟩
    have hf := (hcp.contDiffAt (hop.mem_nhds hw)).differentiableAt one_ne_zero
    refine ⟨hw,ContinuousLinearMap.opNorm_le_of_unit_norm hr' (fun b hb ↦ ?_)⟩
    have he := hu b (by rw [hb,one_pow])
    rwa [unflat_flatten,horizontal_action _ hf,sq_le_sq₀ (norm_nonneg _) hr'] at he
  · rintro ⟨hw,hl⟩
    have hf := (hcp.contDiffAt (hop.mem_nhds hw)).differentiableAt one_ne_zero
    have hr' := (norm_nonneg _).trans hl
    refine ⟨_,⟨hw,rfl⟩,hr',fun b hb ↦ ?_⟩
    have hu : ‖b‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
    rw [unflat_flatten,horizontal_action _ hf,sq_le_sq₀ (norm_nonneg _) hr']
    exact ((horizontal f _ _).le_opNorm b).trans (by rwa [hu,mul_one])

#print axioms packed_def
#print axioms horizontal_action
#print axioms horizontal_norm

end DefinableGradient.NormalChart.Rows
