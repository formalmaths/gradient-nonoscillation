module

public import DefinableGradient.QuadraticFieldSplit

/-! # Regularity and definability of the actual partial derivative fields -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open Minimum Formula OMinimal NormalChart InnerProductSpace
variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)}
  {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ}

/-- Lemma 2.55 (nri:s2:quadratic). The derivative in the
base has the norm of the first block of the full gradient. The vertical
gradient is the last block. Both functions are continuous and definable. -/
theorem Data.fields (h : Data S m k U D G) :
    ContinuousOn (baseNorm (m := m) (k := k.val) G) D ∧ S.DefScalar D (baseNorm G) ∧
    ContinuousOn (vertGrad G) D ∧ S.DefMap D (vertGrad G) := by
  let d := m + k.val
  have hd : 0 < d := Nat.add_pos_right _ k.pos
  have hG := gradient_def (n := ⟨d,hd⟩) S h.domain.1 h.potential.1 h.potential.2
  have he (z) (hz : z ∈ D) := fields_eq ((h.potential.1.contDiffAt
    (h.domain.1.mem_nhds hz)).differentiableAt one_ne_zero)
  have hcont : ContinuousOn (gradient G) D :=
    (toDual ℝ (Point d)).symm.continuous.comp_continuousOn
      (h.potential.1.continuousOn_fderiv_of_isOpen h.domain.1 le_rfl)
  have hH : ContinuousOn (baseNorm G) D := ((unpack m k.val).continuous.fst.comp_continuousOn
    hcont).norm.congr fun z hz ↦ (he z hz).1
  have hp : ContinuousOn (vertGrad G) D := ((unpack m k.val).continuous.snd.comp_continuousOn
    hcont).congr fun z hz ↦ (he z hz).2
  refine ⟨hH,?_,hp,?_⟩
  · apply scalar_of_test
    let x := first d 1
    let r := second d 1 0
    have ht : Test S (fun z : Point (d + 1) ↦ ∃ v : Point d,
        (fstCoord d 1 z ∈ D ∧ v = gradient G (fstCoord d 1 z)) ∧
        0 ≤ last d 1 z 0 ∧ (last d 1 z 0)^2 = ‖fstCoord m k.val v‖^2) := by
      apply exists_point (Nat.succ_pos _) hd
      let v := second (d + 1) d
      have hv : Tuple (fun z ↦ fstCoord m k.val (last (d + 1) d z)) := fun i ↦ v (i.castAdd _)
      exact (graph hG (Nat.add_pos_right _ hd) hd (x.lift d) v).conj
        (((Formula.const 0).le (r.lift d) S).conj ((r.lift d).sq.eq hv.sq S))
    apply iff_test ht
    intro z
    constructor
    · rintro ⟨_,⟨hz,rfl⟩,hpos,hsq⟩
      exact ⟨hz,((sq_eq_sq₀ hpos (norm_nonneg _)).mp hsq).trans (he _ hz).1.symm⟩
    · rintro ⟨hz,hz'⟩
      have hr := hz'.trans (he _ hz).1
      exact ⟨_,⟨hz,rfl⟩,hr ▸ norm_nonneg _,congrArg (· ^ 2) hr⟩
  · apply map_of_test
    let x := first d k.val
    let p := second d k.val
    have ht : Test S (fun z : Point (d + k.val) ↦ ∃ v : Point d,
        (fstCoord d k.val z ∈ D ∧ v = gradient G (fstCoord d k.val z)) ∧
        last d k.val z = last m k.val v) := by
      apply exists_point (Nat.add_pos_right _ k.pos) hd
      let v := second (d + k.val) d
      have hv : Tuple (fun z ↦ last m k.val (last (d + k.val) d z)) := fun i ↦ v (i.natAdd _)
      exact (graph hG (Nat.add_pos_right _ hd) hd (x.lift d) v).conj ((p.lift d).eq hv S)
    apply iff_test ht
    intro z
    exact ⟨fun ⟨_,⟨hz,rfl⟩,hr⟩ ↦ ⟨hz,hr.trans (he _ hz).2.symm⟩,
      fun ⟨hz,hr⟩ ↦ ⟨_,⟨hz,rfl⟩,hr.trans (he _ hz).2⟩⟩

/-- Lemma 2.55 (nri:s2:quadratic), vanishing of H along the zero section. -/
theorem Data.baseNorm_zero (h : Data S m k U D G) (b : Point m) (hb : b ∈ U) :
    baseNorm G (concatenate b (0 : Point k)) = 0 := by
  rw [baseNorm_cat,zero_section_fderiv h hb,norm_zero]

#print axioms Data.fields
#print axioms Data.baseNorm_zero
end DefinableGradient.Barrier
